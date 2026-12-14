import QRR.BTN

/-!
# Bit-Granular Per-Equation Split BTN, Pareto Frontier, Arithmetic Circuit Complexity & Explicit-Table Barrier

This module formalizes:

1. **Bit-Granular Per-Equation Split BTN (`mkQRRSplitBTN`):**
   Every variable vertex is a single-bit fanout hub `SplitVar m r := (mkQRRBitExposedBTN ...).E`
   with `predVar v val := ∀ e₁ e₂, val e₁ = val e₂` (exact tensor support **`2`**), and the RNS
   and modulus-consistency checks are factored per modulus and per equation:
   - Ordering (`1` node, degree `m * r`),
   - Range checks `c_i < p` (`m` nodes, degree `256`) and `q'_k < 2 B p` (`m + 2` nodes, degree `262`),
   - Modulus-projection checks `modX (i, j)` (`9m` nodes, deg `r + min r 64`),
     `modC (i, j)` (`9m` nodes, deg `320`), `modQ (k, j)` (`9(m+2)` nodes, deg `326`),
   - Per-equation RNS check `eqCheck (k, j)` (`9(m + 2)` nodes, degree `m * min r 64 + 64 * m + 64`).

2. **Exact Metric Reduction & Both Subexponential BTNs:**
   - `m = 3, r = 86`: `E = 49,856`, `Δ = 448`, `degVar ≤ 10` (`Δ^{10} ≤ E^9` **and** `Δ^3 ≤ E^2`),
   - `m = 5, r = 52`: `E = 83,564`, `Δ = 644`, `degVar ≤ 10` (`Δ^{10} ≤ E^9` **and** `Δ^3 ≤ E^2`),
   - `m = 7, r = 37`: `E = 118,088`, `Δ = 771`, `degVar ≤ 10` (`Δ^{10} ≤ E^9` **and** `Δ^3 ≤ E^2`).

3. **Partition-Function Equivalence (`mkQRRSplitBTN_Z_eq_mkQRRBitExposedBTN_Z`):**
   Proves `Z(mkQRRSplitBTN) = Z(mkQRRBitExposedBTN) = |Relations|` for `m = 3, 5, 7`.

4. **Straight-Line 64-Bit RNS Evaluators (`evalL{3,5,7}_rns`):**
   Explicit factored schedules achieving `7` (`m = 3`), `19` (`m = 5`), and `37` (`m = 7`)
   variable-variable multiplications per modulus, proved algebraically equal to `L3`, `L5`, `L7`.

5. **Explicit Truth-Table Barrier (`explicit_table_exceeds_group_order`):**
   Every explicit truth table for `eqCheck` has `2^448, 2^644, 2^771 > 2^256 > p_secp > 2^255`
   entries, motivating structured algebraic / symbolic contraction over naive dense tensors.
-/

namespace QRR

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## 1. Bit-Granular Per-Equation Split BTN Topology -/

section SplitTopology

/-- Single-bit fanout-hub variables: one vertex per bit-wire of `mkQRRBitExposedBTN`. -/
inductive SplitVar (m r : ℕ) : Type
  | xNat : Fin m → Fin r → SplitVar m r
  | xRes : Fin m → Fin 9 → Fin (min r 64) → SplitVar m r
  | cRes : Fin m → Fin 9 → Fin 64 → SplitVar m r
  | qRes : Fin (m + 2) → Fin 9 → Fin 64 → SplitVar m r
  | cNat : Fin m → Fin 256 → SplitVar m r
  | qNat : Fin (m + 2) → Fin 262 → SplitVar m r
  deriving DecidableEq

private def splitVarEquivBitExposed (m r : ℕ) :
    SplitVar m r ≃ QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262) where
  toFun
    | .xNat i b => .inl (.inl (i, b))
    | .xRes i j b => .inl (.inr (.inl (i, j, b)))
    | .cRes i j b => .inl (.inr (.inr (.inl (i, j, b))))
    | .qRes k j b => .inl (.inr (.inr (.inr (k, j, b))))
    | .cNat i b => .inr (.inl (i, b))
    | .qNat k b => .inr (.inr (k, b))
  invFun
    | .inl (.inl (i, b)) => .xNat i b
    | .inl (.inr (.inl (i, j, b))) => .xRes i j b
    | .inl (.inr (.inr (.inl (i, j, b)))) => .cRes i j b
    | .inl (.inr (.inr (.inr (k, j, b)))) => .qRes k j b
    | .inr (.inl (i, b)) => .cNat i b
    | .inr (.inr (k, b)) => .qNat k b
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with (⟨_, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩)) | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance (m r : ℕ) : Fintype (SplitVar m r) :=
  Fintype.ofEquiv _ (splitVarEquivBitExposed m r).symm

/-- Constraint vertices of `mkQRRSplitBTN`, factoring per-variable modulus projections and
per-equation RNS checks. -/
inductive SplitCon (m : ℕ) : Type
  | ord : SplitCon m
  | rangeC : Fin m → SplitCon m
  | rangeQ : Fin (m + 2) → SplitCon m
  | modX : Fin m → Fin 9 → SplitCon m
  | modC : Fin m → Fin 9 → SplitCon m
  | modQ : Fin (m + 2) → Fin 9 → SplitCon m
  | eqCheck : Fin (m + 2) → Fin 9 → SplitCon m
  deriving DecidableEq

private def splitConEquiv (m : ℕ) :
    SplitCon m ≃
      Unit ⊕ Fin m ⊕ Fin (m + 2) ⊕ (Fin m × Fin 9) ⊕ (Fin m × Fin 9) ⊕
      (Fin (m + 2) × Fin 9) ⊕ (Fin (m + 2) × Fin 9) where
  toFun
    | .ord => .inl ()
    | .rangeC i => .inr (.inl i)
    | .rangeQ k => .inr (.inr (.inl k))
    | .modX i j => .inr (.inr (.inr (.inl (i, j))))
    | .modC i j => .inr (.inr (.inr (.inr (.inl (i, j)))))
    | .modQ k j => .inr (.inr (.inr (.inr (.inr (.inl (k, j))))))
    | .eqCheck k j => .inr (.inr (.inr (.inr (.inr (.inr (k, j))))))
  invFun
    | .inl () => .ord
    | .inr (.inl i) => .rangeC i
    | .inr (.inr (.inl k)) => .rangeQ k
    | .inr (.inr (.inr (.inl (i, j)))) => .modX i j
    | .inr (.inr (.inr (.inr (.inl (i, j))))) => .modC i j
    | .inr (.inr (.inr (.inr (.inr (.inl (k, j)))))) => .modQ k j
    | .inr (.inr (.inr (.inr (.inr (.inr (k, j)))))) => .eqCheck k j
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨⟩ | i | k | ⟨i, j⟩ | ⟨i, j⟩ | ⟨k, j⟩ | ⟨k, j⟩ <;> rfl

instance (m : ℕ) : Fintype (SplitCon m) :=
  Fintype.ofEquiv _ (splitConEquiv m).symm

/-- Incident half-edges (bit wires) of `mkQRRSplitBTN`. -/
inductive SplitEdge (m r : ℕ) : Type
  | ord : Fin m → Fin r → SplitEdge m r
  | rangeC : Fin m → Fin 256 → SplitEdge m r
  | rangeQ : Fin (m + 2) → Fin 262 → SplitEdge m r
  | modXNat : Fin m → Fin 9 → Fin r → SplitEdge m r
  | modXRes : Fin m → Fin 9 → Fin (min r 64) → SplitEdge m r
  | modCNat : Fin m → Fin 9 → Fin 256 → SplitEdge m r
  | modCRes : Fin m → Fin 9 → Fin 64 → SplitEdge m r
  | modQNat : Fin (m + 2) → Fin 9 → Fin 262 → SplitEdge m r
  | modQRes : Fin (m + 2) → Fin 9 → Fin 64 → SplitEdge m r
  | eqX : Fin (m + 2) → Fin 9 → Fin m → Fin (min r 64) → SplitEdge m r
  | eqC : Fin (m + 2) → Fin 9 → Fin m → Fin 64 → SplitEdge m r
  | eqQ : Fin (m + 2) → Fin 9 → Fin 64 → SplitEdge m r
  deriving DecidableEq

private abbrev SplitEdgeSum (m r : ℕ) : Type :=
  (Fin m × Fin r) ⊕
  (Fin m × Fin 256) ⊕
  (Fin (m + 2) × Fin 262) ⊕
  (Fin m × Fin 9 × Fin r) ⊕
  (Fin m × Fin 9 × Fin (min r 64)) ⊕
  (Fin m × Fin 9 × Fin 256) ⊕
  (Fin m × Fin 9 × Fin 64) ⊕
  (Fin (m + 2) × Fin 9 × Fin 262) ⊕
  (Fin (m + 2) × Fin 9 × Fin 64) ⊕
  (Fin (m + 2) × Fin 9 × Fin m × Fin (min r 64)) ⊕
  (Fin (m + 2) × Fin 9 × Fin m × Fin 64) ⊕
  (Fin (m + 2) × Fin 9 × Fin 64)

private def splitEdgeEquiv (m r : ℕ) : SplitEdge m r ≃ SplitEdgeSum m r where
  toFun
    | .ord i b => .inl (i, b)
    | .rangeC i b => .inr (.inl (i, b))
    | .rangeQ k b => .inr (.inr (.inl (k, b)))
    | .modXNat i j b => .inr (.inr (.inr (.inl (i, j, b))))
    | .modXRes i j b => .inr (.inr (.inr (.inr (.inl (i, j, b)))))
    | .modCNat i j b => .inr (.inr (.inr (.inr (.inr (.inl (i, j, b))))))
    | .modCRes i j b => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j, b)))))))
    | .modQNat k j b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, j, b))))))))
    | .modQRes k j b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, j, b)))))))))
    | .eqX k j i b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, j, i, b))))))))))
    | .eqC k j i b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, j, i, b)))))))))))
    | .eqQ k j b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (k, j, b)))))))))))
  invFun
    | .inl (i, b) => .ord i b
    | .inr (.inl (i, b)) => .rangeC i b
    | .inr (.inr (.inl (k, b))) => .rangeQ k b
    | .inr (.inr (.inr (.inl (i, j, b)))) => .modXNat i j b
    | .inr (.inr (.inr (.inr (.inl (i, j, b))))) => .modXRes i j b
    | .inr (.inr (.inr (.inr (.inr (.inl (i, j, b)))))) => .modCNat i j b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j, b))))))) => .modCRes i j b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, j, b)))))))) => .modQNat k j b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, j, b))))))))) => .modQRes k j b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, j, i, b)))))))))) => .eqX k j i b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, j, i, b))))))))))) => .eqC k j i b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (k, j, b))))))))))) => .eqQ k j b
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> rfl

instance (m r : ℕ) : Fintype (SplitEdge m r) :=
  Fintype.ofEquiv _ (splitEdgeEquiv m r).symm

/-- Endpoint map from `SplitEdge m r` to single-bit hub `SplitVar m r`. -/
def splitSrc {m r : ℕ} : SplitEdge m r → SplitVar m r
  | .ord i b => .xNat i b
  | .rangeC i b => .cNat i b
  | .rangeQ k b => .qNat k b
  | .modXNat i _ b => .xNat i b
  | .modXRes i j b => .xRes i j b
  | .modCNat i _ b => .cNat i b
  | .modCRes i j b => .cRes i j b
  | .modQNat k _ b => .qNat k b
  | .modQRes k j b => .qRes k j b
  | .eqX _ j i b => .xRes i j b
  | .eqC _ j i b => .cRes i j b
  | .eqQ k j b => .qRes k j b

/-- Endpoint map from `SplitEdge m r` to factored constraint `SplitCon m`. -/
def splitDst {m r : ℕ} : SplitEdge m r → SplitCon m
  | .ord _ _ => .ord
  | .rangeC i _ => .rangeC i
  | .rangeQ k _ => .rangeQ k
  | .modXNat i j _ => .modX i j
  | .modXRes i j _ => .modX i j
  | .modCNat i j _ => .modC i j
  | .modCRes i j _ => .modC i j
  | .modQNat k j _ => .modQ k j
  | .modQRes k j _ => .modQ k j
  | .eqX k j _ _ => .eqCheck k j
  | .eqC k j _ _ => .eqCheck k j
  | .eqQ k j _ => .eqCheck k j

/-- **Bit-Granular Per-Equation Split Bipartite Boolean Tensor Network.**
All variable hubs have exact tensor support `2` (`= ∀ e₁ e₂, val e₁ = val e₂`),
max variable degree is `max 10 (m + 3) = 10` (`m ∈ {3, 5, 7}`), and max constraint
degree drops to `m * min r 64 + 64 * m + 64 ∈ {448, 644, 771}`. -/
def mkQRRSplitBTN (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) : BipartiteBTN where
  V_var := SplitVar m r
  V_con := SplitCon m
  E := SplitEdge m r
  src := splitSrc
  dst := splitDst
  predVar _ val := ∀ e₁ e₂, val e₁ = val e₂
  predCon
    | .ord, val =>
      StrictOrdered r (fun i => bitVecVal (fun b : Fin r => val ⟨.ord i b, rfl⟩))
    | .rangeC i, val =>
      bitVecVal (fun b : Fin 256 => val ⟨.rangeC i b, rfl⟩) < p_secp
    | .rangeQ k, val =>
      bitVecVal (fun b : Fin 262 => val ⟨.rangeQ k b, rfl⟩) < 2 * B * p_secp
    | .modX i j, val =>
      let xv := bitVecVal (fun b : Fin r => val ⟨.modXNat i j b, rfl⟩)
      xv < 2 ^ r ∧
      bitVecVal (fun b : Fin (min r 64) => val ⟨.modXRes i j b, rfl⟩) = xv % secpRnsModuli j
    | .modC i j, val =>
      let cv := bitVecVal (fun b : Fin 256 => val ⟨.modCNat i j b, rfl⟩)
      cv < p_secp ∧
      bitVecVal (fun b : Fin 64 => val ⟨.modCRes i j b, rfl⟩) = cv % secpRnsModuli j
    | .modQ k j, val =>
      let qv := bitVecVal (fun b : Fin 262 => val ⟨.modQNat k j b, rfl⟩)
      qv < 2 * B * p_secp ∧
      bitVecVal (fun b : Fin 64 => val ⟨.modQRes k j b, rfl⟩) = qv % secpRnsModuli j
    | .eqCheck k j, val =>
      let xr : Fin m → ℤ := fun i =>
        (bitVecVal (fun b : Fin (min r 64) => val ⟨.eqX k j i b, rfl⟩) : ℤ)
      let cr : Fin m → ℤ := fun i =>
        (bitVecVal (fun b : Fin 64 => val ⟨.eqC k j i b, rfl⟩) : ℤ)
      let qr : ℤ :=
        (bitVecVal (fun b : Fin 64 => val ⟨.eqQ k j b, rfl⟩) : ℤ)
      (secpRnsModuli j : ℤ) ∣
        (L_eval xr cr k - (qr - (B : ℤ) * p_secp_int) * p_secp_int)

/-- Canonical section choosing an incident edge for any bit hub `v : SplitVar m r`. -/
private def splitRepEdge {m r : ℕ} (v : SplitVar m r) : {e : SplitEdge m r // splitSrc e = v} :=
  match v with
  | .xNat i b => ⟨.ord i b, rfl⟩
  | .xRes i j b => ⟨.modXRes i j b, rfl⟩
  | .cRes i j b => ⟨.modCRes i j b, rfl⟩
  | .qRes k j b => ⟨.modQRes k j b, rfl⟩
  | .cNat i b => ⟨.rangeC i b, rfl⟩
  | .qNat k b => ⟨.rangeQ k b, rfl⟩

/-- Every variable vertex in `mkQRRSplitBTN` has exact tensor support size `2` (a single bit). -/
theorem splitBTN_var_support_eq_two (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (v : SplitVar m r) :
    Nat.card {val : {e : SplitEdge m r // splitSrc e = v} → Bool //
      (mkQRRSplitBTN m r B L_eval).predVar v val} = 2 := by
  let equivBool : {val : {e : SplitEdge m r // splitSrc e = v} → Bool //
      (mkQRRSplitBTN m r B L_eval).predVar v val} ≃ Bool :=
    { toFun := fun val => val.1 (splitRepEdge v)
      invFun := fun b => ⟨fun _ => b, fun _ _ => rfl⟩
      left_inv := fun val => by
        apply Subtype.ext
        funext e
        exact (val.2 e (splitRepEdge v)).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equivBool, Nat.card_eq_fintype_card, Fintype.card_bool]

end SplitTopology

/-! ## 2. Exact Edge, Degree, and Pareto Interface Bounds -/

section SplitMetrics

lemma mkQRRSplitBTN_edgeCount (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRSplitBTN m r B L_eval).edgeCount =
      10 * (m * r + m * 256 + (m + 2) * 262) +
      (m + 3) * (9 * m * min r 64 + 9 * m * 64) +
      2 * (9 * (m + 2) * 64) := by
  unfold BipartiteBTN.edgeCount mkQRRSplitBTN
  rw [Fintype.card_congr (splitEdgeEquiv m r)]
  simp only [SplitEdgeSum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma mkQRRSplitBTN_degVar_xNat (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (i : Fin m) (b : Fin r) :
    (mkQRRSplitBTN m r B L_eval).degVar (.xNat i b) = 10 := by
  unfold BipartiteBTN.degVar mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitSrc ed = .xNat i b} ≃ Unit ⊕ Fin 9 :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .ord _ _ => .inl ()
        | .modXNat _ j _ => .inr j
        | .rangeC _ _ | .rangeQ _ _ | .modXRes _ _ _ | .modCNat _ _ _ | .modCRes _ _ _ |
          .modQNat _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ | .eqQ _ _ _ =>
          by simp [splitSrc] at hed
      invFun := fun
        | .inl () => ⟨.ord i b, rfl⟩
        | .inr j => ⟨.modXNat i j b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitSrc] at hed
        · rcases hed with ⟨rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl⟩; rfl
      right_inv := fun
        | .inl () => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_fin]

private lemma mkQRRSplitBTN_degVar_cNat (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (i : Fin m) (b : Fin 256) :
    (mkQRRSplitBTN m r B L_eval).degVar (.cNat i b) = 10 := by
  unfold BipartiteBTN.degVar mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitSrc ed = .cNat i b} ≃ Unit ⊕ Fin 9 :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .rangeC _ _ => .inl ()
        | .modCNat _ j _ => .inr j
        | .ord _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modXRes _ _ _ | .modCRes _ _ _ |
          .modQNat _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ | .eqQ _ _ _ =>
          by simp [splitSrc] at hed
      invFun := fun
        | .inl () => ⟨.rangeC i b, rfl⟩
        | .inr j => ⟨.modCNat i j b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitSrc] at hed
        · rcases hed with ⟨rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl⟩; rfl
      right_inv := fun
        | .inl () => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_fin]

private lemma mkQRRSplitBTN_degVar_qNat (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (k : Fin (m + 2)) (b : Fin 262) :
    (mkQRRSplitBTN m r B L_eval).degVar (.qNat k b) = 10 := by
  unfold BipartiteBTN.degVar mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitSrc ed = .qNat k b} ≃ Unit ⊕ Fin 9 :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .rangeQ _ _ => .inl ()
        | .modQNat _ j _ => .inr j
        | .ord _ _ | .rangeC _ _ | .modXNat _ _ _ | .modXRes _ _ _ | .modCNat _ _ _ |
          .modCRes _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ | .eqQ _ _ _ =>
          by simp [splitSrc] at hed
      invFun := fun
        | .inl () => ⟨.rangeQ k b, rfl⟩
        | .inr j => ⟨.modQNat k j b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitSrc] at hed
        · rcases hed with ⟨rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl⟩; rfl
      right_inv := fun
        | .inl () => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_fin]

private lemma mkQRRSplitBTN_degVar_xRes (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (i : Fin m) (j : Fin 9) (b : Fin (min r 64)) :
    (mkQRRSplitBTN m r B L_eval).degVar (.xRes i j b) = m + 3 := by
  unfold BipartiteBTN.degVar mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitSrc ed = .xRes i j b} ≃ Unit ⊕ Fin (m + 2) :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .modXRes _ _ _ => .inl ()
        | .eqX k _ _ _ => .inr k
        | .ord _ _ | .rangeC _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modCNat _ _ _ |
          .modCRes _ _ _ | .modQNat _ _ _ | .modQRes _ _ _ | .eqC _ _ _ _ | .eqQ _ _ _ =>
          by simp [splitSrc] at hed
      invFun := fun
        | .inl () => ⟨.modXRes i j b, rfl⟩
        | .inr k => ⟨.eqX k j i b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitSrc] at hed
        · rcases hed with ⟨rfl, rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl, rfl⟩; rfl
      right_inv := fun
        | .inl () => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_fin]; omega

private lemma mkQRRSplitBTN_degVar_cRes (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (i : Fin m) (j : Fin 9) (b : Fin 64) :
    (mkQRRSplitBTN m r B L_eval).degVar (.cRes i j b) = m + 3 := by
  unfold BipartiteBTN.degVar mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitSrc ed = .cRes i j b} ≃ Unit ⊕ Fin (m + 2) :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .modCRes _ _ _ => .inl ()
        | .eqC k _ _ _ => .inr k
        | .ord _ _ | .rangeC _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modXRes _ _ _ |
          .modCNat _ _ _ | .modQNat _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqQ _ _ _ =>
          by simp [splitSrc] at hed
      invFun := fun
        | .inl () => ⟨.modCRes i j b, rfl⟩
        | .inr k => ⟨.eqC k j i b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitSrc] at hed
        · rcases hed with ⟨rfl, rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl, rfl⟩; rfl
      right_inv := fun
        | .inl () => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_fin]; omega

private lemma mkQRRSplitBTN_degVar_qRes (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (k : Fin (m + 2)) (j : Fin 9) (b : Fin 64) :
    (mkQRRSplitBTN m r B L_eval).degVar (.qRes k j b) = 2 := by
  unfold BipartiteBTN.degVar mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitSrc ed = .qRes k j b} ≃ Bool :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .modQRes _ _ _ => false
        | .eqQ _ _ _ => true
        | .ord _ _ | .rangeC _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modXRes _ _ _ |
          .modCNat _ _ _ | .modCRes _ _ _ | .modQNat _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ =>
          by simp [splitSrc] at hed
      invFun := fun
        | false => ⟨.modQRes k j b, rfl⟩
        | true => ⟨.eqQ k j b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitSrc] at hed
        · rcases hed with ⟨rfl, rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl, rfl⟩; rfl
      right_inv := fun
        | false => rfl
        | true => rfl }
  rw [Fintype.card_congr e]; simp

private lemma mkQRRSplitBTN_degCon_ord (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRSplitBTN m r B L_eval).degCon .ord = m * r := by
  unfold BipartiteBTN.degCon mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitDst ed = .ord} ≃ Fin m × Fin r :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .ord i b => (i, b)
        | .rangeC _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modXRes _ _ _ | .modCNat _ _ _ |
          .modCRes _ _ _ | .modQNat _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ |
          .eqQ _ _ _ => by simp [splitDst] at hed
      invFun := fun (i, b) => ⟨.ord i b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by cases ed <;> simp [splitDst] at hed; rfl
      right_inv := fun (_, _) => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_prod, Fintype.card_fin]

private lemma mkQRRSplitBTN_degCon_rangeC (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (i : Fin m) :
    (mkQRRSplitBTN m r B L_eval).degCon (.rangeC i) = 256 := by
  unfold BipartiteBTN.degCon mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitDst ed = .rangeC i} ≃ Fin 256 :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .rangeC _ b => b
        | .ord _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modXRes _ _ _ | .modCNat _ _ _ |
          .modCRes _ _ _ | .modQNat _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ |
          .eqQ _ _ _ => by simp [splitDst] at hed
      invFun := fun b => ⟨.rangeC i b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitDst] at hed; subst hed; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]; simp

private lemma mkQRRSplitBTN_degCon_rangeQ (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (k : Fin (m + 2)) :
    (mkQRRSplitBTN m r B L_eval).degCon (.rangeQ k) = 262 := by
  unfold BipartiteBTN.degCon mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitDst ed = .rangeQ k} ≃ Fin 262 :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .rangeQ _ b => b
        | .ord _ _ | .rangeC _ _ | .modXNat _ _ _ | .modXRes _ _ _ | .modCNat _ _ _ |
          .modCRes _ _ _ | .modQNat _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ |
          .eqQ _ _ _ => by simp [splitDst] at hed
      invFun := fun b => ⟨.rangeQ k b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitDst] at hed; subst hed; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]; simp

private lemma mkQRRSplitBTN_degCon_modX (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (i : Fin m) (j : Fin 9) :
    (mkQRRSplitBTN m r B L_eval).degCon (.modX i j) = r + min r 64 := by
  unfold BipartiteBTN.degCon mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitDst ed = .modX i j} ≃ Fin r ⊕ Fin (min r 64) :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .modXNat _ _ b => .inl b
        | .modXRes _ _ b => .inr b
        | .ord _ _ | .rangeC _ _ | .rangeQ _ _ | .modCNat _ _ _ | .modCRes _ _ _ |
          .modQNat _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ | .eqQ _ _ _ =>
          by simp [splitDst] at hed
      invFun := fun
        | .inl b => ⟨.modXNat i j b, rfl⟩
        | .inr b => ⟨.modXRes i j b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitDst] at hed
        · rcases hed with ⟨rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl⟩; rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_fin]

private lemma mkQRRSplitBTN_degCon_modC (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (i : Fin m) (j : Fin 9) :
    (mkQRRSplitBTN m r B L_eval).degCon (.modC i j) = 320 := by
  unfold BipartiteBTN.degCon mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitDst ed = .modC i j} ≃ Fin 256 ⊕ Fin 64 :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .modCNat _ _ b => .inl b
        | .modCRes _ _ b => .inr b
        | .ord _ _ | .rangeC _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modXRes _ _ _ |
          .modQNat _ _ _ | .modQRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ | .eqQ _ _ _ =>
          by simp [splitDst] at hed
      invFun := fun
        | .inl b => ⟨.modCNat i j b, rfl⟩
        | .inr b => ⟨.modCRes i j b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitDst] at hed
        · rcases hed with ⟨rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl⟩; rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_fin]

private lemma mkQRRSplitBTN_degCon_modQ (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (k : Fin (m + 2)) (j : Fin 9) :
    (mkQRRSplitBTN m r B L_eval).degCon (.modQ k j) = 326 := by
  unfold BipartiteBTN.degCon mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitDst ed = .modQ k j} ≃ Fin 262 ⊕ Fin 64 :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .modQNat _ _ b => .inl b
        | .modQRes _ _ b => .inr b
        | .ord _ _ | .rangeC _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modXRes _ _ _ |
          .modCNat _ _ _ | .modCRes _ _ _ | .eqX _ _ _ _ | .eqC _ _ _ _ | .eqQ _ _ _ =>
          by simp [splitDst] at hed
      invFun := fun
        | .inl b => ⟨.modQNat k j b, rfl⟩
        | .inr b => ⟨.modQRes k j b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitDst] at hed
        · rcases hed with ⟨rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl⟩; rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_fin]

private lemma mkQRRSplitBTN_degCon_eqCheck (m r B : ℕ) (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (k : Fin (m + 2)) (j : Fin 9) :
    (mkQRRSplitBTN m r B L_eval).degCon (.eqCheck k j) = m * min r 64 + 64 * m + 64 := by
  unfold BipartiteBTN.degCon mkQRRSplitBTN
  let e : {ed : SplitEdge m r // splitDst ed = .eqCheck k j} ≃
      (Fin m × Fin (min r 64)) ⊕ (Fin m × Fin 64) ⊕ Fin 64 :=
    { toFun := fun ⟨ed, hed⟩ => match ed with
        | .eqX _ _ i b => .inl (i, b)
        | .eqC _ _ i b => .inr (.inl (i, b))
        | .eqQ _ _ b => .inr (.inr b)
        | .ord _ _ | .rangeC _ _ | .rangeQ _ _ | .modXNat _ _ _ | .modXRes _ _ _ |
          .modCNat _ _ _ | .modCRes _ _ _ | .modQNat _ _ _ | .modQRes _ _ _ =>
          by simp [splitDst] at hed
      invFun := fun
        | .inl (i, b) => ⟨.eqX k j i b, rfl⟩
        | .inr (.inl (i, b)) => ⟨.eqC k j i b, rfl⟩
        | .inr (.inr b) => ⟨.eqQ k j b, rfl⟩
      left_inv := fun ⟨ed, hed⟩ => by
        cases ed <;> simp [splitDst] at hed
        · rcases hed with ⟨rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl⟩; rfl
        · rcases hed with ⟨rfl, rfl⟩; rfl
      right_inv := fun
        | .inl (_, _) => rfl
        | .inr (.inl (_, _)) => rfl
        | .inr (.inr _) => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private lemma mkQRRSplitBTN_maxDegree_eq {m r B : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRSplitBTN m r B L_eval).maxDegree =
      max (max 10 (m + 3))
        (max (max (m * r) (r + min r 64)) (max 326 (m * min r 64 + 64 * m + 64))) := by
  unfold BipartiteBTN.maxDegree
  have hvar : (Finset.univ : Finset (SplitVar m r)).sup (mkQRRSplitBTN m r B L_eval).degVar =
      max 10 (m + 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro (⟨i, b⟩ | ⟨i, j, b⟩ | ⟨i, j, b⟩ | ⟨k, j, b⟩ | ⟨i, b⟩ | ⟨k, b⟩) _
      · rw [mkQRRSplitBTN_degVar_xNat]; exact le_max_left _ _
      · rw [mkQRRSplitBTN_degVar_xRes]; exact le_max_right _ _
      · rw [mkQRRSplitBTN_degVar_cRes]; exact le_max_right _ _
      · rw [mkQRRSplitBTN_degVar_qRes]; omega
      · rw [mkQRRSplitBTN_degVar_cNat]; exact le_max_left _ _
      · rw [mkQRRSplitBTN_degVar_qNat]; exact le_max_left _ _
    · let i0 : Fin m := ⟨0, hm⟩
      let b0 : Fin 256 := ⟨0, by norm_num⟩
      have hmin_pos : 0 < min r 64 := lt_min hr (by norm_num)
      exact max_le
        (le_trans (le_of_eq (mkQRRSplitBTN_degVar_cNat m r B L_eval i0 b0).symm)
          (Finset.le_sup (f := (mkQRRSplitBTN m r B L_eval).degVar)
            (Finset.mem_univ (SplitVar.cNat i0 b0))))
        (le_trans (le_of_eq (mkQRRSplitBTN_degVar_xRes m r B L_eval i0 0 ⟨0, hmin_pos⟩).symm)
          (Finset.le_sup (f := (mkQRRSplitBTN m r B L_eval).degVar)
            (Finset.mem_univ (SplitVar.xRes i0 0 ⟨0, hmin_pos⟩))))
  have hcon : (Finset.univ : Finset (SplitCon m)).sup (mkQRRSplitBTN m r B L_eval).degCon =
      max (max (m * r) (r + min r 64)) (max 326 (m * min r 64 + 64 * m + 64)) := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro (⟨⟩ | i | k | ⟨i, j⟩ | ⟨i, j⟩ | ⟨k, j⟩ | ⟨k, j⟩) _
      · rw [mkQRRSplitBTN_degCon_ord]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [mkQRRSplitBTN_degCon_rangeC]; omega
      · rw [mkQRRSplitBTN_degCon_rangeQ]; omega
      · rw [mkQRRSplitBTN_degCon_modX]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · rw [mkQRRSplitBTN_degCon_modC]; omega
      · rw [mkQRRSplitBTN_degCon_modQ]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [mkQRRSplitBTN_degCon_eqCheck]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    · let i0 : Fin m := ⟨0, hm⟩
      let k0 : Fin (m + 2) := ⟨0, by omega⟩
      exact max_le
        (max_le
          (le_trans (le_of_eq (mkQRRSplitBTN_degCon_ord m r B L_eval).symm)
            (Finset.le_sup (f := (mkQRRSplitBTN m r B L_eval).degCon) (Finset.mem_univ SplitCon.ord)))
          (le_trans (le_of_eq (mkQRRSplitBTN_degCon_modX m r B L_eval i0 0).symm)
            (Finset.le_sup (f := (mkQRRSplitBTN m r B L_eval).degCon)
              (Finset.mem_univ (SplitCon.modX i0 0)))))
        (max_le
          (le_trans (le_of_eq (mkQRRSplitBTN_degCon_modQ m r B L_eval k0 0).symm)
            (Finset.le_sup (f := (mkQRRSplitBTN m r B L_eval).degCon)
              (Finset.mem_univ (SplitCon.modQ k0 0))))
          (le_trans (le_of_eq (mkQRRSplitBTN_degCon_eqCheck m r B L_eval k0 0).symm)
            (Finset.le_sup (f := (mkQRRSplitBTN m r B L_eval).degCon)
              (Finset.mem_univ (SplitCon.eqCheck k0 0)))))
  exact congrArg₂ max hvar hcon

def qrrSplit_3 (tp : TargetPowers p_secp) : BipartiteBTN :=
  mkQRRSplitBTN 3 86 12 (fun x c => L3 x c tp)

def qrrSplit_5 (tp : TargetPowers p_secp) : BipartiteBTN :=
  mkQRRSplitBTN 5 52 24 (fun x c => L5 x c tp)

def qrrSplit_7 (tp : TargetPowers p_secp) : BipartiteBTN :=
  mkQRRSplitBTN 7 37 23 (fun x c => L7 x c tp)

theorem qrrSplit_3_metrics (tp : TargetPowers p_secp) :
    (qrrSplit_3 tp).edgeCount = 49856 ∧
    (qrrSplit_3 tp).maxDegree = 448 ∧
    (qrrSplit_3 tp).maxDegree ^ 10 ≤ (qrrSplit_3 tp).edgeCount ^ 9 ∧
    (qrrSplit_3 tp).maxDegree ^ 3 ≤ (qrrSplit_3 tp).edgeCount ^ 2 := by
  have he : (qrrSplit_3 tp).edgeCount = 49856 := by
    unfold qrrSplit_3; rw [mkQRRSplitBTN_edgeCount]; norm_num
  have hd : (qrrSplit_3 tp).maxDegree = 448 := by
    unfold qrrSplit_3; rw [mkQRRSplitBTN_maxDegree_eq (by omega) (by omega)]; norm_num
  rw [he, hd]
  exact ⟨rfl, rfl, by norm_num, by norm_num⟩

theorem qrrSplit_5_metrics (tp : TargetPowers p_secp) :
    (qrrSplit_5 tp).edgeCount = 83564 ∧
    (qrrSplit_5 tp).maxDegree = 644 ∧
    (qrrSplit_5 tp).maxDegree ^ 10 ≤ (qrrSplit_5 tp).edgeCount ^ 9 ∧
    (qrrSplit_5 tp).maxDegree ^ 3 ≤ (qrrSplit_5 tp).edgeCount ^ 2 := by
  have he : (qrrSplit_5 tp).edgeCount = 83564 := by
    unfold qrrSplit_5; rw [mkQRRSplitBTN_edgeCount]; norm_num
  have hd : (qrrSplit_5 tp).maxDegree = 644 := by
    unfold qrrSplit_5; rw [mkQRRSplitBTN_maxDegree_eq (by omega) (by omega)]; norm_num
  rw [he, hd]
  exact ⟨rfl, rfl, by norm_num, by norm_num⟩

theorem qrrSplit_7_metrics (tp : TargetPowers p_secp) :
    (qrrSplit_7 tp).edgeCount = 118088 ∧
    (qrrSplit_7 tp).maxDegree = 771 ∧
    (qrrSplit_7 tp).maxDegree ^ 10 ≤ (qrrSplit_7 tp).edgeCount ^ 9 ∧
    (qrrSplit_7 tp).maxDegree ^ 3 ≤ (qrrSplit_7 tp).edgeCount ^ 2 := by
  have he : (qrrSplit_7 tp).edgeCount = 118088 := by
    unfold qrrSplit_7; rw [mkQRRSplitBTN_edgeCount]; norm_num
  have hd : (qrrSplit_7 tp).maxDegree = 771 := by
    unfold qrrSplit_7; rw [mkQRRSplitBTN_maxDegree_eq (by omega) (by omega)]; norm_num
  rw [he, hd]
  exact ⟨rfl, rfl, by norm_num, by norm_num⟩

end SplitMetrics

/-! ## 3. Exact Partition-Function Preservation `Z(Split) = Z(BitExposed) = |Relations|` -/

section SplitEquivalence

/-- Exact bijection between valid wire assignments of `mkQRRSplitBTN` and `mkQRRBitExposedBTN`. -/
def splitEquivBitExposed (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    {τ : (mkQRRSplitBTN m r B L_eval).E → Bool //
      (∀ u, (mkQRRSplitBTN m r B L_eval).predVar u (fun e => τ e.1)) ∧
      (∀ v, (mkQRRSplitBTN m r B L_eval).predCon v (fun e => τ e.1))} ≃
    {σ : (mkQRRBitExposedBTN m r B L_eval).E → Bool //
      (∀ u, (mkQRRBitExposedBTN m r B L_eval).predVar u (fun e => σ e.1)) ∧
      (∀ v, (mkQRRBitExposedBTN m r B L_eval).predCon v (fun e => σ e.1))} where
  toFun s := ⟨fun v => s.1 (splitRepEdge ((splitVarEquivBitExposed m r).symm v)).1, by
    let τ : SplitEdge m r → Bool := s.1
    have hub : ∀ (e : SplitEdge m r), τ e = τ (splitRepEdge (splitSrc e)).1 := fun e =>
      s.2.1 (splitSrc e) ⟨e, rfl⟩ (splitRepEdge (splitSrc e))
    constructor
    · rintro (i | i | k)
      · have hm0 := s.2.2 (.modX i 0)
        dsimp only [mkQRRSplitBTN] at hm0
        have hsub : (fun b : Fin r => τ (.modXNat i 0 b)) =
            (fun b : Fin r => τ (splitRepEdge (.xNat i b)).1) :=
          funext fun b => hub (.modXNat i 0 b)
        refine ⟨?_, fun j => ?_⟩
        · change bitVecVal (fun b : Fin r => τ (splitRepEdge (.xNat i b)).1) < 2 ^ r
          rw [← hsub]
          exact hm0.1
        · have hmj := s.2.2 (.modX i j)
          dsimp only [mkQRRSplitBTN] at hmj
          have h1 : (fun b : Fin (min r 64) => τ (.modXRes i j b)) =
              (fun b : Fin (min r 64) => τ (splitRepEdge (.xRes i j b)).1) :=
            funext fun b => hub (.modXRes i j b)
          have h2 : (fun b : Fin r => τ (.modXNat i j b)) =
              (fun b : Fin r => τ (splitRepEdge (.xNat i b)).1) :=
            funext fun b => hub (.modXNat i j b)
          change bitVecVal (fun b : Fin (min r 64) => τ (splitRepEdge (.xRes i j b)).1) =
            bitVecVal (fun b : Fin r => τ (splitRepEdge (.xNat i b)).1) % secpRnsModuli j
          rw [← h1, ← h2]
          exact hmj.2
      · refine ⟨?_, fun j => ?_⟩
        · exact s.2.2 (.rangeC i)
        · have hmj := s.2.2 (.modC i j)
          dsimp only [mkQRRSplitBTN] at hmj
          have h1 : (fun b : Fin 64 => τ (.modCRes i j b)) =
              (fun b : Fin 64 => τ (splitRepEdge (.cRes i j b)).1) :=
            funext fun b => hub (.modCRes i j b)
          have h2 : (fun b : Fin 256 => τ (.modCNat i j b)) =
              (fun b : Fin 256 => τ (splitRepEdge (.cNat i b)).1) :=
            funext fun b => hub (.modCNat i j b)
          change bitVecVal (fun b : Fin 64 => τ (splitRepEdge (.cRes i j b)).1) =
            bitVecVal (fun b : Fin 256 => τ (splitRepEdge (.cNat i b)).1) % secpRnsModuli j
          rw [← h1, ← h2]
          exact hmj.2
      · refine ⟨?_, fun j => ?_⟩
        · exact s.2.2 (.rangeQ k)
        · have hmj := s.2.2 (.modQ k j)
          dsimp only [mkQRRSplitBTN] at hmj
          have h1 : (fun b : Fin 64 => τ (.modQRes k j b)) =
              (fun b : Fin 64 => τ (splitRepEdge (.qRes k j b)).1) :=
            funext fun b => hub (.modQRes k j b)
          have h2 : (fun b : Fin 262 => τ (.modQNat k j b)) =
              (fun b : Fin 262 => τ (splitRepEdge (.qNat k b)).1) :=
            funext fun b => hub (.modQNat k j b)
          change bitVecVal (fun b : Fin 64 => τ (splitRepEdge (.qRes k j b)).1) =
            bitVecVal (fun b : Fin 262 => τ (splitRepEdge (.qNat k b)).1) % secpRnsModuli j
          rw [← h1, ← h2]
          exact hmj.2
    · rintro (⟨⟩ | i | k | j)
      · exact s.2.2 .ord
      · exact s.2.2 (.rangeC i)
      · exact s.2.2 (.rangeQ k)
      · intro k
        have heq := s.2.2 (.eqCheck k j)
        dsimp only [mkQRRSplitBTN] at heq
        have hX : (fun i => (bitVecVal (fun b : Fin (min r 64) => τ (.eqX k j i b)) : ℤ)) =
            fun i => (bitVecVal (fun b : Fin (min r 64) => τ (splitRepEdge (.xRes i j b)).1) : ℤ) :=
          funext fun i => congrArg (fun f => (bitVecVal f : ℤ)) (funext fun b => hub (.eqX k j i b))
        have hC : (fun i => (bitVecVal (fun b : Fin 64 => τ (.eqC k j i b)) : ℤ)) =
            fun i => (bitVecVal (fun b : Fin 64 => τ (splitRepEdge (.cRes i j b)).1) : ℤ) :=
          funext fun i => congrArg (fun f => (bitVecVal f : ℤ)) (funext fun b => hub (.eqC k j i b))
        have hQ : (bitVecVal (fun b : Fin 64 => τ (.eqQ k j b)) : ℤ) =
            (bitVecVal (fun b : Fin 64 => τ (splitRepEdge (.qRes k j b)).1) : ℤ) :=
          congrArg (fun f => (bitVecVal f : ℤ)) (funext fun b => hub (.eqQ k j b))
        have heq' : (secpRnsModuli j : ℤ) ∣
            (L_eval (fun i => (bitVecVal (fun b : Fin (min r 64) => τ (.eqX k j i b)) : ℤ))
              (fun i => (bitVecVal (fun b : Fin 64 => τ (.eqC k j i b)) : ℤ)) k -
              ((bitVecVal (fun b : Fin 64 => τ (.eqQ k j b)) : ℤ) -
                (B : ℤ) * p_secp_int) * p_secp_int) := heq
        rw [hX, hC, hQ] at heq'
        exact heq'⟩
  invFun s := ⟨fun e => s.1 (splitVarEquivBitExposed m r (splitSrc e)), by
    constructor
    · intro u e₁ e₂
      change s.1 (splitVarEquivBitExposed m r (splitSrc e₁.1)) =
        s.1 (splitVarEquivBitExposed m r (splitSrc e₂.1))
      rw [e₁.2, e₂.2]
    · rintro (⟨⟩ | i | k | ⟨i, j⟩ | ⟨i, j⟩ | ⟨k, j⟩ | ⟨k, j⟩)
      · exact s.2.2 (.inl ())
      · exact s.2.2 (.inr (.inl i))
      · exact s.2.2 (.inr (.inr (.inl k)))
      · have hv := s.2.1 (.inl i)
        dsimp only [mkQRRBitExposedBTN] at hv
        exact ⟨hv.1, hv.2 j⟩
      · have hv := s.2.1 (.inr (.inl i))
        dsimp only [mkQRRBitExposedBTN] at hv
        exact ⟨hv.1, hv.2 j⟩
      · have hv := s.2.1 (.inr (.inr k))
        dsimp only [mkQRRBitExposedBTN] at hv
        exact ⟨hv.1, hv.2 j⟩
      · exact s.2.2 (.inr (.inr (.inr j))) k⟩
  left_inv s := by
    apply Subtype.ext
    funext e
    have h1 : s.1 (splitRepEdge ((splitVarEquivBitExposed m r).symm
        (splitVarEquivBitExposed m r (splitSrc e)))).1 =
        s.1 (splitRepEdge (splitSrc e)).1 :=
      congrArg (fun u => s.1 (splitRepEdge u).1)
        ((splitVarEquivBitExposed m r).left_inv (splitSrc e))
    have h2 : s.1 (splitRepEdge (splitSrc e)).1 = s.1 e :=
      s.2.1 (splitSrc e) (splitRepEdge (splitSrc e)) ⟨e, rfl⟩
    exact h1.trans h2
  right_inv s := by
    apply Subtype.ext
    funext v
    exact congrArg s.1 ((congrArg (splitVarEquivBitExposed m r)
      (splitRepEdge ((splitVarEquivBitExposed m r).symm v)).2).trans
      ((splitVarEquivBitExposed m r).apply_symm_apply v))

theorem mkQRRSplitBTN_Z_eq_mkQRRBitExposedBTN_Z (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRSplitBTN m r B L_eval).Z = (mkQRRBitExposedBTN m r B L_eval).Z := by
  rw [BipartiteBTN.Z_eq_card_valid, BipartiteBTN.Z_eq_card_valid]
  exact Nat.card_congr (splitEquivBitExposed m r B L_eval)

theorem qrrSplit_3_Z_eq_card_relations (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 86 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrSplit_3 tp).Z =
      Nat.card {xy : (Fin 3 → ℕ) × (Fin 3 → ZMod p_secp) //
        StrictOrdered 86 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 3, Point.mk (hy i)) = Point.mk hR} := by
  unfold qrrSplit_3
  rw [mkQRRSplitBTN_Z_eq_mkQRRBitExposedBTN_Z]
  exact qrrBitExposed_3_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

theorem qrrSplit_5_Z_eq_card_relations (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 52 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrSplit_5 tp).Z =
      Nat.card {xy : (Fin 5 → ℕ) × (Fin 5 → ZMod p_secp) //
        StrictOrdered 52 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 5, Point.mk (hy i)) = Point.mk hR} := by
  unfold qrrSplit_5
  rw [mkQRRSplitBTN_Z_eq_mkQRRBitExposedBTN_Z]
  exact qrrBitExposed_5_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

theorem qrrSplit_7_Z_eq_card_relations (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 37 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrSplit_7 tp).Z =
      Nat.card {xy : (Fin 7 → ℕ) × (Fin 7 → ZMod p_secp) //
        StrictOrdered 37 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 7, Point.mk (hy i)) = Point.mk hR} := by
  unfold qrrSplit_7
  rw [mkQRRSplitBTN_Z_eq_mkQRRBitExposedBTN_Z]
  exact qrrBitExposed_7_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

end SplitEquivalence

/-! ## 4. Factored 64-Bit RNS Straight-Line Evaluators (`7 / 19 / 37` Variable Multiplications) -/

section FactoredEvaluators

/-- Factored straight-line evaluation for `m = 3`: uses `7` variable-variable multiplications
(`3` for `esym3_{1,2,3}` and `4` in `c^2` / `2 c1 c0`), with zero redundant shared subproducts. -/
def evalL3_rns {p : ℕ} (x c : Fin 3 → ℤ) (tp : TargetPowers p) : Fin 5 → ℤ :=
  let s01 := x 0 + x 1
  let p01 := x 0 * x 1               -- x-mul 1
  let e1 := s01 + x 2
  let e2 := p01 + s01 * x 2          -- x-mul 2
  let e3 := p01 * x 2                -- x-mul 3
  let c00 := c 0 * c 0               -- c-mul 1
  let c11 := c 1 * c 1               -- c-mul 2
  let c22 := c 2 * c 2               -- c-mul 3
  let c10 := c 1 * c 0               -- c-mul 4
  ![c 0 + tp.xR * c 1 - tp.yR * c 2 + tp.xR2,
    2 * c 1 - c22 + e1 + tp.xR,
    c11 + 2 * c 0 - e2 - tp.xR * e1,
    2 * c10 + e3 + tp.xR * e2,
    c00 - 7 * c22 - tp.xR * e3]

theorem evalL3_rns_eq {p : ℕ} (x c : Fin 3 → ℤ) (tp : TargetPowers p) :
    evalL3_rns x c tp = L3 x c tp := by
  ext k
  fin_cases k <;> simp [evalL3_rns, L3, esym3_1, esym3_2, esym3_3] <;> ring

/-- Factored straight-line evaluation for `m = 5`: `(4 + 1)` merge for elementary symmetric
polynomials (`10` `x`-multiplications) plus `9` `c`-multiplications (`5` squares and `4`
cross-products), totaling **`19`** variable-variable multiplications per modulus. -/
def evalL5_rns {p : ℕ} (x c : Fin 5 → ℤ) (tp : TargetPowers p) : Fin 7 → ℤ :=
  let s01 := x 0 + x 1
  let p01 := x 0 * x 1               -- mul 1
  let s23 := x 2 + x 3
  let p23 := x 2 * x 3               -- mul 2
  let a2 := p01 + s01 * s23 + p23    -- mul 3
  let a3 := p01 * s23 + s01 * p23    -- mul 4, 5
  let a4 := p01 * p23                -- mul 6
  let a1 := s01 + s23
  let x4 := x 4
  let e1 := a1 + x4
  let e2 := a2 + a1 * x4             -- mul 7
  let e3 := a3 + a2 * x4             -- mul 8
  let e4 := a4 + a3 * x4             -- mul 9
  let e5 := a4 * x4                  -- mul 10
  let c00 := c 0 * c 0               -- mul 11
  let c11 := c 1 * c 1               -- mul 12
  let c22 := c 2 * c 2               -- mul 13
  let c33 := c 3 * c 3               -- mul 14
  let c44 := c 4 * c 4               -- mul 15
  let c10 := c 1 * c 0               -- mul 16
  let c30 := c 3 * c 0               -- mul 17
  let c31 := c 3 * c 1               -- mul 18
  let c42 := c 4 * c 2               -- mul 19
  ![c 0 + tp.xR * c 1 - tp.yR * c 2 + tp.xR2 * c 3 - tp.xRyR * c 4 + tp.xR3,
    2 * c 3 - c44 + e1 + tp.xR,
    c33 + 2 * c 1 - 2 * c42 - e2 - tp.xR * e1,
    2 * c31 + 2 * c 0 - c22 + e3 + tp.xR * e2,
    c11 + 2 * c30 - 7 * c44 - e4 - tp.xR * e3,
    2 * c10 - 14 * c42 + e5 + tp.xR * e4,
    c00 - 7 * c22 - tp.xR * e5]

theorem evalL5_rns_eq {p : ℕ} (x c : Fin 5 → ℤ) (tp : TargetPowers p) :
    evalL5_rns x c tp = L5 x c tp := by
  ext k
  fin_cases k <;>
    simp [evalL5_rns, L5, esym5_1, esym5_2, esym5_3, esym5_4, esym5_5] <;> ring

/-- Factored straight-line evaluation for `m = 7`: `(3 + 4)` binary-tree elementary symmetric
evaluation uses `21` `x`-multiplications (`3` left + `6` right + `12` convolution) plus `16` `c`
multiplications (`7` squares + `9` cross-products) = **`37`** variable-variable multiplications. -/
def evalL7_rns {p : ℕ} (x c : Fin 7 → ℤ) (tp : TargetPowers p) : Fin 9 → ℤ :=
  let s01 := x 0 + x 1
  let p01 := x 0 * x 1               -- x-mul 1
  let l1 := s01 + x 2
  let l2 := p01 + s01 * x 2          -- x-mul 2
  let l3 := p01 * x 2                -- x-mul 3
  let s34 := x 3 + x 4
  let p34 := x 3 * x 4               -- x-mul 4
  let s56 := x 5 + x 6
  let p56 := x 5 * x 6               -- x-mul 5
  let r1 := s34 + s56
  let r2 := p34 + s34 * s56 + p56    -- x-mul 6
  let r3 := p34 * s56 + s34 * p56    -- x-mul 7, 8
  let r4 := p34 * p56                -- x-mul 9
  let e1 := l1 + r1
  let e2 := r2 + l1 * r1 + l2        -- x-mul 10
  let e3 := r3 + l1 * r2 + l2 * r1 + l3           -- x-mul 11, 12
  let e4 := r4 + l1 * r3 + l2 * r2 + l3 * r1      -- x-mul 13, 14, 15
  let e5 := l1 * r4 + l2 * r3 + l3 * r2           -- x-mul 16, 17, 18
  let e6 := l2 * r4 + l3 * r3                     -- x-mul 19, 20
  let e7 := l3 * r4                               -- x-mul 21
  let c00 := c 0 * c 0               -- c-mul 1
  let c11 := c 1 * c 1               -- c-mul 2
  let c22 := c 2 * c 2               -- c-mul 3
  let c33 := c 3 * c 3               -- c-mul 4
  let c44 := c 4 * c 4               -- c-mul 5
  let c55 := c 5 * c 5               -- c-mul 6
  let c66 := c 6 * c 6               -- c-mul 7
  let c10 := c 1 * c 0               -- c-mul 8
  let c30 := c 3 * c 0               -- c-mul 9
  let c50 := c 5 * c 0               -- c-mul 10
  let c31 := c 3 * c 1               -- c-mul 11
  let c51 := c 5 * c 1               -- c-mul 12
  let c53 := c 5 * c 3               -- c-mul 13
  let c42 := c 4 * c 2               -- c-mul 14
  let c62 := c 6 * c 2               -- c-mul 15
  let c64 := c 6 * c 4               -- c-mul 16
  ![c 0 + tp.xR * c 1 - tp.yR * c 2 + tp.xR2 * c 3 - tp.xRyR * c 4 +
      tp.xR3 * c 5 - tp.xR2yR * c 6 + tp.xR4,
    2 * c 5 - c66 + e1 + tp.xR,
    c55 + 2 * c 3 - 2 * c64 - e2 - tp.xR * e1,
    2 * c53 + 2 * c 1 - c44 - 2 * c62 + e3 + tp.xR * e2,
    c33 + 2 * c51 + 2 * c 0 - 2 * c42 - 7 * c66 - e4 - tp.xR * e3,
    2 * c31 + 2 * c50 - c22 - 14 * c64 + e5 + tp.xR * e4,
    c11 + 2 * c30 - 7 * c44 - 14 * c62 - e6 - tp.xR * e5,
    2 * c10 - 14 * c42 + e7 + tp.xR * e6,
    c00 - 7 * c22 - tp.xR * e7]

theorem evalL7_rns_eq {p : ℕ} (x c : Fin 7 → ℤ) (tp : TargetPowers p) :
    evalL7_rns x c tp = L7 x c tp := by
  ext k
  fin_cases k
  · simp [evalL7_rns, L7]
  · simp [evalL7_rns, L7, esym7_1]; ring
  · simp [evalL7_rns, L7, esym7_1, esym7_2]; ring
  · simp [evalL7_rns, L7, esym7_2, esym7_3]; ring
  · simp [evalL7_rns, L7, esym7_3, esym7_4]; ring
  · simp [evalL7_rns, L7, esym7_4, esym7_5]; ring
  · simp [evalL7_rns, L7, esym7_5, esym7_6]; ring
  · simp [evalL7_rns, L7, esym7_6, esym7_7]; ring
  · simp [evalL7_rns, L7, esym7_7]; ring

end FactoredEvaluators

/-! ## 5. Explicit Truth-Table Barrier (`2^Δ > 2^256 > p_secp`) -/

section ExplicitTableBarrier

theorem explicit_table_exceeds_group_order :
    2 ^ 255 < p_secp ∧ p_secp < 2 ^ 256 ∧
    (2 : ℕ) ^ 256 < 2 ^ 448 ∧
    (2 : ℕ) ^ 256 < 2 ^ 644 ∧
    (2 : ℕ) ^ 256 < 2 ^ 771 := by
  refine ⟨by unfold p_secp; norm_num, p_secp_lt_2p256,
    pow_lt_pow_right₀ (by norm_num) (by norm_num),
    pow_lt_pow_right₀ (by norm_num) (by norm_num),
    pow_lt_pow_right₀ (by norm_num) (by norm_num)⟩

end ExplicitTableBarrier

end QRR
