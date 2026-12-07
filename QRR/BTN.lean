import QRR.SecpPrimeCerts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Theorem 4 & Corollary 4.1: Exact Bipartite BTN Specification & Counting Bijection

This module formalizes:
- Binary wire encodings (`bitVecVal`, `ofNatBits`, `bitsEquivFin`).
- The general finite bipartite Boolean Tensor Network (`BipartiteBTN`) with `{0, 1}`-valued
  indicator tensors on variable vertices `V_var` and constraint vertices `V_con`, exact partition
  function `Z`, and exact equality `Z_eq_card_valid`.
- The parameterized QRR-RNS Bipartite BTN (`qrrBTN`) and its concrete secp256k1 instances
  `qrrBTN_3` (`m = 3, r = 86`), `qrrBTN_5` (`m = 5, r = 52`), and `qrrBTN_7` (`m = 7, r = 37`).
- **Corollary 4.1 (`qrrBTN_3_Z_eq_card_relations`, `qrrBTN_5_Z_eq_card_relations`,
  `qrrBTN_7_Z_eq_card_relations`)**: Exact partition-function bijection with zero false positives,
  zero missed decompositions, and exact multiplicity 1.
- Exact secp256k1 edge/degree counts and interface inequalities `Δ^10 ≤ E^9` (for both the
  RNS-fused domain-encoder topology and the bit-exposed range-check variant `qrrBitExposedBTN`).
-/

namespace QRR

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## Binary Wire Encoding -/

section BitVecEncoding

def bitVecVal {w : ℕ} (b : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, if b i then 2 ^ i.1 else 0

def ofNatBits (w n : ℕ) : Fin w → Bool :=
  fun i => n.testBit i.1

lemma bitVecVal_lt {w : ℕ} (b : Fin w → Bool) : bitVecVal b < 2 ^ w := by
  induction w with
  | zero =>
    simp [bitVecVal]
  | succ w ih =>
    unfold bitVecVal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih' : (∑ i : Fin w, if b i.castSucc then 2 ^ i.1 else 0) < 2 ^ w :=
      ih (fun i => b i.castSucc)
    have hlast : (if b (Fin.last w) then 2 ^ w else 0) ≤ 2 ^ w := by
      split_ifs <;> omega
    have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by ring
    omega

lemma bitVecVal_ofNatBits {w n : ℕ} (hn : n < 2 ^ w) :
    bitVecVal (ofNatBits w n) = n := by
  induction w generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    simp [bitVecVal]
  | succ w ih =>
    unfold bitVecVal ofNatBits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih' : (∑ i : Fin w, if n.testBit i.1 then 2 ^ i.1 else 0) = n % 2 ^ w := by
      have hsub : ∀ i : Fin w, n.testBit i.1 = (n % 2 ^ w).testBit i.1 := by
        intro i
        rw [Nat.testBit_mod_two_pow, decide_eq_true i.2, Bool.true_and]
      simp_rw [hsub]
      exact ih (Nat.mod_lt n (by positivity))
    have hdiv_mod := Nat.div_add_mod n (2 ^ w)
    have htop : n.testBit w = decide (n / 2 ^ w % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
    have hq_lt2 : n / 2 ^ w < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith [show 2 ^ (w + 1) = 2 * 2 ^ w by ring]
    rw [ih', htop]
    cases hq : n / 2 ^ w with
    | zero =>
      simp [hq] at hdiv_mod ⊢
      omega
    | succ k =>
      cases k with
      | zero =>
        simp [hq] at hdiv_mod ⊢
        omega
      | succ k' =>
        rw [hq] at hq_lt2
        omega

lemma ofNatBits_bitVecVal {w : ℕ} (b : Fin w → Bool) :
    ofNatBits w (bitVecVal b) = b := by
  ext i
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    unfold ofNatBits bitVecVal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set lo := ∑ j : Fin w, if b j.castSucc then 2 ^ j.1 else 0
    have hlo : lo < 2 ^ w := bitVecVal_lt (fun j => b j.castSucc)
    by_cases hi : i.1 < w
    · let j : Fin w := ⟨i.1, hi⟩
      have hcast : j.castSucc = i := Fin.ext rfl
      have hih := ih (fun k => b k.castSucc) j
      unfold ofNatBits bitVecVal at hih
      rw [hcast] at hih
      split_ifs with hlast
      · rw [add_comm lo (2 ^ w), Nat.testBit_two_pow_add_gt hi, hih]
      · rw [add_zero, hih]
    · have hilast : i = Fin.last w := by
        apply Fin.ext
        rw [Fin.val_last]
        have := i.2
        omega
      subst hilast
      simp only [Fin.val_last]
      split_ifs with hlast
      · rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (lo + 2 ^ w) / 2 ^ w = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlo]
        simp [hdiv, hlast]
      · rw [add_zero, Nat.testBit_eq_decide_div_mod_eq]
        rw [Nat.div_eq_of_lt hlo]
        simp [hlast]

def bitsEquivFin (w : ℕ) : (Fin w → Bool) ≃ Fin (2 ^ w) where
  toFun b := ⟨bitVecVal b, bitVecVal_lt b⟩
  invFun x := ofNatBits w x.1
  left_inv b := ofNatBits_bitVecVal b
  right_inv x := Fin.ext (bitVecVal_ofNatBits x.2)

end BitVecEncoding

/-! ## General Finite Bipartite Boolean Tensor Network -/

/-- A bipartite Boolean Tensor Network with binary (`Bool`) wires and `{0, 1}`-valued
indicator constraint tensors at every left (`V_var`) and right (`V_con`) vertex. -/
structure BipartiteBTN where
  V_var : Type
  V_con : Type
  E : Type
  [fintypeVar : Fintype V_var]
  [fintypeCon : Fintype V_con]
  [fintypeE : Fintype E]
  [decVar : DecidableEq V_var]
  [decCon : DecidableEq V_con]
  src : E → V_var
  dst : E → V_con
  predVar : (u : V_var) → ({e : E // src e = u} → Bool) → Prop
  predCon : (v : V_con) → ({e : E // dst e = v} → Bool) → Prop

attribute [instance] BipartiteBTN.fintypeVar BipartiteBTN.fintypeCon BipartiteBTN.fintypeE
  BipartiteBTN.decVar BipartiteBTN.decCon

namespace BipartiteBTN

/-- Total number of binary edges. -/
def edgeCount (N : BipartiteBTN) : ℕ := Fintype.card N.E

/-- Degree of a variable-side vertex `u ∈ V_var`. -/
def degVar (N : BipartiteBTN) (u : N.V_var) : ℕ :=
  Fintype.card {e : N.E // N.src e = u}

/-- Degree of a constraint-side vertex `v ∈ V_con`. -/
def degCon (N : BipartiteBTN) (v : N.V_con) : ℕ :=
  Fintype.card {e : N.E // N.dst e = v}

/-- Maximum vertex degree `Δ(N)` across both sides of the bipartition. -/
def maxDegree (N : BipartiteBTN) : ℕ :=
  max (Finset.univ.sup N.degVar) (Finset.univ.sup N.degCon)

/-- Exact partition function `Z(N)` (contraction over all Boolean edge assignments). -/
noncomputable def Z (N : BipartiteBTN) : ℕ := by
  classical
  exact ∑ σ : N.E → Bool,
    (∏ u : N.V_var, if N.predVar u (fun e => σ e.1) then 1 else 0) *
      (∏ v : N.V_con, if N.predCon v (fun e => σ e.1) then 1 else 0)

theorem Z_eq_card_valid (N : BipartiteBTN) :
    N.Z = Nat.card {σ : N.E → Bool //
      (∀ u, N.predVar u (fun e => σ e.1)) ∧ (∀ v, N.predCon v (fun e => σ e.1))} := by
  classical
  rw [Nat.card_eq_fintype_card]
  unfold Z
  have hterm : ∀ σ : N.E → Bool,
      (∏ u : N.V_var, if N.predVar u (fun e => σ e.1) then 1 else 0) *
        (∏ v : N.V_con, if N.predCon v (fun e => σ e.1) then 1 else 0) =
      if (∀ u, N.predVar u (fun e => σ e.1)) ∧ (∀ v, N.predCon v (fun e => σ e.1))
      then 1 else 0 := by
    intro σ
    rw [Finset.prod_boole, Finset.prod_boole]
    split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
  rw [Fintype.card_subtype]

end BipartiteBTN

/-! ## Strict Ordering & QRR-RNS Bipartite Tensor Network Topology -/

/-- Strict factor-base `x`-coordinate ordering `0 < x_0 < x_1 < ... < x_{m-1} < 2^r`. -/
def StrictOrdered {m : ℕ} (r : ℕ) (x : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, 0 < x i ∧ x i < 2 ^ r) ∧
  (∀ i j : Fin m, i < j → x i < x j)

lemma strictOrdered_injective {m r : ℕ} {x : Fin m → ℕ} (hx : StrictOrdered r x) :
    Function.Injective x := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (ne_of_lt (hx.2 i j hlt))
  · exact heq
  · exact absurd hij.symm (ne_of_lt (hx.2 j i hgt))

section QRRRNSNetwork

/-- Variable vertices: `m` factor-base `x_i`, `m` polynomial `c_i`, `m + 2` shifted quotients `q'_k`. -/
abbrev QRRVar (m : ℕ) := Fin m ⊕ Fin m ⊕ Fin (m + 2)

/-- Constraint vertices: `Unit` (strict ordering) `⊕` `Fin 9` (fused RNS modulus checks). -/
abbrev QRRCon := Unit ⊕ Fin 9

/-- Binary edges for the RNS-fused QRR-RNS BTN:
- `Fin m × Fin r`: binary bits of `x_i` to the strict-ordering node
- `Fin m × Fin 9 × Fin (min r 64)`: 9 RNS residue bundles for `x_i`
- `Fin m × Fin 9 × Fin 64`: 9 RNS residue bundles for `c_i`
- `Fin (m + 2) × Fin 9 × Fin 64`: 9 RNS residue bundles for `q'_k` -/
abbrev QRREdge (m r : ℕ) :=
  (Fin m × Fin r) ⊕
  (Fin m × Fin 9 × Fin (min r 64)) ⊕
  (Fin m × Fin 9 × Fin 64) ⊕
  (Fin (m + 2) × Fin 9 × Fin 64)

def qrrSrc {m r : ℕ} : QRREdge m r → QRRVar m
  | .inl (i, _) => .inl i
  | .inr (.inl (i, _, _)) => .inl i
  | .inr (.inr (.inl (i, _, _))) => .inr (.inl i)
  | .inr (.inr (.inr (k, _, _))) => .inr (.inr k)

def qrrDst {m r : ℕ} : QRREdge m r → QRRCon
  | .inl _ => .inl ()
  | .inr (.inl (_, j, _)) => .inr j
  | .inr (.inr (.inl (_, j, _))) => .inr j
  | .inr (.inr (.inr (_, j, _))) => .inr j

private def readXBits {m r : ℕ} (σ : QRREdge m r → Bool) (i : Fin m) : ℕ :=
  bitVecVal (fun b : Fin r => σ (.inl (i, b)))

private def readXRes {m r : ℕ} (σ : QRREdge m r → Bool) (i : Fin m) (j : Fin 9) : ℕ :=
  bitVecVal (fun b : Fin (min r 64) => σ (.inr (.inl (i, j, b))))

private def readCRes {m r : ℕ} (σ : QRREdge m r → Bool) (i : Fin m) (j : Fin 9) : ℕ :=
  bitVecVal (fun b : Fin 64 => σ (.inr (.inr (.inl (i, j, b)))))

private def readQRes {m r : ℕ} (σ : QRREdge m r → Bool) (k : Fin (m + 2)) (j : Fin 9) : ℕ :=
  bitVecVal (fun b : Fin 64 => σ (.inr (.inr (.inr (k, j, b)))))

/-- Construct the exact RNS-fused QRR-RNS Bipartite BTN for parameters `(m, r, B)` and
equation system `L_eval`. -/
def mkQRRBTN (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) : BipartiteBTN where
  V_var := QRRVar m
  V_con := QRRCon
  E := QRREdge m r
  src := qrrSrc
  dst := qrrDst
  predVar
    | .inl i, val =>
      let xv := bitVecVal (fun b : Fin r => val ⟨.inl (i, b), rfl⟩)
      xv < 2 ^ r ∧ ∀ j : Fin 9,
        bitVecVal (fun b : Fin (min r 64) => val ⟨.inr (.inl (i, j, b)), rfl⟩) =
          xv % secpRnsModuli j
    | .inr (.inl i), val =>
      ∃ c : ℕ, c < p_secp ∧ ∀ j : Fin 9,
        bitVecVal (fun b : Fin 64 => val ⟨.inr (.inr (.inl (i, j, b))), rfl⟩) =
          c % secpRnsModuli j
    | .inr (.inr k), val =>
      ∃ q' : ℕ, q' < 2 * B * p_secp ∧ ∀ j : Fin 9,
        bitVecVal (fun b : Fin 64 => val ⟨.inr (.inr (.inr (k, j, b))), rfl⟩) =
          q' % secpRnsModuli j
  predCon
    | .inl (), val =>
      let xv : Fin m → ℕ := fun i => bitVecVal (fun b : Fin r => val ⟨.inl (i, b), rfl⟩)
      StrictOrdered r xv
    | .inr j, val =>
      let xr : Fin m → ℤ := fun i =>
        (bitVecVal (fun b : Fin (min r 64) => val ⟨.inr (.inl (i, j, b)), rfl⟩) : ℤ)
      let cr : Fin m → ℤ := fun i =>
        (bitVecVal (fun b : Fin 64 => val ⟨.inr (.inr (.inl (i, j, b))), rfl⟩) : ℤ)
      ∀ k : Fin (m + 2),
        let qr : ℤ :=
          (bitVecVal (fun b : Fin 64 => val ⟨.inr (.inr (.inr (k, j, b))), rfl⟩) : ℤ)
        (secpRnsModuli j : ℤ) ∣
          (L_eval xr cr k - (qr - (B : ℤ) * p_secp_int) * p_secp_int)

def qrrBTN_3 (tp : TargetPowers p_secp) : BipartiteBTN :=
  mkQRRBTN 3 86 12 (fun x c => L3 x c tp)

def qrrBTN_5 (tp : TargetPowers p_secp) : BipartiteBTN :=
  mkQRRBTN 5 52 24 (fun x c => L5 x c tp)

def qrrBTN_7 (tp : TargetPowers p_secp) : BipartiteBTN :=
  mkQRRBTN 7 37 23 (fun x c => L7 x c tp)

/-! ## Generic & Concrete Edge / Degree Counts -/

lemma mkQRRBTN_edgeCount (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRBTN m r B L_eval).edgeCount =
      m * r + 9 * (m * min r 64 + m * 64 + (m + 2) * 64) := by
  unfold BipartiteBTN.edgeCount mkQRRBTN
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

lemma mkQRRBTN_degVar_x (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (i : Fin m) :
    (mkQRRBTN m r B L_eval).degVar (.inl i) = r + 9 * min r 64 := by
  unfold BipartiteBTN.degVar mkQRRBTN
  let e : {e : QRREdge m r // qrrSrc e = .inl i} ≃ Fin r ⊕ (Fin 9 × Fin (min r 64)) :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (i', b) => .inl b
        | .inr (.inl (i', j, b)) => .inr (j, b)
        | .inr (.inr (.inl _)) => by simp [qrrSrc] at hx
        | .inr (.inr (.inr _)) => by simp [qrrSrc] at hx
      invFun := fun
        | .inl b => ⟨.inl (i, b), rfl⟩
        | .inr (j, b) => ⟨.inr (.inl (i, j, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with ⟨i', b⟩ | ⟨⟨i', j, b⟩ | ⟨i', j, b⟩ | ⟨k, j, b⟩⟩
        · simp [qrrSrc] at hx; subst hx; rfl
        · simp [qrrSrc] at hx; subst hx; rfl
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx
      right_inv := fun
        | .inl _ => rfl
        | .inr (_, _) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

lemma mkQRRBTN_degVar_c (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (i : Fin m) :
    (mkQRRBTN m r B L_eval).degVar (.inr (.inl i)) = 576 := by
  unfold BipartiteBTN.degVar mkQRRBTN
  let e : {e : QRREdge m r // qrrSrc e = .inr (.inl i)} ≃ Fin 9 × Fin 64 :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl _ => by simp [qrrSrc] at hx
        | .inr (.inl _) => by simp [qrrSrc] at hx
        | .inr (.inr (.inl (_, j, b))) => (j, b)
        | .inr (.inr (.inr _)) => by simp [qrrSrc] at hx
      invFun := fun (j, b) => ⟨.inr (.inr (.inl (i, j, b))), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with ⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨i', j, b⟩ | ⟨_, _, _⟩⟩
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx; subst hx; rfl
        · simp [qrrSrc] at hx
      right_inv := fun (_, _) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_prod, Fintype.card_fin]

lemma mkQRRBTN_degVar_q (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (k : Fin (m + 2)) :
    (mkQRRBTN m r B L_eval).degVar (.inr (.inr k)) = 576 := by
  unfold BipartiteBTN.degVar mkQRRBTN
  let e : {e : QRREdge m r // qrrSrc e = .inr (.inr k)} ≃ Fin 9 × Fin 64 :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl _ => by simp [qrrSrc] at hx
        | .inr (.inl _) => by simp [qrrSrc] at hx
        | .inr (.inr (.inl _)) => by simp [qrrSrc] at hx
        | .inr (.inr (.inr (_, j, b))) => (j, b)
      invFun := fun (j, b) => ⟨.inr (.inr (.inr (k, j, b))), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with ⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨k', j, b⟩⟩
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx; subst hx; rfl
      right_inv := fun (_, _) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_prod, Fintype.card_fin]

lemma mkQRRBTN_degCon_ord (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRBTN m r B L_eval).degCon (.inl ()) = m * r := by
  unfold BipartiteBTN.degCon mkQRRBTN
  let e : {e : QRREdge m r // qrrDst e = .inl ()} ≃ Fin m × Fin r :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (i, b) => (i, b)
        | .inr (.inl _) => by simp [qrrDst] at hx
        | .inr (.inr (.inl _)) => by simp [qrrDst] at hx
        | .inr (.inr (.inr _)) => by simp [qrrDst] at hx
      invFun := fun (i, b) => ⟨.inl (i, b), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with ⟨i, b⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩
        · rfl
        · simp [qrrDst] at hx
        · simp [qrrDst] at hx
        · simp [qrrDst] at hx
      right_inv := fun (_, _) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_prod, Fintype.card_fin]

lemma mkQRRBTN_degCon_rns (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (j : Fin 9) :
    (mkQRRBTN m r B L_eval).degCon (.inr j) = m * min r 64 + m * 64 + (m + 2) * 64 := by
  unfold BipartiteBTN.degCon mkQRRBTN
  let e : {e : QRREdge m r // qrrDst e = .inr j} ≃
      (Fin m × Fin (min r 64)) ⊕ (Fin m × Fin 64) ⊕ (Fin (m + 2) × Fin 64) :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl _ => by simp [qrrDst] at hx
        | .inr (.inl (i, _, b)) => .inl (i, b)
        | .inr (.inr (.inl (i, _, b))) => .inr (.inl (i, b))
        | .inr (.inr (.inr (k, _, b))) => .inr (.inr (k, b))
      invFun := fun
        | .inl (i, b) => ⟨.inr (.inl (i, j, b)), rfl⟩
        | .inr (.inl (i, b)) => ⟨.inr (.inr (.inl (i, j, b))), rfl⟩
        | .inr (.inr (k, b)) => ⟨.inr (.inr (.inr (k, j, b))), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with ⟨_, _⟩ | ⟨⟨i, j', b⟩ | ⟨i, j', b⟩ | ⟨k, j', b⟩⟩
        · simp [qrrDst] at hx
        · simp [qrrDst] at hx; subst hx; rfl
        · simp [qrrDst] at hx; subst hx; rfl
        · simp [qrrDst] at hx; subst hx; rfl
      right_inv := fun
        | .inl (_, _) => rfl
        | .inr (.inl (_, _)) => rfl
        | .inr (.inr (_, _)) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma mkQRRBTN_maxDegree_eq {m r B : ℕ} (hm : 1 ≤ m)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRBTN m r B L_eval).maxDegree =
      max (max (r + 9 * min r 64) 576)
        (max (m * r) (m * min r 64 + m * 64 + (m + 2) * 64)) := by
  unfold BipartiteBTN.maxDegree
  have hvar : (Finset.univ : Finset (QRRVar m)).sup (mkQRRBTN m r B L_eval).degVar =
      max (r + 9 * min r 64) 576 := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro (i | (i | k)) _
      · rw [mkQRRBTN_degVar_x]; exact le_max_left _ _
      · rw [mkQRRBTN_degVar_c]; exact le_max_right _ _
      · rw [mkQRRBTN_degVar_q]; exact le_max_right _ _
    · have i0 : Fin m := ⟨0, hm⟩
      have k0 : Fin (m + 2) := ⟨0, by omega⟩
      exact max_le
        (le_trans (le_of_eq (mkQRRBTN_degVar_x m r B L_eval i0).symm)
          (Finset.le_sup (f := (mkQRRBTN m r B L_eval).degVar) (Finset.mem_univ (Sum.inl i0))))
        (le_trans (le_of_eq (mkQRRBTN_degVar_q m r B L_eval k0).symm)
          (Finset.le_sup (f := (mkQRRBTN m r B L_eval).degVar) (Finset.mem_univ (Sum.inr (Sum.inr k0)))))
  have hcon : (Finset.univ : Finset QRRCon).sup (mkQRRBTN m r B L_eval).degCon =
      max (m * r) (m * min r 64 + m * 64 + (m + 2) * 64) := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro (⟨⟩ | j) _
      · rw [mkQRRBTN_degCon_ord]; exact le_max_left _ _
      · rw [mkQRRBTN_degCon_rns]; exact le_max_right _ _
    · exact max_le
        (le_trans (le_of_eq (mkQRRBTN_degCon_ord m r B L_eval).symm)
          (Finset.le_sup (f := (mkQRRBTN m r B L_eval).degCon) (Finset.mem_univ (Sum.inl ()))))
        (le_trans (le_of_eq (mkQRRBTN_degCon_rns m r B L_eval 0).symm)
          (Finset.le_sup (f := (mkQRRBTN m r B L_eval).degCon) (Finset.mem_univ (Sum.inr (0 : Fin 9)))))
  exact congrArg₂ max hvar hcon

theorem qrrBTN_3_edgeCount (tp : TargetPowers p_secp) : (qrrBTN_3 tp).edgeCount = 6594 := by
  unfold qrrBTN_3; rw [mkQRRBTN_edgeCount]; norm_num

theorem qrrBTN_3_maxDegree (tp : TargetPowers p_secp) : (qrrBTN_3 tp).maxDegree = 704 := by
  unfold qrrBTN_3; rw [mkQRRBTN_maxDegree_eq (by omega)]; norm_num

theorem qrrBTN_3_degree_interface (tp : TargetPowers p_secp) :
    (qrrBTN_3 tp).maxDegree ^ 10 ≤ (qrrBTN_3 tp).edgeCount ^ 9 := by
  rw [qrrBTN_3_maxDegree, qrrBTN_3_edgeCount]; norm_num

theorem qrrBTN_5_edgeCount (tp : TargetPowers p_secp) : (qrrBTN_5 tp).edgeCount = 9512 := by
  unfold qrrBTN_5; rw [mkQRRBTN_edgeCount]; norm_num

theorem qrrBTN_5_maxDegree (tp : TargetPowers p_secp) : (qrrBTN_5 tp).maxDegree = 1028 := by
  unfold qrrBTN_5; rw [mkQRRBTN_maxDegree_eq (by omega)]; norm_num

theorem qrrBTN_5_degree_interface (tp : TargetPowers p_secp) :
    (qrrBTN_5 tp).maxDegree ^ 10 ≤ (qrrBTN_5 tp).edgeCount ^ 9 := by
  rw [qrrBTN_5_maxDegree, qrrBTN_5_edgeCount]; norm_num

theorem qrrBTN_7_edgeCount (tp : TargetPowers p_secp) : (qrrBTN_7 tp).edgeCount = 11806 := by
  unfold qrrBTN_7; rw [mkQRRBTN_edgeCount]; norm_num

theorem qrrBTN_7_maxDegree (tp : TargetPowers p_secp) : (qrrBTN_7 tp).maxDegree = 1283 := by
  unfold qrrBTN_7; rw [mkQRRBTN_maxDegree_eq (by omega)]; norm_num

theorem qrrBTN_7_degree_interface (tp : TargetPowers p_secp) :
    (qrrBTN_7 tp).maxDegree ^ 10 ≤ (qrrBTN_7 tp).edgeCount ^ 9 := by
  rw [qrrBTN_7_maxDegree, qrrBTN_7_edgeCount]; norm_num

/-! ## Bit-Exposed Range-Check Variant (`qrrBitExposedBTN`) -/

/-- Secondary bit-exposed variant with explicit bit-wires to `1[c_i < p]` (256 bits) and
`1[q'_k < 2 B p]` (`w_q = 262` bits), yielding edges `{8672, 12626, 15956}` and max degrees
`{838, 1028, 1283}`, all satisfying `Δ^10 ≤ E^9`. -/
def mkQRRBitExposedBTN (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) : BipartiteBTN where
  V_var := QRRVar m
  V_con := Unit ⊕ Fin m ⊕ Fin (m + 2) ⊕ Fin 9
  E := QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262)
  src
    | .inl e => qrrSrc e
    | .inr (.inl (i, _)) => .inr (.inl i)
    | .inr (.inr (k, _)) => .inr (.inr k)
  dst
    | .inl (.inl _) => .inl ()
    | .inl (.inr (.inl (_, j, _))) => .inr (.inr (.inr j))
    | .inl (.inr (.inr (.inl (_, j, _)))) => .inr (.inr (.inr j))
    | .inl (.inr (.inr (.inr (_, j, _)))) => .inr (.inr (.inr j))
    | .inr (.inl (i, _)) => .inr (.inl i)
    | .inr (.inr (k, _)) => .inr (.inr (.inl k))
  predVar
    | .inl i, val =>
      let xv := bitVecVal (fun b : Fin r => val ⟨.inl (.inl (i, b)), rfl⟩)
      xv < 2 ^ r ∧ ∀ j : Fin 9,
        bitVecVal (fun b : Fin (min r 64) => val ⟨.inl (.inr (.inl (i, j, b))), rfl⟩) =
          xv % secpRnsModuli j
    | .inr (.inl i), val =>
      let cv := bitVecVal (fun b : Fin 256 => val ⟨.inr (.inl (i, b)), rfl⟩)
      cv < p_secp ∧ ∀ j : Fin 9,
        bitVecVal (fun b : Fin 64 => val ⟨.inl (.inr (.inr (.inl (i, j, b)))), rfl⟩) =
          cv % secpRnsModuli j
    | .inr (.inr k), val =>
      let qv := bitVecVal (fun b : Fin 262 => val ⟨.inr (.inr (k, b)), rfl⟩)
      qv < 2 * B * p_secp ∧ ∀ j : Fin 9,
        bitVecVal (fun b : Fin 64 => val ⟨.inl (.inr (.inr (.inr (k, j, b)))), rfl⟩) =
          qv % secpRnsModuli j
  predCon
    | .inl (), val =>
      StrictOrdered r (fun i => bitVecVal (fun b : Fin r => val ⟨.inl (.inl (i, b)), rfl⟩))
    | .inr (.inl i), val =>
      bitVecVal (fun b : Fin 256 => val ⟨.inr (.inl (i, b)), rfl⟩) < p_secp
    | .inr (.inr (.inl k)), val =>
      bitVecVal (fun b : Fin 262 => val ⟨.inr (.inr (k, b)), rfl⟩) < 2 * B * p_secp
    | .inr (.inr (.inr j)), val =>
      let xr : Fin m → ℤ := fun i =>
        (bitVecVal (fun b : Fin (min r 64) => val ⟨.inl (.inr (.inl (i, j, b))), rfl⟩) : ℤ)
      let cr : Fin m → ℤ := fun i =>
        (bitVecVal (fun b : Fin 64 => val ⟨.inl (.inr (.inr (.inl (i, j, b)))), rfl⟩) : ℤ)
      ∀ k : Fin (m + 2),
        let qr : ℤ :=
          (bitVecVal (fun b : Fin 64 => val ⟨.inl (.inr (.inr (.inr (k, j, b)))), rfl⟩) : ℤ)
        (secpRnsModuli j : ℤ) ∣
          (L_eval xr cr k - (qr - (B : ℤ) * p_secp_int) * p_secp_int)

lemma mkQRRBitExposedBTN_edgeCount (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRBitExposedBTN m r B L_eval).edgeCount =
      m * r + 9 * (m * min r 64 + m * 64 + (m + 2) * 64) + m * 256 + (m + 2) * 262 := by
  unfold BipartiteBTN.edgeCount mkQRRBitExposedBTN
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem qrrBitExposed_3_metrics (tp : TargetPowers p_secp) :
    let N := mkQRRBitExposedBTN 3 86 12 (fun x c => L3 x c tp)
    N.edgeCount = 8672 ∧ 838 ^ 10 ≤ N.edgeCount ^ 9 := by
  dsimp only
  rw [mkQRRBitExposedBTN_edgeCount]
  norm_num

theorem qrrBitExposed_5_metrics (tp : TargetPowers p_secp) :
    let N := mkQRRBitExposedBTN 5 52 24 (fun x c => L5 x c tp)
    N.edgeCount = 12626 ∧ 1028 ^ 10 ≤ N.edgeCount ^ 9 := by
  dsimp only
  rw [mkQRRBitExposedBTN_edgeCount]
  norm_num

theorem qrrBitExposed_7_metrics (tp : TargetPowers p_secp) :
    let N := mkQRRBitExposedBTN 7 37 23 (fun x c => L7 x c tp)
    N.edgeCount = 15956 ∧ 1283 ^ 10 ≤ N.edgeCount ^ 9 := by
  dsimp only
  rw [mkQRRBitExposedBTN_edgeCount]
  norm_num

lemma mkQRRBitExposedBTN_degVar_x (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (i : Fin m) :
    (mkQRRBitExposedBTN m r B L_eval).degVar (.inl i) = r + 9 * min r 64 := by
  unfold BipartiteBTN.degVar mkQRRBitExposedBTN
  let e : {e : QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262) //
      (match e with
        | .inl e => qrrSrc e
        | .inr (.inl (i', _)) => .inr (.inl i')
        | .inr (.inr (k, _)) => .inr (.inr k)) = .inl i} ≃ Fin r ⊕ (Fin 9 × Fin (min r 64)) :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl (_, b)) => .inl b
        | .inl (.inr (.inl (_, j, b))) => .inr (j, b)
        | .inl (.inr (.inr (.inl _))) => by simp [qrrSrc] at hx
        | .inl (.inr (.inr (.inr _))) => by simp [qrrSrc] at hx
        | .inr (.inl (_, _)) => by simp at hx
        | .inr (.inr (_, _)) => by simp at hx
      invFun := fun
        | .inl b => ⟨.inl (.inl (i, b)), rfl⟩
        | .inr (j, b) => ⟨.inl (.inr (.inl (i, j, b))), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨i', b⟩ | ⟨⟨i', j, b⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | ⟨_, _⟩ | ⟨_, _⟩
        · simp [qrrSrc] at hx; subst hx; rfl
        · simp [qrrSrc] at hx; subst hx; rfl
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx
        · simp at hx
        · simp at hx
      right_inv := fun
        | .inl _ => rfl
        | .inr (_, _) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

lemma mkQRRBitExposedBTN_degVar_c (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (i : Fin m) :
    (mkQRRBitExposedBTN m r B L_eval).degVar (.inr (.inl i)) = 832 := by
  unfold BipartiteBTN.degVar mkQRRBitExposedBTN
  let e : {e : QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262) //
      (match e with
        | .inl e => qrrSrc e
        | .inr (.inl (i', _)) => .inr (.inl i')
        | .inr (.inr (k, _)) => .inr (.inr k)) = .inr (.inl i)} ≃
      (Fin 9 × Fin 64) ⊕ Fin 256 :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl _) => by simp [qrrSrc] at hx
        | .inl (.inr (.inl _)) => by simp [qrrSrc] at hx
        | .inl (.inr (.inr (.inl (_, j, b)))) => .inl (j, b)
        | .inl (.inr (.inr (.inr _))) => by simp [qrrSrc] at hx
        | .inr (.inl (_, b)) => .inr b
        | .inr (.inr (_, _)) => by simp at hx
      invFun := fun
        | .inl (j, b) => ⟨.inl (.inr (.inr (.inl (i, j, b)))), rfl⟩
        | .inr b => ⟨.inr (.inl (i, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨i', j, b⟩ | ⟨_, _, _⟩⟩) | ⟨i', b⟩ | ⟨_, _⟩
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx; subst hx; rfl
        · simp [qrrSrc] at hx
        · simp at hx; subst hx; rfl
        · simp at hx
      right_inv := fun
        | .inl (_, _) => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

lemma mkQRRBitExposedBTN_degVar_q (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (k : Fin (m + 2)) :
    (mkQRRBitExposedBTN m r B L_eval).degVar (.inr (.inr k)) = 838 := by
  unfold BipartiteBTN.degVar mkQRRBitExposedBTN
  let e : {e : QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262) //
      (match e with
        | .inl e => qrrSrc e
        | .inr (.inl (i', _)) => .inr (.inl i')
        | .inr (.inr (k', _)) => .inr (.inr k')) = .inr (.inr k)} ≃
      (Fin 9 × Fin 64) ⊕ Fin 262 :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl _) => by simp [qrrSrc] at hx
        | .inl (.inr (.inl _)) => by simp [qrrSrc] at hx
        | .inl (.inr (.inr (.inl _))) => by simp [qrrSrc] at hx
        | .inl (.inr (.inr (.inr (_, j, b)))) => .inl (j, b)
        | .inr (.inl (_, _)) => by simp at hx
        | .inr (.inr (_, b)) => .inr b
      invFun := fun
        | .inl (j, b) => ⟨.inl (.inr (.inr (.inr (k, j, b)))), rfl⟩
        | .inr b => ⟨.inr (.inr (k, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨k', j, b⟩⟩) | ⟨_, _⟩ | ⟨k', b⟩
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx
        · simp [qrrSrc] at hx; subst hx; rfl
        · simp at hx
        · simp at hx; subst hx; rfl
      right_inv := fun
        | .inl (_, _) => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

lemma mkQRRBitExposedBTN_degCon_ord (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRBitExposedBTN m r B L_eval).degCon (.inl ()) = m * r := by
  unfold BipartiteBTN.degCon mkQRRBitExposedBTN
  let e : {e : QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262) //
      (match e with
        | .inl (.inl _) => .inl ()
        | .inl (.inr (.inl (_, j, _))) => .inr (.inr (.inr j))
        | .inl (.inr (.inr (.inl (_, j, _)))) => .inr (.inr (.inr j))
        | .inl (.inr (.inr (.inr (_, j, _)))) => .inr (.inr (.inr j))
        | .inr (.inl (i, _)) => .inr (.inl i)
        | .inr (.inr (k, _)) => .inr (.inr (.inl k)) :
          Unit ⊕ Fin m ⊕ Fin (m + 2) ⊕ Fin 9) = .inl ()} ≃ Fin m × Fin r :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl (i, b)) => (i, b)
        | .inl (.inr (.inl _)) => by simp at hx
        | .inl (.inr (.inr (.inl _))) => by simp at hx
        | .inl (.inr (.inr (.inr _))) => by simp at hx
        | .inr (.inl _) => by simp at hx
        | .inr (.inr _) => by simp at hx
      invFun := fun (i, b) => ⟨.inl (.inl (i, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | ⟨_, _⟩ | ⟨_, _⟩
        · rfl
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
      right_inv := fun (_, _) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_prod, Fintype.card_fin]

lemma mkQRRBitExposedBTN_degCon_c (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (i : Fin m) :
    (mkQRRBitExposedBTN m r B L_eval).degCon (.inr (.inl i)) = 256 := by
  unfold BipartiteBTN.degCon mkQRRBitExposedBTN
  let e : {e : QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262) //
      (match e with
        | .inl (.inl _) => .inl ()
        | .inl (.inr (.inl (_, j, _))) => .inr (.inr (.inr j))
        | .inl (.inr (.inr (.inl (_, j, _)))) => .inr (.inr (.inr j))
        | .inl (.inr (.inr (.inr (_, j, _)))) => .inr (.inr (.inr j))
        | .inr (.inl (i', _)) => .inr (.inl i')
        | .inr (.inr (k, _)) => .inr (.inr (.inl k)) :
          Unit ⊕ Fin m ⊕ Fin (m + 2) ⊕ Fin 9) = .inr (.inl i)} ≃ Fin 256 :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl _) => by simp at hx
        | .inl (.inr (.inl _)) => by simp at hx
        | .inl (.inr (.inr (.inl _))) => by simp at hx
        | .inl (.inr (.inr (.inr _))) => by simp at hx
        | .inr (.inl (_, b)) => b
        | .inr (.inr _) => by simp at hx
      invFun := fun b => ⟨.inr (.inl (i, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | ⟨i', b⟩ | ⟨_, _⟩
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx; subst i'; rfl
        · simp at hx
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_fin]

lemma mkQRRBitExposedBTN_degCon_q (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (k : Fin (m + 2)) :
    (mkQRRBitExposedBTN m r B L_eval).degCon (.inr (.inr (.inl k))) = 262 := by
  unfold BipartiteBTN.degCon mkQRRBitExposedBTN
  let e : {e : QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262) //
      (match e with
        | .inl (.inl _) => .inl ()
        | .inl (.inr (.inl (_, j, _))) => .inr (.inr (.inr j))
        | .inl (.inr (.inr (.inl (_, j, _)))) => .inr (.inr (.inr j))
        | .inl (.inr (.inr (.inr (_, j, _)))) => .inr (.inr (.inr j))
        | .inr (.inl (i', _)) => .inr (.inl i')
        | .inr (.inr (k', _)) => .inr (.inr (.inl k')) :
          Unit ⊕ Fin m ⊕ Fin (m + 2) ⊕ Fin 9) = .inr (.inr (.inl k))} ≃ Fin 262 :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl _) => by simp at hx
        | .inl (.inr (.inl _)) => by simp at hx
        | .inl (.inr (.inr (.inl _))) => by simp at hx
        | .inl (.inr (.inr (.inr _))) => by simp at hx
        | .inr (.inl _) => by simp at hx
        | .inr (.inr (_, b)) => b
      invFun := fun b => ⟨.inr (.inr (k, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | ⟨_, _⟩ | ⟨k', b⟩
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx; subst k'; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_fin]

lemma mkQRRBitExposedBTN_degCon_rns (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (j : Fin 9) :
    (mkQRRBitExposedBTN m r B L_eval).degCon (.inr (.inr (.inr j))) =
      m * min r 64 + m * 64 + (m + 2) * 64 := by
  unfold BipartiteBTN.degCon mkQRRBitExposedBTN
  let e : {e : QRREdge m r ⊕ (Fin m × Fin 256) ⊕ (Fin (m + 2) × Fin 262) //
      (match e with
        | .inl (.inl _) => .inl ()
        | .inl (.inr (.inl (_, j', _))) => .inr (.inr (.inr j'))
        | .inl (.inr (.inr (.inl (_, j', _)))) => .inr (.inr (.inr j'))
        | .inl (.inr (.inr (.inr (_, j', _)))) => .inr (.inr (.inr j'))
        | .inr (.inl (i', _)) => .inr (.inl i')
        | .inr (.inr (k', _)) => .inr (.inr (.inl k')) :
          Unit ⊕ Fin m ⊕ Fin (m + 2) ⊕ Fin 9) = .inr (.inr (.inr j))} ≃
      (Fin m × Fin (min r 64)) ⊕ (Fin m × Fin 64) ⊕ (Fin (m + 2) × Fin 64) :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl _) => by simp at hx
        | .inl (.inr (.inl (i, _, b))) => .inl (i, b)
        | .inl (.inr (.inr (.inl (i, _, b)))) => .inr (.inl (i, b))
        | .inl (.inr (.inr (.inr (k, _, b)))) => .inr (.inr (k, b))
        | .inr (.inl _) => by simp at hx
        | .inr (.inr _) => by simp at hx
      invFun := fun
        | .inl (i, b) => ⟨.inl (.inr (.inl (i, j, b))), rfl⟩
        | .inr (.inl (i, b)) => ⟨.inl (.inr (.inr (.inl (i, j, b)))), rfl⟩
        | .inr (.inr (k, b)) => ⟨.inl (.inr (.inr (.inr (k, j, b)))), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨i, j', b⟩ | ⟨i, j', b⟩ | ⟨k, j', b⟩⟩) | ⟨_, _⟩ | ⟨_, _⟩
        · simp at hx
        · simp at hx; subst j'; rfl
        · simp at hx; subst j'; rfl
        · simp at hx; subst j'; rfl
        · simp at hx
        · simp at hx
      right_inv := fun
        | .inl (_, _) => rfl
        | .inr (.inl (_, _)) => rfl
        | .inr (.inr (_, _)) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma mkQRRBitExposedBTN_maxDegree_eq {m r B : ℕ} (hm : 1 ≤ m)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRBitExposedBTN m r B L_eval).maxDegree =
      max (max (max (r + 9 * min r 64) 832) 838)
        (max (max (m * r) 256) (max 262 (m * min r 64 + m * 64 + (m + 2) * 64))) := by
  unfold BipartiteBTN.maxDegree
  have i0 : Fin m := ⟨0, hm⟩
  have k0 : Fin (m + 2) := ⟨0, by omega⟩
  have hvar : (Finset.univ : Finset (QRRVar m)).sup (mkQRRBitExposedBTN m r B L_eval).degVar =
      max (max (r + 9 * min r 64) 832) 838 := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro (i | (i | k)) _
      · rw [mkQRRBitExposedBTN_degVar_x]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [mkQRRBitExposedBTN_degVar_c]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · rw [mkQRRBitExposedBTN_degVar_q]; exact le_max_right _ _
    · exact max_le
        (max_le
          (le_trans (le_of_eq (mkQRRBitExposedBTN_degVar_x m r B L_eval i0).symm)
            (Finset.le_sup (f := (mkQRRBitExposedBTN m r B L_eval).degVar) (Finset.mem_univ (Sum.inl i0))))
          (le_trans (le_of_eq (mkQRRBitExposedBTN_degVar_c m r B L_eval i0).symm)
            (Finset.le_sup (f := (mkQRRBitExposedBTN m r B L_eval).degVar) (Finset.mem_univ (Sum.inr (Sum.inl i0))))))
        (le_trans (le_of_eq (mkQRRBitExposedBTN_degVar_q m r B L_eval k0).symm)
          (Finset.le_sup (f := (mkQRRBitExposedBTN m r B L_eval).degVar) (Finset.mem_univ (Sum.inr (Sum.inr k0)))))
  have hcon : (Finset.univ : Finset (Unit ⊕ Fin m ⊕ Fin (m + 2) ⊕ Fin 9)).sup
      (mkQRRBitExposedBTN m r B L_eval).degCon =
      max (max (m * r) 256) (max 262 (m * min r 64 + m * 64 + (m + 2) * 64)) := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro (⟨⟩ | (i | (k | j))) _
      · rw [mkQRRBitExposedBTN_degCon_ord]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [mkQRRBitExposedBTN_degCon_c]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · rw [mkQRRBitExposedBTN_degCon_q]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [mkQRRBitExposedBTN_degCon_rns]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact max_le
        (max_le
          (le_trans (le_of_eq (mkQRRBitExposedBTN_degCon_ord m r B L_eval).symm)
            (Finset.le_sup (f := (mkQRRBitExposedBTN m r B L_eval).degCon) (Finset.mem_univ (Sum.inl ()))))
          (le_trans (le_of_eq (mkQRRBitExposedBTN_degCon_c m r B L_eval i0).symm)
            (Finset.le_sup (f := (mkQRRBitExposedBTN m r B L_eval).degCon) (Finset.mem_univ (Sum.inr (Sum.inl i0))))))
        (max_le
          (le_trans (le_of_eq (mkQRRBitExposedBTN_degCon_q m r B L_eval k0).symm)
            (Finset.le_sup (f := (mkQRRBitExposedBTN m r B L_eval).degCon)
              (Finset.mem_univ (Sum.inr (Sum.inr (Sum.inl k0))))))
          (le_trans (le_of_eq (mkQRRBitExposedBTN_degCon_rns m r B L_eval 0).symm)
            (Finset.le_sup (f := (mkQRRBitExposedBTN m r B L_eval).degCon)
              (Finset.mem_univ (Sum.inr (Sum.inr (Sum.inr (0 : Fin 9))))))))
  exact congrArg₂ max hvar hcon

theorem qrrBitExposed_3_maxDegree (tp : TargetPowers p_secp) :
    (mkQRRBitExposedBTN 3 86 12 (fun x c => L3 x c tp)).maxDegree = 838 := by
  rw [mkQRRBitExposedBTN_maxDegree_eq (by omega)]; norm_num

theorem qrrBitExposed_5_maxDegree (tp : TargetPowers p_secp) :
    (mkQRRBitExposedBTN 5 52 24 (fun x c => L5 x c tp)).maxDegree = 1028 := by
  rw [mkQRRBitExposedBTN_maxDegree_eq (by omega)]; norm_num

theorem qrrBitExposed_7_maxDegree (tp : TargetPowers p_secp) :
    (mkQRRBitExposedBTN 7 37 23 (fun x c => L7 x c tp)).maxDegree = 1283 := by
  rw [mkQRRBitExposedBTN_maxDegree_eq (by omega)]; norm_num

theorem qrrBitExposed_3_degree_interface (tp : TargetPowers p_secp) :
    let N := mkQRRBitExposedBTN 3 86 12 (fun x c => L3 x c tp)
    N.maxDegree ^ 10 ≤ N.edgeCount ^ 9 := by
  dsimp only
  rw [qrrBitExposed_3_maxDegree, (qrrBitExposed_3_metrics tp).1]
  norm_num

theorem qrrBitExposed_5_degree_interface (tp : TargetPowers p_secp) :
    let N := mkQRRBitExposedBTN 5 52 24 (fun x c => L5 x c tp)
    N.maxDegree ^ 10 ≤ N.edgeCount ^ 9 := by
  dsimp only
  rw [qrrBitExposed_5_maxDegree, (qrrBitExposed_5_metrics tp).1]
  norm_num

theorem qrrBitExposed_7_degree_interface (tp : TargetPowers p_secp) :
    let N := mkQRRBitExposedBTN 7 37 23 (fun x c => L7 x c tp)
    N.maxDegree ^ 10 ≤ N.edgeCount ^ 9 := by
  dsimp only
  rw [qrrBitExposed_7_maxDegree, (qrrBitExposed_7_metrics tp).1]
  norm_num

end QRRRNSNetwork

/-! ## Corollary 4.1: Exact Partition-Function Bijection `Z = |Relations|` -/

section Corollary41

private lemma crt_mod_injective {a b : ℕ} (ha : a < ∏ j : Fin 9, secpRnsModuli j)
    (hb : b < ∏ j : Fin 9, secpRnsModuli j)
    (hmod : ∀ j : Fin 9, a % secpRnsModuli j = b % secpRnsModuli j) : a = b := by
  have hdvd : ∀ j : Fin 9, (secpRnsModuli j : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
    intro j
    have hm : ((a : ℤ) - (b : ℤ)) % (secpRnsModuli j : ℤ) = 0 := by
      have ha' : (a : ℤ) % (secpRnsModuli j : ℤ) = ((a % secpRnsModuli j : ℕ) : ℤ) := by
        exact_mod_cast rfl
      have hb' : (b : ℤ) % (secpRnsModuli j : ℤ) = ((b % secpRnsModuli j : ℕ) : ℤ) := by
        exact_mod_cast rfl
      rw [Int.sub_emod, ha', hb', hmod j, sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hm
  let M : ℤ := ((∏ j : Fin 9, secpRnsModuli j : ℕ) : ℤ)
  have hMdvd : M ∣ ((a : ℤ) - (b : ℤ)) := by
    dsimp [M]
    push_cast
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact Nat.isCoprime_iff_coprime.mpr (secpRnsModuli_coprime hij)
    · exact hdvd
  have hlt : |(a : ℤ) - (b : ℤ)| < M := by
    rw [abs_lt]
    have haM : (a : ℤ) < M := by dsimp [M]; exact_mod_cast ha
    have hbM : (b : ℤ) < M := by dsimp [M]; exact_mod_cast hb
    constructor <;> omega
  have hz : (a : ℤ) - (b : ℤ) = 0 := int_eq_zero_of_dvd_of_abs_lt hMdvd hlt
  omega

/-! ## Structural Graph & Local Support Properties (`K_{3m+2, 9}` Biclique & Sparsity) -/

theorem mkQRRBTN_card_var (m : ℕ) : Fintype.card (QRRVar m) = 3 * m + 2 := by
  unfold QRRVar
  simp [Fintype.card_sum, Fintype.card_fin]
  ring

theorem mkQRRBTN_complete_rns_biclique (m r _B : ℕ)
    (_L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (u : QRRVar m) (j : Fin 9) :
    min r 64 ≤ Fintype.card {e : QRREdge m r // qrrSrc e = u ∧ qrrDst e = .inr j} := by
  rcases u with i | (i | k)
  · let eEquiv : {e : QRREdge m r // qrrSrc e = .inl i ∧ qrrDst e = .inr j} ≃ Fin (min r 64) :=
      { toFun := fun ⟨x, hx⟩ => match x with
          | .inl _ => by simp [qrrDst] at hx
          | .inr (.inl (_, _, b)) => b
          | .inr (.inr (.inl _)) => by simp [qrrSrc] at hx
          | .inr (.inr (.inr _)) => by simp [qrrSrc] at hx
        invFun := fun b => ⟨.inr (.inl (i, j, b)), rfl, rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases hx with ⟨hsrc, hdst⟩
          rcases x with ⟨_, _⟩ | ⟨⟨i', j', b⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩
          · simp [qrrDst] at hdst
          · simp [qrrSrc] at hsrc; simp [qrrDst] at hdst; subst hsrc hdst; rfl
          · simp [qrrSrc] at hsrc
          · simp [qrrSrc] at hsrc
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eEquiv, Fintype.card_fin]
  · let eEquiv : {e : QRREdge m r // qrrSrc e = .inr (.inl i) ∧ qrrDst e = .inr j} ≃ Fin 64 :=
      { toFun := fun ⟨x, hx⟩ => match x with
          | .inl _ => by simp [qrrSrc] at hx
          | .inr (.inl _) => by simp [qrrSrc] at hx
          | .inr (.inr (.inl (_, _, b))) => b
          | .inr (.inr (.inr _)) => by simp [qrrSrc] at hx
        invFun := fun b => ⟨.inr (.inr (.inl (i, j, b))), rfl, rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases hx with ⟨hsrc, hdst⟩
          rcases x with ⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨i', j', b⟩ | ⟨_, _, _⟩⟩
          · simp [qrrSrc] at hsrc
          · simp [qrrSrc] at hsrc
          · simp [qrrSrc] at hsrc; simp [qrrDst] at hdst; subst hsrc hdst; rfl
          · simp [qrrSrc] at hsrc
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eEquiv, Fintype.card_fin]
    exact min_le_right r 64
  · let eEquiv : {e : QRREdge m r // qrrSrc e = .inr (.inr k) ∧ qrrDst e = .inr j} ≃ Fin 64 :=
      { toFun := fun ⟨x, hx⟩ => match x with
          | .inl _ => by simp [qrrSrc] at hx
          | .inr (.inl _) => by simp [qrrSrc] at hx
          | .inr (.inr (.inl _)) => by simp [qrrSrc] at hx
          | .inr (.inr (.inr (_, _, b))) => b
        invFun := fun b => ⟨.inr (.inr (.inr (k, j, b))), rfl, rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases hx with ⟨hsrc, hdst⟩
          rcases x with ⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨k', j', b⟩⟩
          · simp [qrrSrc] at hsrc
          · simp [qrrSrc] at hsrc
          · simp [qrrSrc] at hsrc
          · simp [qrrSrc] at hsrc; simp [qrrDst] at hdst; subst hsrc hdst; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eEquiv, Fintype.card_fin]
    exact min_le_right r 64

theorem mkQRRBTN_var_support_x (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (i : Fin m) :
    Nat.card {val : {e : (mkQRRBTN m r B L_eval).E //
        (mkQRRBTN m r B L_eval).src e = .inl i} → Bool //
      (mkQRRBTN m r B L_eval).predVar (.inl i) val} = 2 ^ r := by
  let mkVal (xv : Fin (2 ^ r)) :
      {e : (mkQRRBTN m r B L_eval).E // (mkQRRBTN m r B L_eval).src e = .inl i} → Bool
    | ⟨.inl (_, b), _⟩ => ofNatBits r xv.1 b
    | ⟨.inr (.inl (_, j, b)), _⟩ => ofNatBits (min r 64) (xv.1 % secpRnsModuli j) b
    | ⟨.inr (.inr (.inl _)), he⟩ => False.elim (by simp [mkQRRBTN, qrrSrc] at he)
    | ⟨.inr (.inr (.inr _)), he⟩ => False.elim (by simp [mkQRRBTN, qrrSrc] at he)
  have hx_res_lt : ∀ (xv : Fin (2 ^ r)) (j : Fin 9), xv.1 % secpRnsModuli j < 2 ^ min r 64 := by
    intro xv j
    by_cases h64 : r ≤ 64
    · rw [min_eq_left h64]
      exact lt_of_le_of_lt (Nat.mod_le _ _) xv.2
    · rw [min_eq_right (le_of_not_ge h64)]
      exact lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
  let e : {val : {e : (mkQRRBTN m r B L_eval).E //
        (mkQRRBTN m r B L_eval).src e = .inl i} → Bool //
      (mkQRRBTN m r B L_eval).predVar (.inl i) val} ≃ Fin (2 ^ r) :=
    { toFun := fun ⟨val, hval⟩ => ⟨bitVecVal (fun b => val ⟨.inl (i, b), rfl⟩), hval.1⟩
      invFun := fun xv => ⟨mkVal xv, by
        refine ⟨?_, fun j => ?_⟩
        · change bitVecVal (ofNatBits r xv.1) < 2 ^ r
          rw [bitVecVal_ofNatBits xv.2]; exact xv.2
        · change bitVecVal (ofNatBits (min r 64) (xv.1 % secpRnsModuli j)) =
              bitVecVal (ofNatBits r xv.1) % secpRnsModuli j
          rw [bitVecVal_ofNatBits (hx_res_lt xv j), bitVecVal_ofNatBits xv.2]⟩
      left_inv := fun ⟨val, hval⟩ => by
        apply Subtype.ext
        funext ⟨e', he'⟩
        rcases e' with ⟨i', b⟩ | ⟨⟨i', j, b⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩
        · simp [mkQRRBTN, qrrSrc] at he'; subst i'
          dsimp only [mkQRRBTN] at hval ⊢
          change ofNatBits r (bitVecVal (fun b' => val ⟨.inl (i, b'), rfl⟩)) b =
            val ⟨.inl (i, b), rfl⟩
          rw [ofNatBits_bitVecVal]
        · simp [mkQRRBTN, qrrSrc] at he'; subst i'
          have h2j : bitVecVal (fun b' : Fin (min r 64) => val ⟨.inr (.inl (i, j, b')), rfl⟩) =
              bitVecVal (fun b' : Fin r => val ⟨.inl (i, b'), rfl⟩) % secpRnsModuli j := hval.2 j
          change ofNatBits (min r 64)
              (bitVecVal (fun b' : Fin r => val ⟨.inl (i, b'), rfl⟩) % secpRnsModuli j) b =
            val ⟨.inr (.inl (i, j, b)), rfl⟩
          rw [← h2j, ofNatBits_bitVecVal]
        · simp [mkQRRBTN, qrrSrc] at he'
        · simp [mkQRRBTN, qrrSrc] at he'
      right_inv := fun xv => Fin.ext (bitVecVal_ofNatBits xv.2) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem mkQRRBTN_var_support_c (m r B : ℕ)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (i : Fin m) :
    Nat.card {val : {e : (mkQRRBTN m r B L_eval).E //
        (mkQRRBTN m r B L_eval).src e = .inr (.inl i)} → Bool //
      (mkQRRBTN m r B L_eval).predVar (.inr (.inl i)) val} = p_secp := by
  have hp_lt_M : p_secp < ∏ j : Fin 9, secpRnsModuli j := by
    have h48 := secpRnsModuli_prod_gt_48p2
    have hp1 : 1 ≤ p_secp := p_secp_pos
    nlinarith
  let mkVal (cv : Fin p_secp) :
      {e : (mkQRRBTN m r B L_eval).E // (mkQRRBTN m r B L_eval).src e = .inr (.inl i)} → Bool
    | ⟨.inl _, he⟩ => False.elim (by simp [mkQRRBTN, qrrSrc] at he)
    | ⟨.inr (.inl _), he⟩ => False.elim (by simp [mkQRRBTN, qrrSrc] at he)
    | ⟨.inr (.inr (.inl (_, j, b))), _⟩ => ofNatBits 64 (cv.1 % secpRnsModuli j) b
    | ⟨.inr (.inr (.inr _)), he⟩ => False.elim (by simp [mkQRRBTN, qrrSrc] at he)
  let e : {val : {e : (mkQRRBTN m r B L_eval).E //
        (mkQRRBTN m r B L_eval).src e = .inr (.inl i)} → Bool //
      (mkQRRBTN m r B L_eval).predVar (.inr (.inl i)) val} ≃ Fin p_secp :=
    { toFun := fun ⟨_, hval⟩ => ⟨hval.choose, hval.choose_spec.1⟩
      invFun := fun cv => ⟨mkVal cv, ⟨cv.1, cv.2, fun j => by
        change bitVecVal (ofNatBits 64 (cv.1 % secpRnsModuli j)) = cv.1 % secpRnsModuli j
        exact bitVecVal_ofNatBits
          (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)⟩⟩
      left_inv := fun ⟨val, hval⟩ => by
        apply Subtype.ext
        funext ⟨e', he'⟩
        rcases e' with ⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨i', j, b⟩ | ⟨_, _, _⟩⟩
        · simp [mkQRRBTN, qrrSrc] at he'
        · simp [mkQRRBTN, qrrSrc] at he'
        · simp [mkQRRBTN, qrrSrc] at he'; subst i'
          dsimp only [mkQRRBTN] at hval ⊢
          change ofNatBits 64 (hval.choose % secpRnsModuli j) b =
            val ⟨.inr (.inr (.inl (i, j, b))), rfl⟩
          rw [← hval.choose_spec.2 j, ofNatBits_bitVecVal]
          rfl
        · simp [mkQRRBTN, qrrSrc] at he'
      right_inv := fun cv => by
        apply Fin.ext
        let hpred : ∃ c : ℕ, c < p_secp ∧ ∀ j : Fin 9,
            bitVecVal (fun b : Fin 64 => mkVal cv ⟨.inr (.inr (.inl (i, j, b))), rfl⟩) =
              c % secpRnsModuli j :=
          ⟨cv.1, cv.2, fun j =>
            bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)⟩
        change hpred.choose = cv.1
        apply crt_mod_injective (lt_trans hpred.choose_spec.1 hp_lt_M) (lt_trans cv.2 hp_lt_M)
        intro j
        rw [← hpred.choose_spec.2 j]
        exact bitVecVal_ofNatBits
          (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem mkQRRBTN_var_support_q (m r B : ℕ) (hB : B ≤ 24)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (k : Fin (m + 2)) :
    Nat.card {val : {e : (mkQRRBTN m r B L_eval).E //
        (mkQRRBTN m r B L_eval).src e = .inr (.inr k)} → Bool //
      (mkQRRBTN m r B L_eval).predVar (.inr (.inr k)) val} = 2 * B * p_secp := by
  have h2Bp_lt_M : 2 * B * p_secp < ∏ j : Fin 9, secpRnsModuli j :=
    secpRnsModuli_prod_gt_2Bp hB
  let mkVal (qv : Fin (2 * B * p_secp)) :
      {e : (mkQRRBTN m r B L_eval).E // (mkQRRBTN m r B L_eval).src e = .inr (.inr k)} → Bool
    | ⟨.inl _, he⟩ => False.elim (by simp [mkQRRBTN, qrrSrc] at he)
    | ⟨.inr (.inl _), he⟩ => False.elim (by simp [mkQRRBTN, qrrSrc] at he)
    | ⟨.inr (.inr (.inl _)), he⟩ => False.elim (by simp [mkQRRBTN, qrrSrc] at he)
    | ⟨.inr (.inr (.inr (_, j, b))), _⟩ => ofNatBits 64 (qv.1 % secpRnsModuli j) b
  let e : {val : {e : (mkQRRBTN m r B L_eval).E //
        (mkQRRBTN m r B L_eval).src e = .inr (.inr k)} → Bool //
      (mkQRRBTN m r B L_eval).predVar (.inr (.inr k)) val} ≃ Fin (2 * B * p_secp) :=
    { toFun := fun ⟨_, hval⟩ => ⟨hval.choose, hval.choose_spec.1⟩
      invFun := fun qv => ⟨mkVal qv, ⟨qv.1, qv.2, fun j => by
        change bitVecVal (ofNatBits 64 (qv.1 % secpRnsModuli j)) = qv.1 % secpRnsModuli j
        exact bitVecVal_ofNatBits
          (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)⟩⟩
      left_inv := fun ⟨val, hval⟩ => by
        apply Subtype.ext
        funext ⟨e', he'⟩
        rcases e' with ⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨k', j, b⟩⟩
        · simp [mkQRRBTN, qrrSrc] at he'
        · simp [mkQRRBTN, qrrSrc] at he'
        · simp [mkQRRBTN, qrrSrc] at he'
        · simp [mkQRRBTN, qrrSrc] at he'; subst k'
          dsimp only [mkQRRBTN] at hval ⊢
          change ofNatBits 64 (hval.choose % secpRnsModuli j) b =
            val ⟨.inr (.inr (.inr (k, j, b))), rfl⟩
          rw [← hval.choose_spec.2 j, ofNatBits_bitVecVal]
          rfl
      right_inv := fun qv => by
        apply Fin.ext
        let hpred : ∃ q' : ℕ, q' < 2 * B * p_secp ∧ ∀ j : Fin 9,
            bitVecVal (fun b : Fin 64 => mkVal qv ⟨.inr (.inr (.inr (k, j, b))), rfl⟩) =
              q' % secpRnsModuli j :=
          ⟨qv.1, qv.2, fun j =>
            bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)⟩
        change hpred.choose = qv.1
        apply crt_mod_injective (lt_trans hpred.choose_spec.1 h2Bp_lt_M) (lt_trans qv.2 h2Bp_lt_M)
        intro j
        rw [← hpred.choose_spec.2 j]
        exact bitVecVal_ofNatBits
          (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def bitExposedEquivFused (m r B : ℕ) (hB : B ≤ 24)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    {τ : (mkQRRBitExposedBTN m r B L_eval).E → Bool //
      (∀ u, (mkQRRBitExposedBTN m r B L_eval).predVar u (fun e => τ e.1)) ∧
      (∀ v, (mkQRRBitExposedBTN m r B L_eval).predCon v (fun e => τ e.1))} ≃
    {σ : (mkQRRBTN m r B L_eval).E → Bool //
      (∀ u, (mkQRRBTN m r B L_eval).predVar u (fun e => σ e.1)) ∧
      (∀ v, (mkQRRBTN m r B L_eval).predCon v (fun e => σ e.1))} := by
  have hp_lt_M : p_secp < ∏ j : Fin 9, secpRnsModuli j := by
    have h48 := secpRnsModuli_prod_gt_48p2
    have hp1 : 1 ≤ p_secp := p_secp_pos
    nlinarith
  have h2Bp_lt_M : 2 * B * p_secp < ∏ j : Fin 9, secpRnsModuli j :=
    secpRnsModuli_prod_gt_2Bp hB
  have h48n : 48 * p_secp < 2 ^ 262 := by exact_mod_cast bound_48p_lt_2p262
  let toFn :
      {τ : (mkQRRBitExposedBTN m r B L_eval).E → Bool //
        (∀ u, (mkQRRBitExposedBTN m r B L_eval).predVar u (fun e => τ e.1)) ∧
        (∀ v, (mkQRRBitExposedBTN m r B L_eval).predCon v (fun e => τ e.1))} →
      {σ : (mkQRRBTN m r B L_eval).E → Bool //
        (∀ u, (mkQRRBTN m r B L_eval).predVar u (fun e => σ e.1)) ∧
        (∀ v, (mkQRRBTN m r B L_eval).predCon v (fun e => σ e.1))} :=
    fun ⟨τ, hvar, hcon⟩ =>
      ⟨fun e => τ (.inl e),
        by
          rintro (i | (i | k))
          · exact hvar (.inl i)
          · exact ⟨bitVecVal (fun b : Fin 256 => τ (.inr (.inl (i, b)))), hvar (.inr (.inl i))⟩
          · exact ⟨bitVecVal (fun b : Fin 262 => τ (.inr (.inr (k, b)))), hvar (.inr (.inr k))⟩,
        by
          rintro (⟨⟩ | j)
          · exact hcon (.inl ())
          · exact hcon (.inr (.inr (.inr j)))⟩
  let invFn :
      {σ : (mkQRRBTN m r B L_eval).E → Bool //
        (∀ u, (mkQRRBTN m r B L_eval).predVar u (fun e => σ e.1)) ∧
        (∀ v, (mkQRRBTN m r B L_eval).predCon v (fun e => σ e.1))} →
      {τ : (mkQRRBitExposedBTN m r B L_eval).E → Bool //
        (∀ u, (mkQRRBitExposedBTN m r B L_eval).predVar u (fun e => τ e.1)) ∧
        (∀ v, (mkQRRBitExposedBTN m r B L_eval).predCon v (fun e => τ e.1))} :=
    fun ⟨σ, hvar, hcon⟩ =>
      let τ : (mkQRRBitExposedBTN m r B L_eval).E → Bool
        | .inl e => σ e
        | .inr (.inl (i, b)) => ofNatBits 256 (hvar (.inr (.inl i))).choose b
        | .inr (.inr (k, b)) => ofNatBits 262 (hvar (.inr (.inr k))).choose b
      have hc_bits : ∀ i, bitVecVal (fun b : Fin 256 => τ (.inr (.inl (i, b)))) =
          (hvar (.inr (.inl i))).choose := fun i =>
        bitVecVal_ofNatBits (lt_trans (hvar (.inr (.inl i))).choose_spec.1 p_secp_lt_2p256)
      have hq_bits : ∀ k, bitVecVal (fun b : Fin 262 => τ (.inr (.inr (k, b)))) =
          (hvar (.inr (.inr k))).choose := fun k => by
        have hq_lt_262 : (hvar (.inr (.inr k))).choose < 2 ^ 262 := by
          have h1 : (hvar (.inr (.inr k))).choose < 2 * B * p_secp :=
            (hvar (.inr (.inr k))).choose_spec.1
          have h2 : 2 * B * p_secp ≤ 48 * p_secp := Nat.mul_le_mul_right _ (by omega)
          exact lt_trans (lt_of_lt_of_le h1 h2) h48n
        exact bitVecVal_ofNatBits hq_lt_262
      ⟨τ,
        by
          rintro (i | (i | k))
          · exact hvar (.inl i)
          · refine ⟨?_, fun j => ?_⟩
            · rw [hc_bits i]; exact (hvar (.inr (.inl i))).choose_spec.1
            · rw [hc_bits i]; exact (hvar (.inr (.inl i))).choose_spec.2 j
          · refine ⟨?_, fun j => ?_⟩
            · rw [hq_bits k]; exact (hvar (.inr (.inr k))).choose_spec.1
            · rw [hq_bits k]; exact (hvar (.inr (.inr k))).choose_spec.2 j,
        by
          rintro (⟨⟩ | (i | (k | j)))
          · exact hcon (.inl ())
          · change bitVecVal (fun b : Fin 256 => τ (.inr (.inl (i, b)))) < p_secp
            rw [hc_bits i]; exact (hvar (.inr (.inl i))).choose_spec.1
          · change bitVecVal (fun b : Fin 262 => τ (.inr (.inr (k, b)))) < 2 * B * p_secp
            rw [hq_bits k]; exact (hvar (.inr (.inr k))).choose_spec.1
          · exact hcon (.inr j)⟩
  refine
    { toFun := toFn
      invFun := invFn
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨τ, hvar, hcon⟩
    apply Subtype.ext
    funext e
    rcases e with e | ⟨i, b⟩ | ⟨k, b⟩
    · rfl
    · let p := (toFn ⟨τ, hvar, hcon⟩).2.1 (.inr (.inl i))
      have hspec := p.choose_spec
      have hc_eq : p.choose = bitVecVal (fun b' : Fin 256 => τ (.inr (.inl (i, b')))) := by
        apply crt_mod_injective (lt_trans hspec.1 hp_lt_M)
          (lt_trans (hvar (.inr (.inl i))).1 hp_lt_M)
        intro j
        rw [← hspec.2 j, (hvar (.inr (.inl i))).2 j]
      change ofNatBits 256 p.choose b = τ (.inr (.inl (i, b)))
      rw [hc_eq, ofNatBits_bitVecVal]
    · let p := (toFn ⟨τ, hvar, hcon⟩).2.1 (.inr (.inr k))
      have hspec := p.choose_spec
      have hq_eq : p.choose = bitVecVal (fun b' : Fin 262 => τ (.inr (.inr (k, b')))) := by
        apply crt_mod_injective (lt_trans hspec.1 h2Bp_lt_M)
          (lt_trans (hvar (.inr (.inr k))).1 h2Bp_lt_M)
        intro j
        rw [← hspec.2 j, (hvar (.inr (.inr k))).2 j]
      change ofNatBits 262 p.choose b = τ (.inr (.inr (k, b)))
      rw [hq_eq, ofNatBits_bitVecVal]
  · rintro ⟨σ, hvar, hcon⟩
    apply Subtype.ext
    funext e
    rfl

theorem mkQRRBitExposedBTN_Z_eq_mkQRRBTN_Z (m r B : ℕ) (hB : B ≤ 24)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRBitExposedBTN m r B L_eval).Z = (mkQRRBTN m r B L_eval).Z := by
  rw [BipartiteBTN.Z_eq_card_valid, BipartiteBTN.Z_eq_card_valid]
  exact Nat.card_congr (bitExposedEquivFused m r B hB L_eval)

/-- Generic bijection from valid wire assignments of `mkQRRBTN m r B L_eval` to witness tuples
`(x, c, q')` when `2^r ≤ M` and `2 B p_secp ≤ M`, and `L_eval` preserves congruences mod `m_j`. -/
private noncomputable def validSigmaEquivWitness (m r B : ℕ) (_hr_lt : 2 ^ r < ∏ j : Fin 9, secpRnsModuli j)
    (hB : B ≤ 24)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (hL_cong : ∀ (x₁ x₂ c₁ c₂ : Fin m → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ k, L_eval x₁ c₁ k ≡ L_eval x₂ c₂ k [ZMOD (m_nat : ℤ)]) :
    {σ : (mkQRRBTN m r B L_eval).E → Bool //
      (∀ u, (mkQRRBTN m r B L_eval).predVar u (fun e => σ e.1)) ∧
      (∀ v, (mkQRRBTN m r B L_eval).predCon v (fun e => σ e.1))} ≃
    {xcq : (Fin m → ℕ) × (Fin m → ℕ) × (Fin (m + 2) → ℕ) //
      StrictOrdered r xcq.1 ∧
      (∀ i, xcq.2.1 i < p_secp) ∧
      (∀ k, xcq.2.2 k < 2 * B * p_secp) ∧
      (∀ k j, (secpRnsModuli j : ℤ) ∣
        (L_eval (fun i => (xcq.1 i : ℤ)) (fun i => (xcq.2.1 i : ℤ)) k -
          ((xcq.2.2 k : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int))} := by
  have hp_lt_M : p_secp < ∏ j : Fin 9, secpRnsModuli j := by
    have h48 := secpRnsModuli_prod_gt_48p2
    have hp1 : 1 ≤ p_secp := p_secp_pos
    nlinarith
  have h2Bp_lt_M : 2 * B * p_secp < ∏ j : Fin 9, secpRnsModuli j :=
    secpRnsModuli_prod_gt_2Bp hB
  have mod_zmod : ∀ (n m_nat : ℕ), ((n % m_nat : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (m_nat : ℤ)] := by
    intro n m_nat
    rw [Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_mod]
  refine
    { toFun := fun ⟨σ, hvar, hcon⟩ => ?_
      invFun := fun ⟨⟨x, c, q'⟩, hord, hc, hq', hcong⟩ => ?_
      left_inv := ?_
      right_inv := ?_ }
  · -- toFun
    let x : Fin m → ℕ := fun i => bitVecVal (fun b => σ (.inl (i, b)))
    let c : Fin m → ℕ := fun i => (hvar (.inr (.inl i))).choose
    let q' : Fin (m + 2) → ℕ := fun k => (hvar (.inr (.inr k))).choose
    refine ⟨(x, c, q'), ?_, ?_, ?_, ?_⟩
    · exact hcon (.inl ())
    · intro i; exact (hvar (.inr (.inl i))).choose_spec.1
    · intro k; exact (hvar (.inr (.inr k))).choose_spec.1
    · intro k j
      have hc_eq : ∀ i, bitVecVal (fun b => σ (.inr (.inr (.inl (i, j, b))))) =
          c i % secpRnsModuli j :=
        fun i => (hvar (.inr (.inl i))).choose_spec.2 j
      have hq_eq : bitVecVal (fun b => σ (.inr (.inr (.inr (k, j, b))))) =
          q' k % secpRnsModuli j :=
        (hvar (.inr (.inr k))).choose_spec.2 j
      have hx_eq : ∀ i, bitVecVal (fun b => σ (.inr (.inl (i, j, b)))) =
          x i % secpRnsModuli j :=
        fun i => (hvar (.inl i)).2 j
      have hcon_j := hcon (.inr j) k
      dsimp only [mkQRRBTN] at hcon_j
      have hx_cong : ∀ i,
          (bitVecVal (fun b => σ (.inr (.inl (i, j, b)))) : ℤ) ≡
            (x i : ℤ) [ZMOD (secpRnsModuli j : ℤ)] := by
        intro i
        rw [hx_eq i]
        exact mod_zmod _ _
      have hc_cong : ∀ i,
          (bitVecVal (fun b => σ (.inr (.inr (.inl (i, j, b))))) : ℤ) ≡
            (c i : ℤ) [ZMOD (secpRnsModuli j : ℤ)] := by
        intro i
        rw [hc_eq i]
        exact mod_zmod _ _
      have hL := hL_cong _ _ _ _ (secpRnsModuli j) hx_cong hc_cong k
      have hq_cong :
          ((bitVecVal (fun b => σ (.inr (.inr (.inr (k, j, b))))) : ℤ) -
              (B : ℤ) * p_secp_int) * p_secp_int ≡
            ((q' k : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int
              [ZMOD (secpRnsModuli j : ℤ)] := by
        rw [hq_eq]
        exact ((mod_zmod _ _).sub_right _).mul_right _
      have hdiff := hL.sub hq_cong
      rw [← Int.modEq_zero_iff_dvd] at hcon_j ⊢
      exact hdiff.symm.trans hcon_j
  · -- invFun
    let σ : QRREdge m r → Bool
      | .inl (i, b) => ofNatBits r (x i) b
      | .inr (.inl (i, j, b)) => ofNatBits (min r 64) (x i % secpRnsModuli j) b
      | .inr (.inr (.inl (i, j, b))) => ofNatBits 64 (c i % secpRnsModuli j) b
      | .inr (.inr (.inr (k, j, b))) => ofNatBits 64 (q' k % secpRnsModuli j) b
    have hx_res_lt : ∀ i j, x i % secpRnsModuli j < 2 ^ min r 64 := by
      intro i j
      by_cases h64 : r ≤ 64
      · rw [min_eq_left h64]
        exact lt_of_le_of_lt (Nat.mod_le _ _) (hord.1 i).2
      · rw [min_eq_right (le_of_not_ge h64)]
        exact lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
    have hc_res_lt : ∀ i j, c i % secpRnsModuli j < 2 ^ 64 := fun i j =>
      lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
    have hq_res_lt : ∀ k j, q' k % secpRnsModuli j < 2 ^ 64 := fun k j =>
      lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
    refine ⟨σ, ?_, ?_⟩
    · rintro (i | (i | k))
      · refine ⟨?_, fun j => ?_⟩
        · change bitVecVal (ofNatBits r (x i)) < 2 ^ r
          rw [bitVecVal_ofNatBits (hord.1 i).2]; exact (hord.1 i).2
        · change bitVecVal (ofNatBits (min r 64) (x i % secpRnsModuli j)) =
              bitVecVal (ofNatBits r (x i)) % secpRnsModuli j
          rw [bitVecVal_ofNatBits (hx_res_lt i j), bitVecVal_ofNatBits (hord.1 i).2]
      · refine ⟨c i, hc i, fun j => ?_⟩
        change bitVecVal (ofNatBits 64 (c i % secpRnsModuli j)) = c i % secpRnsModuli j
        exact bitVecVal_ofNatBits (hc_res_lt i j)
      · refine ⟨q' k, hq' k, fun j => ?_⟩
        change bitVecVal (ofNatBits 64 (q' k % secpRnsModuli j)) = q' k % secpRnsModuli j
        exact bitVecVal_ofNatBits (hq_res_lt k j)
    · rintro (⟨⟩ | j)
      · change StrictOrdered r (fun i => bitVecVal (ofNatBits r (x i)))
        simpa [bitVecVal_ofNatBits (hord.1 _).2] using hord
      · intro k
        dsimp only [mkQRRBTN]
        have hx_eq : ∀ i, bitVecVal (fun b => σ (.inr (.inl (i, j, b)))) = x i % secpRnsModuli j :=
          fun i => bitVecVal_ofNatBits (hx_res_lt i j)
        have hc_eq : ∀ i, bitVecVal (fun b => σ (.inr (.inr (.inl (i, j, b))))) = c i % secpRnsModuli j :=
          fun i => bitVecVal_ofNatBits (hc_res_lt i j)
        have hq_eq : bitVecVal (fun b => σ (.inr (.inr (.inr (k, j, b))))) = q' k % secpRnsModuli j :=
          bitVecVal_ofNatBits (hq_res_lt k j)
        simp_rw [hx_eq, hc_eq, hq_eq]
        have hL := hL_cong _ _ _ _ (secpRnsModuli j)
          (fun i => mod_zmod (x i) (secpRnsModuli j))
          (fun i => mod_zmod (c i) (secpRnsModuli j)) k
        have hq_cong :
            (((q' k % secpRnsModuli j : ℕ) : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int ≡
              ((q' k : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int
                [ZMOD (secpRnsModuli j : ℤ)] :=
          ((mod_zmod _ _).sub_right _).mul_right _
        rw [← Int.modEq_zero_iff_dvd]
        exact (hL.sub hq_cong).trans ((Int.modEq_zero_iff_dvd).mpr (hcong k j))
  · -- left_inv
    rintro ⟨σ, hvar, hcon⟩
    ext e
    rcases e with ⟨i, b⟩ | ⟨⟨i, j, b⟩ | ⟨i, j, b⟩ | ⟨k, j, b⟩⟩
    · change ofNatBits r (bitVecVal (fun b' => σ (.inl (i, b')))) b = σ (.inl (i, b))
      rw [ofNatBits_bitVecVal]
    · change ofNatBits (min r 64) (bitVecVal (fun b' => σ (.inl (i, b'))) % secpRnsModuli j) b =
        σ (.inr (.inl (i, j, b)))
      rw [← (hvar (.inl i)).2 j, ofNatBits_bitVecVal]
    · change ofNatBits 64 ((hvar (.inr (.inl i))).choose % secpRnsModuli j) b =
        σ (.inr (.inr (.inl (i, j, b))))
      rw [← (hvar (.inr (.inl i))).choose_spec.2 j, ofNatBits_bitVecVal]
    · change ofNatBits 64 ((hvar (.inr (.inr k))).choose % secpRnsModuli j) b =
        σ (.inr (.inr (.inr (k, j, b))))
      rw [← (hvar (.inr (.inr k))).choose_spec.2 j, ofNatBits_bitVecVal]
  · -- right_inv
    rintro ⟨⟨x, c, q'⟩, hord, hc, hq', _⟩
    apply Subtype.ext
    apply Prod.ext
    · ext i
      exact bitVecVal_ofNatBits (hord.1 i).2
    · apply Prod.ext
      · ext i
        let σ : QRREdge m r → Bool
          | .inl (i, b) => ofNatBits r (x i) b
          | .inr (.inl (i, j, b)) => ofNatBits (min r 64) (x i % secpRnsModuli j) b
          | .inr (.inr (.inl (i, j, b))) => ofNatBits 64 (c i % secpRnsModuli j) b
          | .inr (.inr (.inr (k, j, b))) => ofNatBits 64 (q' k % secpRnsModuli j) b
        have hvar_c : ∃ c0 : ℕ, c0 < p_secp ∧ ∀ j : Fin 9,
            bitVecVal (fun b : Fin 64 => σ (.inr (.inr (.inl (i, j, b))))) = c0 % secpRnsModuli j := by
          refine ⟨c i, hc i, fun j => ?_⟩
          exact bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)
        let c0 := hvar_c.choose
        have hc0_spec := hvar_c.choose_spec
        change c0 = c i
        apply crt_mod_injective (lt_trans hc0_spec.1 hp_lt_M) (lt_trans (hc i) hp_lt_M)
        intro j
        rw [← hc0_spec.2 j]
        exact bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)
      · ext k
        let σ : QRREdge m r → Bool
          | .inl (i, b) => ofNatBits r (x i) b
          | .inr (.inl (i, j, b)) => ofNatBits (min r 64) (x i % secpRnsModuli j) b
          | .inr (.inr (.inl (i, j, b))) => ofNatBits 64 (c i % secpRnsModuli j) b
          | .inr (.inr (.inr (k, j, b))) => ofNatBits 64 (q' k % secpRnsModuli j) b
        have hvar_q : ∃ q0 : ℕ, q0 < 2 * B * p_secp ∧ ∀ j : Fin 9,
            bitVecVal (fun b : Fin 64 => σ (.inr (.inr (.inr (k, j, b))))) = q0 % secpRnsModuli j := by
          refine ⟨q' k, hq' k, fun j => ?_⟩
          exact bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)
        let q0 := hvar_q.choose
        have hq0_spec := hvar_q.choose_spec
        change q0 = q' k
        apply crt_mod_injective (lt_trans hq0_spec.1 h2Bp_lt_M) (lt_trans (hq' k) h2Bp_lt_M)
        intro j
        rw [← hq0_spec.2 j]
        exact bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)

/-! ### Modular congruence preservation for `L3`, `L5`, `L7` -/

private lemma L3_modEq (tp : TargetPowers p_secp) :
    ∀ (x₁ x₂ c₁ c₂ : Fin 3 → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ k, L3 x₁ c₁ tp k ≡ L3 x₂ c₂ tp k [ZMOD (m_nat : ℤ)] := by
  intro x₁ x₂ c₁ c₂ m_nat hx hc k
  have hx' : ∀ i, (x₁ i : ZMod m_nat) = (x₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hx i)
  have hc' : ∀ i, (c₁ i : ZMod m_nat) = (c₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hc i)
  rw [← ZMod.intCast_eq_intCast_iff]
  fin_cases k <;> unfold L3 esym3_1 esym3_2 esym3_3 <;>
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hx', hc']

private lemma L5_modEq (tp : TargetPowers p_secp) :
    ∀ (x₁ x₂ c₁ c₂ : Fin 5 → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ k, L5 x₁ c₁ tp k ≡ L5 x₂ c₂ tp k [ZMOD (m_nat : ℤ)] := by
  intro x₁ x₂ c₁ c₂ m_nat hx hc k
  have hx' : ∀ i, (x₁ i : ZMod m_nat) = (x₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hx i)
  have hc' : ∀ i, (c₁ i : ZMod m_nat) = (c₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hc i)
  rw [← ZMod.intCast_eq_intCast_iff]
  fin_cases k <;> unfold L5 esym5_1 esym5_2 esym5_3 esym5_4 esym5_5 <;>
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hx', hc']

private lemma L7_modEq (tp : TargetPowers p_secp) :
    ∀ (x₁ x₂ c₁ c₂ : Fin 7 → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ k, L7 x₁ c₁ tp k ≡ L7 x₂ c₂ tp k [ZMOD (m_nat : ℤ)] := by
  intro x₁ x₂ c₁ c₂ m_nat hx hc k
  have hx' : ∀ i, (x₁ i : ZMod m_nat) = (x₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hx i)
  have hc' : ∀ i, (c₁ i : ZMod m_nat) = (c₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hc i)
  rw [← ZMod.intCast_eq_intCast_iff]
  fin_cases k <;> unfold L7 esym7_1 esym7_2 esym7_3 esym7_4 esym7_5 esym7_6 esym7_7 <;>
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hx', hc']

/-- Step-2 equivalence removing unique `q'` via Theorem 3.2 (`rns_iff_existsUnique_shifted`). -/
private noncomputable def rnsWitnessEquivDvd {m r B : ℕ}
    (hB_pos : 0 < B) (hB : B ≤ 24)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (hL_abs : ∀ (x c : Fin m → ℤ), (∀ i, 0 ≤ x i ∧ x i < 2 ^ r) →
      (∀ i, 0 ≤ c i ∧ c i < p_secp_int) → ∀ k, |L_eval x c k| < (B : ℤ) * p_secp_int ^ 2) :
    {xcq : (Fin m → ℕ) × (Fin m → ℕ) × (Fin (m + 2) → ℕ) //
      StrictOrdered r xcq.1 ∧
      (∀ i, xcq.2.1 i < p_secp) ∧
      (∀ k, xcq.2.2 k < 2 * B * p_secp) ∧
      (∀ k j, (secpRnsModuli j : ℤ) ∣
        (L_eval (fun i => (xcq.1 i : ℤ)) (fun i => (xcq.2.1 i : ℤ)) k -
          ((xcq.2.2 k : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int))} ≃
    {xc : (Fin m → ℕ) × (Fin m → ℕ) //
      StrictOrdered r xc.1 ∧
      (∀ i, xc.2 i < p_secp) ∧
      (∀ k, p_secp_int ∣ L_eval (fun i => (xc.1 i : ℤ)) (fun i => (xc.2 i : ℤ)) k)} := by
  have hM := secpRnsModuli_prod_gt_2Bp2 hB
  refine
    { toFun := fun ⟨⟨x, c, q'⟩, hord, hc, hq', hmod⟩ => ⟨(x, c), hord, hc, fun k => ?_⟩
      invFun := fun ⟨⟨x, c⟩, hord, hc, hdvd⟩ => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hLk := hL_abs (fun i => (x i : ℤ)) (fun i => (c i : ℤ))
      (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (hord.1 i).2⟩)
      (fun i => ⟨Int.natCast_nonneg _, by unfold p_secp_int; exact_mod_cast (hc i)⟩) k
    exact (rns_iff_existsUnique_shifted p_secp_pos hB_pos secpRnsModuli_coprime hM hLk).mpr
      ⟨q' k, hq' k, fun j => hmod k j⟩
  · have hq_ex : ∀ k : Fin (m + 2), ∃ q'k : ℕ, q'k < 2 * B * p_secp ∧
        ∀ j : Fin 9, (secpRnsModuli j : ℤ) ∣
          (L_eval (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) k -
            ((q'k : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int) := by
      intro k
      have hLk := hL_abs (fun i => (x i : ℤ)) (fun i => (c i : ℤ))
        (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (hord.1 i).2⟩)
        (fun i => ⟨Int.natCast_nonneg _, by unfold p_secp_int; exact_mod_cast (hc i)⟩) k
      exact (rns_iff_existsUnique_shifted p_secp_pos hB_pos secpRnsModuli_coprime hM hLk).mp (hdvd k)
    refine ⟨(x, c, fun k => (hq_ex k).choose), hord, hc,
      fun k => (hq_ex k).choose_spec.1, fun k j => (hq_ex k).choose_spec.2 j⟩
  · rintro ⟨⟨x, c, q'⟩, hord, hc, hq', hmod⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · ext k
        have hLk := hL_abs (fun i => (x i : ℤ)) (fun i => (c i : ℤ))
          (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (hord.1 i).2⟩)
          (fun i => ⟨Int.natCast_nonneg _, by unfold p_secp_int; exact_mod_cast (hc i)⟩) k
        let hdvd_k := (rns_iff_existsUnique_shifted p_secp_pos hB_pos secpRnsModuli_coprime hM hLk).mpr
          ⟨q' k, hq' k, fun j => hmod k j⟩
        let ex_k := (rns_iff_existsUnique_shifted p_secp_pos hB_pos secpRnsModuli_coprime hM hLk).mp hdvd_k
        exact rns_shifted_unique p_secp_pos secpRnsModuli_coprime hM hLk
          ex_k.choose_spec.1 (hq' k) ex_k.choose_spec.2 (fun j => hmod k j)
  · rintro ⟨⟨x, c⟩, hord, hc, hdvd⟩
    rfl

private lemma strictOrdered_zmod_injective {m r : ℕ} (hr : 2 ^ r ≤ p_secp)
    {x : Fin m → ℕ} (hx : StrictOrdered r x) :
    Function.Injective (fun i : Fin m => (x i : ZMod p_secp)) := by
  have : NeZero p_secp := ⟨Nat.ne_of_gt p_secp_pos⟩
  intro i j hij
  have hi_lt : x i < p_secp := lt_of_lt_of_le (hx.1 i).2 hr
  have hj_lt : x j < p_secp := lt_of_lt_of_le (hx.1 j).2 hr
  have hval := congr_arg ZMod.val hij
  rw [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hval
  exact strictOrdered_injective hx hval

/-- Step-3+4 equivalence: from `(x, c)` satisfying `H1 ∧ H2` mod `p_secp` to valid
factor-base decompositions `(x, y)` on `secpCurve (ZMod p_secp)` summing to `R`. -/
private noncomputable def relationsCardEquiv {m d r : ℕ}
    (hd : 2 ≤ d) (hm : m = 2 * d - 1) (hr : 2 ^ r ≤ p_secp)
    {xR yR : ZMod p_secp} (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ r → xR ≠ (x : ZMod p_secp))
    (eC : (Fin m → ZMod p_secp) ≃ (Fin d → ZMod p_secp) × (Fin (d - 1) → ZMod p_secp))
    (Pred : (Fin m → ℕ) → (Fin m → ZMod p_secp) → Prop)
    (hPred_iff : ∀ (x : Fin m → ℕ) (cm : Fin m → ZMod p_secp),
      Pred x cm ↔
        H1 (P_poly (eC cm).1) (Q_poly (eC cm).2) xR yR ∧
        H2 (P_poly (eC cm).1) (Q_poly (eC cm).2) xR
          (fun j : Fin (2 * d - 1) => ((x (finCongr hm.symm j) : ℕ) : ZMod p_secp))) :
    {xc : (Fin m → ℕ) × (Fin m → ℕ) // StrictOrdered r xc.1 ∧ (∀ i, xc.2 i < p_secp) ∧
      Pred xc.1 (fun i => (xc.2 i : ZMod p_secp))} ≃
    {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
      StrictOrdered r xy.1 ∧
      ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
        (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR} := by
  have : NeZero p_secp := ⟨Nat.ne_of_gt p_secp_pos⟩
  let castFun : {x : Fin m → ℕ // StrictOrdered r x} → (Fin (2 * d - 1) → ZMod p_secp) :=
    fun x j => ((x.1 (finCongr hm.symm j) : ℕ) : ZMod p_secp)
  let stepA : {xc : (Fin m → ℕ) × (Fin m → ℕ) // StrictOrdered r xc.1 ∧ (∀ i, xc.2 i < p_secp) ∧
      Pred xc.1 (fun i => (xc.2 i : ZMod p_secp))} ≃
      Σ x : {x : Fin m → ℕ // StrictOrdered r x},
        {ab : (Fin d → ZMod p_secp) × (Fin (d - 1) → ZMod p_secp) //
          H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧
          H2 (P_poly ab.1) (Q_poly ab.2) xR (castFun x)} :=
    { toFun := fun ⟨⟨x, c⟩, hord, hc, hP⟩ =>
        ⟨⟨x, hord⟩, ⟨eC (fun i => (c i : ZMod p_secp)), (hPred_iff x _).mp hP⟩⟩
      invFun := fun ⟨⟨x, hord⟩, ⟨ab, h12⟩⟩ =>
        let cm := eC.symm ab
        ⟨(x, fun i => (cm i).val), hord, fun i => (cm i).val_lt, (hPred_iff x _).mpr (by
          have hcm : (fun i => ((cm i).val : ZMod p_secp)) = cm := by
            ext i; exact ZMod.natCast_zmod_val (cm i)
          rwa [hcm, Equiv.apply_symm_apply])⟩
      left_inv := fun ⟨⟨x, c⟩, hord, hc, hP⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · ext i
          dsimp only
          rw [Equiv.symm_apply_apply]
          exact ZMod.val_natCast_of_lt (hc i)
      right_inv := fun ⟨⟨x, hord⟩, ⟨ab, h12⟩⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext
        dsimp only
        have hcm : (fun i => (((eC.symm ab) i).val : ZMod p_secp)) = eC.symm ab := by
          ext i; exact ZMod.natCast_zmod_val _
        rw [hcm, Equiv.apply_symm_apply] }
  let stepB :
      (Σ x : {x : Fin m → ℕ // StrictOrdered r x},
        {ab : (Fin d → ZMod p_secp) × (Fin (d - 1) → ZMod p_secp) //
          H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧
          H2 (P_poly ab.1) (Q_poly ab.2) xR (castFun x)}) ≃
      (Σ x : {x : Fin m → ℕ // StrictOrdered r x},
        {y : Fin (2 * d - 1) → ZMod p_secp //
          ∃ hy : ∀ j, (secpCurve (ZMod p_secp)).Equation (castFun x j) (y j),
            (∑ j : Fin (2 * d - 1), Point.mk (hy j)) = Point.mk hR}) := by
    refine Equiv.sigmaCongrRight fun x => ?_
    have hx_inj : Function.Injective (castFun x) := by
      intro i j hij
      apply (finCongr hm.symm).injective
      exact strictOrdered_zmod_injective hr x.2 hij
    have hxR' : ∀ j, xR ≠ castFun x j := fun j =>
      hxR (x.1 (finCongr hm.symm j)) (x.2.1 _).1 (x.2.1 _).2
    exact (qrr_bijection hd hR hx_inj hxR').symm
  let stepC :
      (Σ x : {x : Fin m → ℕ // StrictOrdered r x},
        {y : Fin (2 * d - 1) → ZMod p_secp //
          ∃ hy : ∀ j, (secpCurve (ZMod p_secp)).Equation (castFun x j) (y j),
            (∑ j : Fin (2 * d - 1), Point.mk (hy j)) = Point.mk hR}) ≃
      {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
        StrictOrdered r xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR} :=
    { toFun := fun s =>
        let x := s.1.1
        let hord := s.1.2
        let y := s.2.1
        let y' : Fin m → ZMod p_secp := fun i => y (finCongr hm i)
        ⟨(x, y'), hord, by
          rcases s.2.2 with ⟨hy, hsum⟩
          have hy' : ∀ i : Fin m, (secpCurve (ZMod p_secp)).Equation (x i : ZMod p_secp) (y' i) := by
            intro i
            have h0 := hy (finCongr hm i)
            change (secpCurve (ZMod p_secp)).Equation
              ((x (finCongr hm.symm (finCongr hm i)) : ℕ) : ZMod p_secp) (y' i) at h0
            rwa [show finCongr hm.symm (finCongr hm i) = i from Fin.ext rfl] at h0
          refine ⟨hy', ?_⟩
          have hs : (∑ i : Fin m, Point.mk (hy' i)) =
              ∑ j : Fin (2 * d - 1), Point.mk (hy j) := by
            refine Fintype.sum_equiv (finCongr hm) _ _ fun i => ?_
            rw [Point.mk, Point.mk, Point.some.injEq]
            refine ⟨?_, rfl⟩
            dsimp only [castFun]
            rw [show finCongr hm.symm (finCongr hm i) = i from Fin.ext rfl]
          exact hs.trans hsum⟩
      invFun := fun s =>
        let x := s.1.1
        let hord := s.2.1
        let y := s.1.2
        let y0 : Fin (2 * d - 1) → ZMod p_secp := fun j => y (finCongr hm.symm j)
        ⟨⟨x, hord⟩, ⟨y0, by
          rcases s.2.2 with ⟨hy, hsum⟩
          have hy0 : ∀ j : Fin (2 * d - 1),
              (secpCurve (ZMod p_secp)).Equation (castFun ⟨x, hord⟩ j) (y0 j) :=
            fun j => hy (finCongr hm.symm j)
          refine ⟨hy0, ?_⟩
          have hs : (∑ j : Fin (2 * d - 1), Point.mk (hy0 j)) =
              ∑ i : Fin m, Point.mk (hy i) :=
            Fintype.sum_equiv (finCongr hm.symm) _ _ fun j => rfl
          exact hs.trans hsum⟩⟩
      left_inv := fun ⟨⟨x, hord⟩, ⟨y, _⟩⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext
        ext j
        exact congrArg y (Fin.ext rfl)
      right_inv := fun ⟨⟨x, y⟩, _⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · ext i
          exact congrArg y (Fin.ext rfl) }
  exact (stepA.trans stepB).trans stepC

private noncomputable def qrrBTN_3_equiv
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 86 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    {σ : (qrrBTN_3 tp).E → Bool //
      (∀ u, (qrrBTN_3 tp).predVar u (fun e => σ e.1)) ∧
      (∀ v, (qrrBTN_3 tp).predCon v (fun e => σ e.1))} ≃
    {xy : (Fin 3 → ℕ) × (Fin 3 → ZMod p_secp) //
      StrictOrdered 86 xy.1 ∧
      ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
        (∑ i : Fin 3, Point.mk (hy i)) = Point.mk hR} := by
  have h2 := pow86_lt_p
  unfold p_secp_int at h2
  have h2n : 2 ^ 86 < p_secp := by exact_mod_cast h2
  have hr_lt_M : 2 ^ 86 < ∏ j : Fin 9, secpRnsModuli j := by
    have hp : p_secp < ∏ j : Fin 9, secpRnsModuli j := by
      have h48 := secpRnsModuli_prod_gt_48p2
      have hp1 : 1 ≤ p_secp := p_secp_pos
      nlinarith
    exact lt_trans h2n hp
  have hr_le_p : 2 ^ 86 ≤ p_secp := le_of_lt h2n
  let e1 := validSigmaEquivWitness 3 86 12 hr_lt_M (by norm_num) (fun x c => L3 x c tp) (L3_modEq tp)
  let e2 := rnsWitnessEquivDvd (by norm_num) (by norm_num) (fun x c => L3 x c tp)
    (fun x c hx hc => abs_L3_lt hx hc hxR_b hyR_b hval)
  let e3 := relationsCardEquiv (d := 2) (by norm_num) (rfl : (3 : ℕ) = 2 * 2 - 1) hr_le_p hR hxR
    abOfC_3
    (fun x cm => H1 (P_poly (abOfC_3 cm).1) (Q_poly (d := 2) (abOfC_3 cm).2) (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp) ∧
      H2 (P_poly (abOfC_3 cm).1) (Q_poly (d := 2) (abOfC_3 cm).2) (tp.xR : ZMod p_secp)
        (fun j : Fin 3 => ((x (finCongr (rfl : (2 * 2 - 1 : ℕ) = 3) j) : ℕ) : ZMod p_secp)))
    (fun _ _ => Iff.rfl)
  let e23 : {xc : (Fin 3 → ℕ) × (Fin 3 → ℕ) //
      StrictOrdered 86 xc.1 ∧ (∀ i, xc.2 i < p_secp) ∧
      (∀ k, p_secp_int ∣ L3 (fun i => (xc.1 i : ℤ)) (fun i => (xc.2 i : ℤ)) tp k)} ≃
      {xc : (Fin 3 → ℕ) × (Fin 3 → ℕ) //
        StrictOrdered 86 xc.1 ∧ (∀ i, xc.2 i < p_secp) ∧
        (H1 (P_poly (abOfC_3 (fun i => (xc.2 i : ZMod p_secp))).1)
            (Q_poly (d := 2) (abOfC_3 (fun i => (xc.2 i : ZMod p_secp))).2)
            (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp) ∧
          H2 (P_poly (abOfC_3 (fun i => (xc.2 i : ZMod p_secp))).1)
            (Q_poly (d := 2) (abOfC_3 (fun i => (xc.2 i : ZMod p_secp))).2)
            (tp.xR : ZMod p_secp) (fun j : Fin 3 => ((xc.1 (finCongr rfl j) : ℕ) : ZMod p_secp)))} :=
    Equiv.subtypeEquivRight fun ⟨x, c⟩ =>
      and_congr_right fun _ => and_congr_right fun _ => by
        have hfn : (fun j : Fin 3 => ((x (finCongr rfl j) : ℕ) : ZMod p_secp)) =
            (fun j : Fin 3 => (x j : ZMod p_secp)) :=
          funext fun j => congrArg (fun idx => (x idx : ZMod p_secp)) (Fin.ext rfl)
        rw [hfn]
        unfold p_secp_int
        simpa only [Int.cast_natCast] using
          (coeff_equiv_m3 (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) tp hval).symm
  exact (e1.trans e2).trans (e23.trans e3)

private noncomputable def qrrBTN_5_equiv
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 52 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    {σ : (qrrBTN_5 tp).E → Bool //
      (∀ u, (qrrBTN_5 tp).predVar u (fun e => σ e.1)) ∧
      (∀ v, (qrrBTN_5 tp).predCon v (fun e => σ e.1))} ≃
    {xy : (Fin 5 → ℕ) × (Fin 5 → ZMod p_secp) //
      StrictOrdered 52 xy.1 ∧
      ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
        (∑ i : Fin 5, Point.mk (hy i)) = Point.mk hR} := by
  have h2 := pow52_lt_p
  unfold p_secp_int at h2
  have h2n : 2 ^ 52 < p_secp := by exact_mod_cast h2
  have hr_lt_M : 2 ^ 52 < ∏ j : Fin 9, secpRnsModuli j := by
    have hp : p_secp < ∏ j : Fin 9, secpRnsModuli j := by
      have h48 := secpRnsModuli_prod_gt_48p2
      have hp1 : 1 ≤ p_secp := p_secp_pos
      nlinarith
    exact lt_trans h2n hp
  have hr_le_p : 2 ^ 52 ≤ p_secp := le_of_lt h2n
  let e1 := validSigmaEquivWitness 5 52 24 hr_lt_M (by norm_num) (fun x c => L5 x c tp) (L5_modEq tp)
  let e2 := rnsWitnessEquivDvd (by norm_num) (by norm_num) (fun x c => L5 x c tp)
    (fun x c hx hc => abs_L5_lt hx hc hxR_b hyR_b hval)
  let e3 := relationsCardEquiv (d := 3) (by norm_num) (rfl : (5 : ℕ) = 2 * 3 - 1) hr_le_p hR hxR
    abOfC_5
    (fun x cm => H1 (P_poly (abOfC_5 cm).1) (Q_poly (d := 3) (abOfC_5 cm).2) (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp) ∧
      H2 (P_poly (abOfC_5 cm).1) (Q_poly (d := 3) (abOfC_5 cm).2) (tp.xR : ZMod p_secp)
        (fun j : Fin 5 => ((x (finCongr (rfl : (2 * 3 - 1 : ℕ) = 5) j) : ℕ) : ZMod p_secp)))
    (fun _ _ => Iff.rfl)
  let e23 : {xc : (Fin 5 → ℕ) × (Fin 5 → ℕ) //
      StrictOrdered 52 xc.1 ∧ (∀ i, xc.2 i < p_secp) ∧
      (∀ k, p_secp_int ∣ L5 (fun i => (xc.1 i : ℤ)) (fun i => (xc.2 i : ℤ)) tp k)} ≃
      {xc : (Fin 5 → ℕ) × (Fin 5 → ℕ) //
        StrictOrdered 52 xc.1 ∧ (∀ i, xc.2 i < p_secp) ∧
        (H1 (P_poly (abOfC_5 (fun i => (xc.2 i : ZMod p_secp))).1)
            (Q_poly (d := 3) (abOfC_5 (fun i => (xc.2 i : ZMod p_secp))).2)
            (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp) ∧
          H2 (P_poly (abOfC_5 (fun i => (xc.2 i : ZMod p_secp))).1)
            (Q_poly (d := 3) (abOfC_5 (fun i => (xc.2 i : ZMod p_secp))).2)
            (tp.xR : ZMod p_secp) (fun j : Fin 5 => ((xc.1 (finCongr rfl j) : ℕ) : ZMod p_secp)))} :=
    Equiv.subtypeEquivRight fun ⟨x, c⟩ =>
      and_congr_right fun _ => and_congr_right fun _ => by
        have hfn : (fun j : Fin 5 => ((x (finCongr rfl j) : ℕ) : ZMod p_secp)) =
            (fun j : Fin 5 => (x j : ZMod p_secp)) :=
          funext fun j => congrArg (fun idx => (x idx : ZMod p_secp)) (Fin.ext rfl)
        rw [hfn]
        unfold p_secp_int
        simpa only [Int.cast_natCast] using
          (coeff_equiv_m5 (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) tp hval).symm
  exact (e1.trans e2).trans (e23.trans e3)

private noncomputable def qrrBTN_7_equiv
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 37 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    {σ : (qrrBTN_7 tp).E → Bool //
      (∀ u, (qrrBTN_7 tp).predVar u (fun e => σ e.1)) ∧
      (∀ v, (qrrBTN_7 tp).predCon v (fun e => σ e.1))} ≃
    {xy : (Fin 7 → ℕ) × (Fin 7 → ZMod p_secp) //
      StrictOrdered 37 xy.1 ∧
      ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
        (∑ i : Fin 7, Point.mk (hy i)) = Point.mk hR} := by
  have h2 := pow37_lt_p
  unfold p_secp_int at h2
  have h2n : 2 ^ 37 < p_secp := by exact_mod_cast h2
  have hr_lt_M : 2 ^ 37 < ∏ j : Fin 9, secpRnsModuli j := by
    have hp : p_secp < ∏ j : Fin 9, secpRnsModuli j := by
      have h48 := secpRnsModuli_prod_gt_48p2
      have hp1 : 1 ≤ p_secp := p_secp_pos
      nlinarith
    exact lt_trans h2n hp
  have hr_le_p : 2 ^ 37 ≤ p_secp := le_of_lt h2n
  let e1 := validSigmaEquivWitness 7 37 23 hr_lt_M (by norm_num) (fun x c => L7 x c tp) (L7_modEq tp)
  let e2 := rnsWitnessEquivDvd (by norm_num) (by norm_num) (fun x c => L7 x c tp)
    (fun x c hx hc => abs_L7_lt hx hc hxR_b hyR_b hval)
  let e3 := relationsCardEquiv (d := 4) (by norm_num) (rfl : (7 : ℕ) = 2 * 4 - 1) hr_le_p hR hxR
    abOfC_7
    (fun x cm => H1 (P_poly (abOfC_7 cm).1) (Q_poly (d := 4) (abOfC_7 cm).2) (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp) ∧
      H2 (P_poly (abOfC_7 cm).1) (Q_poly (d := 4) (abOfC_7 cm).2) (tp.xR : ZMod p_secp)
        (fun j : Fin 7 => ((x (finCongr (rfl : (2 * 4 - 1 : ℕ) = 7) j) : ℕ) : ZMod p_secp)))
    (fun _ _ => Iff.rfl)
  let e23 : {xc : (Fin 7 → ℕ) × (Fin 7 → ℕ) //
      StrictOrdered 37 xc.1 ∧ (∀ i, xc.2 i < p_secp) ∧
      (∀ k, p_secp_int ∣ L7 (fun i => (xc.1 i : ℤ)) (fun i => (xc.2 i : ℤ)) tp k)} ≃
      {xc : (Fin 7 → ℕ) × (Fin 7 → ℕ) //
        StrictOrdered 37 xc.1 ∧ (∀ i, xc.2 i < p_secp) ∧
        (H1 (P_poly (abOfC_7 (fun i => (xc.2 i : ZMod p_secp))).1)
            (Q_poly (d := 4) (abOfC_7 (fun i => (xc.2 i : ZMod p_secp))).2)
            (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp) ∧
          H2 (P_poly (abOfC_7 (fun i => (xc.2 i : ZMod p_secp))).1)
            (Q_poly (d := 4) (abOfC_7 (fun i => (xc.2 i : ZMod p_secp))).2)
            (tp.xR : ZMod p_secp) (fun j : Fin 7 => ((xc.1 (finCongr rfl j) : ℕ) : ZMod p_secp)))} :=
    Equiv.subtypeEquivRight fun ⟨x, c⟩ =>
      and_congr_right fun _ => and_congr_right fun _ => by
        have hfn : (fun j : Fin 7 => ((x (finCongr rfl j) : ℕ) : ZMod p_secp)) =
            (fun j : Fin 7 => (x j : ZMod p_secp)) :=
          funext fun j => congrArg (fun idx => (x idx : ZMod p_secp)) (Fin.ext rfl)
        rw [hfn]
        unfold p_secp_int
        simpa only [Int.cast_natCast] using
          (coeff_equiv_m7 (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) tp hval).symm
  exact (e1.trans e2).trans (e23.trans e3)

/-- **Corollary 4.1 (`m = 3, r = 86`)**: Unconditional exact partition-function bijection for `qrrBTN_3`. -/
theorem qrrBTN_3_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 86 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrBTN_3 tp).Z =
      Nat.card {xy : (Fin 3 → ℕ) × (Fin 3 → ZMod p_secp) //
        StrictOrdered 86 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 3, Point.mk (hy i)) = Point.mk hR} := by
  rw [BipartiteBTN.Z_eq_card_valid]
  exact Nat.card_congr (qrrBTN_3_equiv tp hval hxR_b hyR_b hR hxR)

/-- **Corollary 4.1 (`m = 5, r = 52`)**: Unconditional exact partition-function bijection for `qrrBTN_5`. -/
theorem qrrBTN_5_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 52 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrBTN_5 tp).Z =
      Nat.card {xy : (Fin 5 → ℕ) × (Fin 5 → ZMod p_secp) //
        StrictOrdered 52 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 5, Point.mk (hy i)) = Point.mk hR} := by
  rw [BipartiteBTN.Z_eq_card_valid]
  exact Nat.card_congr (qrrBTN_5_equiv tp hval hxR_b hyR_b hR hxR)

/-- **Corollary 4.1 (`m = 7, r = 37`)**: Unconditional exact partition-function bijection for `qrrBTN_7`. -/
theorem qrrBTN_7_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 37 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrBTN_7 tp).Z =
      Nat.card {xy : (Fin 7 → ℕ) × (Fin 7 → ZMod p_secp) //
        StrictOrdered 37 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 7, Point.mk (hy i)) = Point.mk hR} := by
  rw [BipartiteBTN.Z_eq_card_valid]
  exact Nat.card_congr (qrrBTN_7_equiv tp hval hxR_b hyR_b hR hxR)

theorem qrrBTN_3_Z_pos_iff_exists_decomposition
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 86 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    0 < (qrrBTN_3 tp).Z ↔
      ∃ xy : (Fin 3 → ℕ) × (Fin 3 → ZMod p_secp),
        StrictOrdered 86 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 3, Point.mk (hy i)) = Point.mk hR := by
  classical
  rw [BipartiteBTN.Z_eq_card_valid, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  exact (qrrBTN_3_equiv tp hval hxR_b hyR_b hR hxR).nonempty_congr.trans nonempty_subtype

theorem qrrBTN_5_Z_pos_iff_exists_decomposition
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 52 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    0 < (qrrBTN_5 tp).Z ↔
      ∃ xy : (Fin 5 → ℕ) × (Fin 5 → ZMod p_secp),
        StrictOrdered 52 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 5, Point.mk (hy i)) = Point.mk hR := by
  classical
  rw [BipartiteBTN.Z_eq_card_valid, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  exact (qrrBTN_5_equiv tp hval hxR_b hyR_b hR hxR).nonempty_congr.trans nonempty_subtype

theorem qrrBTN_7_Z_pos_iff_exists_decomposition
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 37 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    0 < (qrrBTN_7 tp).Z ↔
      ∃ xy : (Fin 7 → ℕ) × (Fin 7 → ZMod p_secp),
        StrictOrdered 37 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 7, Point.mk (hy i)) = Point.mk hR := by
  classical
  rw [BipartiteBTN.Z_eq_card_valid, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  exact (qrrBTN_7_equiv tp hval hxR_b hyR_b hR hxR).nonempty_congr.trans nonempty_subtype

theorem qrrBitExposed_3_Z_eq_qrrBTN_Z (tp : TargetPowers p_secp) :
    (mkQRRBitExposedBTN 3 86 12 (fun x c => L3 x c tp)).Z = (qrrBTN_3 tp).Z := by
  unfold qrrBTN_3
  exact mkQRRBitExposedBTN_Z_eq_mkQRRBTN_Z 3 86 12 (by norm_num) (fun x c => L3 x c tp)

theorem qrrBitExposed_5_Z_eq_qrrBTN_Z (tp : TargetPowers p_secp) :
    (mkQRRBitExposedBTN 5 52 24 (fun x c => L5 x c tp)).Z = (qrrBTN_5 tp).Z := by
  unfold qrrBTN_5
  exact mkQRRBitExposedBTN_Z_eq_mkQRRBTN_Z 5 52 24 (by norm_num) (fun x c => L5 x c tp)

theorem qrrBitExposed_7_Z_eq_qrrBTN_Z (tp : TargetPowers p_secp) :
    (mkQRRBitExposedBTN 7 37 23 (fun x c => L7 x c tp)).Z = (qrrBTN_7 tp).Z := by
  unfold qrrBTN_7
  exact mkQRRBitExposedBTN_Z_eq_mkQRRBTN_Z 7 37 23 (by norm_num) (fun x c => L7 x c tp)

theorem qrrBitExposed_3_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 86 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (mkQRRBitExposedBTN 3 86 12 (fun x c => L3 x c tp)).Z =
      Nat.card {xy : (Fin 3 → ℕ) × (Fin 3 → ZMod p_secp) //
        StrictOrdered 86 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 3, Point.mk (hy i)) = Point.mk hR} := by
  rw [qrrBitExposed_3_Z_eq_qrrBTN_Z tp]
  exact qrrBTN_3_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

theorem qrrBitExposed_5_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 52 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (mkQRRBitExposedBTN 5 52 24 (fun x c => L5 x c tp)).Z =
      Nat.card {xy : (Fin 5 → ℕ) × (Fin 5 → ZMod p_secp) //
        StrictOrdered 52 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 5, Point.mk (hy i)) = Point.mk hR} := by
  rw [qrrBitExposed_5_Z_eq_qrrBTN_Z tp]
  exact qrrBTN_5_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

theorem qrrBitExposed_7_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 37 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (mkQRRBitExposedBTN 7 37 23 (fun x c => L7 x c tp)).Z =
      Nat.card {xy : (Fin 7 → ℕ) × (Fin 7 → ZMod p_secp) //
        StrictOrdered 37 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 7, Point.mk (hy i)) = Point.mk hR} := by
  rw [qrrBitExposed_7_Z_eq_qrrBTN_Z tp]
  exact qrrBTN_7_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

end Corollary41

end QRR
