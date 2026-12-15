import QRR.BTN
import QRR.BTNPareto

/-!
# Degree-3 Gate-Level Bipartite BTN Compiler, Verified Pseudo-Mersenne RNS Gates,
# and Reference EC Arithmetic Cost-Model Comparisons

This module establishes standalone gate-level and tensor-network complexity theorems:
1. **Universal Daisy-Chain Degree-3 BTN Compiler (`CheckedDAG.toDegree3BTN`)**:
   Compiles any 2-input Boolean DAG with constant rails (`false`, `true`) and wire assertions
   (`nGates` 2-input gates, `nChecks` assertions) into an exact `BipartiteBTN` with
   `maxDegree ≤ 3` (local tensor truth-table size `≤ 8`),
   `edgeCount = 2 + nIn + 7 * nGates + 3 * nChecks`, and
   `Z = Nat.card { x // checksHold x = true }`.
2. **Verified Arithmetic & 2-Fold 64-Bit Pseudo-Mersenne RNS Gate Library**:
   Constructs explicit 2-input Boolean gate DAGs for ripple-carry addition (`5w` gates),
   two's-complement subtraction & comparison (`6w` / `6w + 1` gates), equality checking
   (`2w` gates, `1` check), muxing (`3w` gates), schoolbook multiplication (`6 * w1 * w2` gates),
   and exact 2-fold pseudo-Mersenne reduction and modular arithmetic modulo `2^64 - δ`
   (`0 < δ < 2^10`).
3. **End-to-End Ordinary Secp256k1 Degree-3 RNS BTNs (`qrrDeg3BTN_{3,5,7}`)**:
   Compiles the factored `17 / 35 / 59`-multiplication per-modulus ordinary single-coset QRR-RNS
   programs (`L3/L5/L7`, distinct from the mixed-coset systems of `QRR/EisensteinGLV.lean`:
   `542,508 / 1,120,334 / 1,893,050` RNS gates; `6,558,503 / 12,336,769 / 20,024,776` total
   gates; `56 / 80 / 104` checks) into degree-3 BTNs with `45,912,027 / 86,360,999 / 140,178,155`
   edges and `Z(qrrDeg3BTN_m) = |Relations_m(R)|`, and proves machine-checked numerical gate-count
   comparisons against specified schoolbook and 2-level Karatsuba reference EC cost models
   (`47.42× / 42.23× / 36.50×`, `26.68× / 23.76× / 20.53×`, and `2.10× / 2.07× / 1.87×`
   relational schoolbook), rather than general circuit lower bounds.
-/

namespace QRR

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## 1. Bit-Vector Arithmetic Helpers -/

section BitHelpers

lemma bitVecVal_one (b : Fin 1 → Bool) : bitVecVal b = (b 0).toNat := by
  unfold bitVecVal
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero]
  cases b 0 <;> rfl

lemma bitVecVal_succ_top {w : ℕ} (b : Fin (w + 1) → Bool) :
    bitVecVal b = bitVecVal (fun i : Fin w => b i.castSucc) + 2 ^ w * (b (Fin.last w)).toNat := by
  unfold bitVecVal
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  cases b (Fin.last w) <;> simp

lemma bitVecVal_split {a b : ℕ} (f : Fin (a + b) → Bool) :
    bitVecVal f =
      bitVecVal (fun i : Fin a => f ⟨i.1, by omega⟩) +
      2 ^ a * bitVecVal (fun j : Fin b => f ⟨a + j.1, by omega⟩) := by
  unfold bitVecVal
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfj : f (Fin.natAdd a j) = f ⟨a + j.1, by omega⟩ := rfl
  simp only [Fin.val_natAdd, pow_add, hfj]
  split_ifs <;> ring

lemma bitVecVal_zeroExtend {w1 w2 : ℕ} (h : w1 ≤ w2) (b : Fin w1 → Bool) :
    bitVecVal (fun i : Fin w2 => if hi : i.1 < w1 then b ⟨i.1, hi⟩ else false) = bitVecVal b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bitVecVal_split]
  have h1 : bitVecVal (fun i : Fin w1 =>
      if hi : (⟨i.1, by omega⟩ : Fin (w1 + k)).1 < w1 then b ⟨i.1, hi⟩ else false) =
      bitVecVal b := by
    congr 1; ext i; simp [i.isLt]
  have h2 : bitVecVal (fun j : Fin k =>
      if hi : (⟨w1 + j.1, by omega⟩ : Fin (w1 + k)).1 < w1 then b ⟨w1 + j.1, hi⟩ else false) = 0 := by
    unfold bitVecVal
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ w1 + j.1 < w1 := by omega
    simp [hnot]
  rw [h1, h2, mul_zero, add_zero]

lemma bitVecVal_ofNatBits_mod {w n : ℕ} :
    bitVecVal (ofNatBits w n) = n % 2 ^ w := by
  have heq : ofNatBits w n = ofNatBits w (n % 2 ^ w) := by
    ext i
    unfold ofNatBits
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.2, Bool.true_and]
  rw [heq]
  exact bitVecVal_ofNatBits (Nat.mod_lt n (by positivity))

lemma bitVecVal_inj {w : ℕ} {a b : Fin w → Bool} (h : bitVecVal a = bitVecVal b) : a = b := by
  have h1 := ofNatBits_bitVecVal a
  have h2 := ofNatBits_bitVecVal b
  rw [← h1, ← h2, h]

end BitHelpers

/-! ## 2. 2-Input Checked Boolean DAG (`CheckedDAG`) -/

/-- Universal 2-input Boolean gate basis (`AND`, `XOR`, `OR`, `AND-NOT`). -/
inductive GateOp where
  | andG
  | xorG
  | orG
  | andNotG
  deriving DecidableEq, Repr

def GateOp.eval : GateOp → Bool → Bool → Bool
  | .andG, a, b => a && b
  | .xorG, a, b => Bool.xor a b
  | .orG, a, b => a || b
  | .andNotG, a, b => a && !b

structure GateNode (limit : ℕ) where
  op : GateOp
  in1 : Fin limit
  in2 : Fin limit

/-- Combinational 2-input Boolean DAG with constant rails (`0 => false`, `1 => true`),
`nIn` input wires (`2 .. 2 + nIn - 1`), `nGates` topological gates (`2 + nIn .. 2 + nIn + nGates - 1`),
`nChecks` Boolean `= true` assertions, and `nOut` output wires. -/
structure CheckedDAG (nIn nOut : ℕ) where
  nGates : ℕ
  gates : (g : Fin nGates) → GateNode (2 + nIn + g.1)
  nChecks : ℕ
  checks : Fin nChecks → Fin (2 + nIn + nGates)
  outputs : Fin nOut → Fin (2 + nIn + nGates)

namespace CheckedDAG

/-- Wire evaluation depends only on `(nGates, gates)`, so changing `outputs` or adding `checks`
preserves `wireVal` definitionally (`rfl`). -/
def evalWires {nIn : ℕ} (nGates : ℕ) (gates : (g : Fin nGates) → GateNode (2 + nIn + g.1))
    (x : Fin nIn → Bool) : (s : ℕ) → s ≤ nGates → Fin (2 + nIn + s) → Bool
  | 0, _, w =>
    if h0 : w.1 = 0 then false
    else if h1 : w.1 = 1 then true
    else x ⟨w.1 - 2, by have hw := w.2; omega⟩
  | s + 1, hs, w =>
    if hw : w.1 < 2 + nIn + s then
      evalWires nGates gates x s (Nat.le_of_succ_le hs) ⟨w.1, hw⟩
    else
      let gt := gates ⟨s, hs⟩
      let prev := evalWires nGates gates x s (Nat.le_of_succ_le hs)
      gt.op.eval (prev gt.in1) (prev gt.in2)

private lemma evalWires_zero {nIn : ℕ} (nGates : ℕ)
    (gates : (g : Fin nGates) → GateNode (2 + nIn + g.1)) (x : Fin nIn → Bool)
    (hs : 0 ≤ nGates) (w : Fin (2 + nIn + 0)) :
    evalWires nGates gates x 0 hs w =
      if h0 : w.1 = 0 then false
      else if h1 : w.1 = 1 then true
      else x ⟨w.1 - 2, by have hw := w.2; omega⟩ := rfl

private lemma evalWires_succ {nIn : ℕ} (nGates : ℕ)
    (gates : (g : Fin nGates) → GateNode (2 + nIn + g.1)) (x : Fin nIn → Bool)
    (s : ℕ) (hs : s + 1 ≤ nGates) (w : Fin (2 + nIn + (s + 1))) :
    evalWires nGates gates x (s + 1) hs w =
      if hw : w.1 < 2 + nIn + s then
        evalWires nGates gates x s (Nat.le_of_succ_le hs) ⟨w.1, hw⟩
      else
        let gt := gates ⟨s, hs⟩
        let prev := evalWires nGates gates x s (Nat.le_of_succ_le hs)
        gt.op.eval (prev gt.in1) (prev gt.in2) := rfl

lemma evalWires_eq_of_le {nIn : ℕ} (nGates : ℕ)
    (gates : (g : Fin nGates) → GateNode (2 + nIn + g.1)) (x : Fin nIn → Bool) :
    ∀ (s2 : ℕ) (hs2 : s2 ≤ nGates) (s1 : ℕ) (h12 : s1 ≤ s2) (w : Fin (2 + nIn + s1)),
      evalWires nGates gates x s2 hs2 ⟨w.1, by omega⟩ =
        evalWires nGates gates x s1 (le_trans h12 hs2) w
  | 0, _, s1, h12, _ => by
    have hs1 : s1 = 0 := by omega
    subst hs1; rfl
  | s2 + 1, hs2, s1, h12, w => by
    by_cases hlt : s1 ≤ s2
    · rw [evalWires_succ]
      have hw : w.1 < 2 + nIn + s2 := by have hw' := w.2; omega
      simp only [hw, ↓reduceDIte]
      exact evalWires_eq_of_le nGates gates x s2 (Nat.le_of_succ_le hs2) s1 hlt w
    · have hs1 : s1 = s2 + 1 := by omega
      subst hs1; rfl

/-- Evaluated Boolean value of wire `w` under input `x`. -/
def wireVal {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (w : Fin (2 + nIn + C.nGates)) : Bool :=
  evalWires C.nGates C.gates x C.nGates le_rfl w

@[simp] lemma wireVal_const0 {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool) :
    C.wireVal x ⟨0, by omega⟩ = false := by
  unfold wireVal
  rw [evalWires_eq_of_le C.nGates C.gates x C.nGates le_rfl 0 (Nat.zero_le _) ⟨0, by omega⟩]
  rfl

@[simp] lemma wireVal_const1 {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool) :
    C.wireVal x ⟨1, by omega⟩ = true := by
  unfold wireVal
  rw [evalWires_eq_of_le C.nGates C.gates x C.nGates le_rfl 0 (Nat.zero_le _) ⟨1, by omega⟩]
  rfl

@[simp] lemma wireVal_in {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (i : Fin nIn) :
    C.wireVal x ⟨2 + i.1, by omega⟩ = x i := by
  unfold wireVal
  rw [evalWires_eq_of_le C.nGates C.gates x C.nGates le_rfl 0 (Nat.zero_le _) ⟨2 + i.1, by omega⟩]
  rw [evalWires_zero]
  have h0 : 2 + i.1 ≠ 0 := by omega
  have h1 : 2 + i.1 ≠ 1 := by omega
  simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel_left]

lemma wireVal_gate {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (g : Fin C.nGates) :
    C.wireVal x ⟨2 + nIn + g.1, by omega⟩ =
      (C.gates g).op.eval
        (C.wireVal x ⟨(C.gates g).in1.1, by have := (C.gates g).in1.2; omega⟩)
        (C.wireVal x ⟨(C.gates g).in2.1, by have := (C.gates g).in2.2; omega⟩) := by
  unfold wireVal
  rw [evalWires_eq_of_le C.nGates C.gates x C.nGates le_rfl (g.1 + 1) g.2 ⟨2 + nIn + g.1, by omega⟩]
  rw [evalWires_succ]
  have hnot : ¬ (2 + nIn + g.1 < 2 + nIn + g.1) := lt_irrefl _
  simp only [hnot, ↓reduceDIte]
  have h1 := (evalWires_eq_of_le C.nGates C.gates x C.nGates le_rfl g.1 (Nat.le_of_lt g.2) (C.gates g).in1).symm
  have h2 := (evalWires_eq_of_le C.nGates C.gates x C.nGates le_rfl g.1 (Nat.le_of_lt g.2) (C.gates g).in2).symm
  rw [h1, h2]

def outputsVal {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool) :
    Fin nOut → Bool :=
  fun o => C.wireVal x (C.outputs o)

def checksHold {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool) : Bool :=
  decide (∀ c : Fin C.nChecks, C.wireVal x (C.checks c) = true)

lemma checksHold_iff {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool) :
    C.checksHold x = true ↔ ∀ c : Fin C.nChecks, C.wireVal x (C.checks c) = true := by
  simp [checksHold]

/-- Non-dependent `ℕ`-indexed wire evaluation (avoids `Fin` proof-cast mismatches). -/
def wireValN {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool) (w : ℕ) : Bool :=
  if hw : w < 2 + nIn + C.nGates then C.wireVal x ⟨w, hw⟩ else false

/-- `ℕ`-indexed output wire index for output slot `o`. -/
def outIdx {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (o : Fin nOut) : ℕ :=
  (C.outputs o).1

lemma outIdx_lt {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (o : Fin nOut) :
    C.outIdx o < 2 + nIn + C.nGates :=
  (C.outputs o).2

lemma wireValN_lt {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) :
    C.wireValN x w = C.wireVal x ⟨w, hw⟩ := by
  unfold wireValN; simp only [hw, ↓reduceDIte]

@[simp] lemma wireValN_const0 {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool) :
    C.wireValN x 0 = false := by
  rw [wireValN_lt C x 0 (by omega), wireVal_const0]

@[simp] lemma wireValN_const1 {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool) :
    C.wireValN x 1 = true := by
  rw [wireValN_lt C x 1 (by omega), wireVal_const1]

lemma wireValN_constBool {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (b : Bool) :
    C.wireValN x b.toNat = b := by
  cases b <;> simp

@[simp] lemma wireValN_in {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (i : Fin nIn) :
    C.wireValN x (2 + i.1) = x i := by
  rw [wireValN_lt C x (2 + i.1) (by have := i.2; omega), wireVal_in]

lemma wireValN_eq_in {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (w : ℕ) (i : Fin nIn) (hw : w = 2 + i.1) :
    C.wireValN x w = x i := by
  subst hw; exact wireValN_in C x i

lemma wireValN_eq_in' {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (w : ℕ) (h2 : 2 ≤ w) (hlt : w < 2 + nIn) :
    C.wireValN x w = x ⟨w - 2, by omega⟩ :=
  wireValN_eq_in C x w ⟨w - 2, by omega⟩ (by dsimp only; omega)

@[simp] lemma wireValN_out {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (o : Fin nOut) :
    C.wireValN x (C.outIdx o) = C.outputsVal x o := by
  rw [wireValN_lt C x (C.outIdx o) (C.outIdx_lt o)]
  rfl

lemma wireValN_gate {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) (x : Fin nIn → Bool)
    (g : Fin C.nGates) :
    C.wireValN x (2 + nIn + g.1) =
      (C.gates g).op.eval (C.wireValN x (C.gates g).in1.1) (C.wireValN x (C.gates g).in2.1) := by
  rw [wireValN_lt C x (2 + nIn + g.1) (by have := g.2; omega),
      wireValN_lt C x (C.gates g).in1.1 (by have := (C.gates g).in1.2; omega),
      wireValN_lt C x (C.gates g).in2.1 (by have := (C.gates g).in2.2; omega)]
  exact wireVal_gate C x g

/-! ### Compositional Primitives (`ℕ`-indexed args/outputs): `emptyDAG`, `withOutputs`, `addCheck`, `primGate`, `callSub` -/

def emptyDAG (nIn : ℕ) : CheckedDAG nIn 0 where
  nGates := 0
  gates := fun g => Fin.elim0 g
  nChecks := 0
  checks := fun c => Fin.elim0 c
  outputs := fun o => Fin.elim0 o

@[simp] lemma emptyDAG_nGates (nIn : ℕ) : (emptyDAG nIn).nGates = 0 := rfl
@[simp] lemma emptyDAG_nChecks (nIn : ℕ) : (emptyDAG nIn).nChecks = 0 := rfl
@[simp] lemma emptyDAG_checksHold (nIn : ℕ) (x : Fin nIn → Bool) :
    (emptyDAG nIn).checksHold x = true := by
  rw [checksHold_iff]; intro c; exact Fin.elim0 c

/-- Reassign outputs of `C` using `ℕ` wire indices without adding gates or checks. -/
def withOutputs {nIn nOut nOut' : ℕ} (C : CheckedDAG nIn nOut)
    (outs : Fin nOut' → ℕ) (houts : ∀ o, outs o < 2 + nIn + C.nGates := by omega) :
    CheckedDAG nIn nOut' where
  nGates := C.nGates
  gates := C.gates
  nChecks := C.nChecks
  checks := C.checks
  outputs := fun o => ⟨outs o, houts o⟩

@[simp] lemma withOutputs_nGates {nIn nOut nOut' : ℕ} (C : CheckedDAG nIn nOut)
    (outs : Fin nOut' → ℕ) (houts : ∀ o, outs o < 2 + nIn + C.nGates) :
    (C.withOutputs outs houts).nGates = C.nGates := rfl

@[simp] lemma withOutputs_nChecks {nIn nOut nOut' : ℕ} (C : CheckedDAG nIn nOut)
    (outs : Fin nOut' → ℕ) (houts : ∀ o, outs o < 2 + nIn + C.nGates) :
    (C.withOutputs outs houts).nChecks = C.nChecks := rfl

@[simp] lemma withOutputs_wireValN {nIn nOut nOut' : ℕ} (C : CheckedDAG nIn nOut)
    (outs : Fin nOut' → ℕ) (houts : ∀ o, outs o < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) (w : ℕ) :
    (C.withOutputs outs houts).wireValN x w = C.wireValN x w := rfl

@[simp] lemma withOutputs_checksHold {nIn nOut nOut' : ℕ} (C : CheckedDAG nIn nOut)
    (outs : Fin nOut' → ℕ) (houts : ∀ o, outs o < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) :
    (C.withOutputs outs houts).checksHold x = C.checksHold x := rfl

@[simp] lemma withOutputs_outputsVal {nIn nOut nOut' : ℕ} (C : CheckedDAG nIn nOut)
    (outs : Fin nOut' → ℕ) (houts : ∀ o, outs o < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) (o : Fin nOut') :
    (C.withOutputs outs houts).outputsVal x o = C.wireValN x (outs o) := by
  change C.wireVal x ⟨outs o, houts o⟩ = C.wireValN x (outs o)
  exact (C.wireValN_lt x (outs o) (houts o)).symm

@[simp] lemma withOutputs_outIdx {nIn nOut nOut' : ℕ} (C : CheckedDAG nIn nOut)
    (outs : Fin nOut' → ℕ) (houts : ∀ o, outs o < 2 + nIn + C.nGates) (o : Fin nOut') :
    (C.withOutputs outs houts).outIdx o = outs o := rfl

/-- Append a single assertion `wire = true` (`0` gates, `+1` check). -/
def addCheck {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates := by omega) : CheckedDAG nIn nOut where
  nGates := C.nGates
  gates := C.gates
  nChecks := C.nChecks + 1
  checks := fun c => if hc : c.1 < C.nChecks then C.checks ⟨c.1, hc⟩ else ⟨w, hw⟩
  outputs := C.outputs

@[simp] lemma addCheck_nGates {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) : (C.addCheck w hw).nGates = C.nGates := rfl

@[simp] lemma addCheck_nChecks {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) : (C.addCheck w hw).nChecks = C.nChecks + 1 := rfl

@[simp] lemma addCheck_wireValN {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) (x : Fin nIn → Bool) (u : ℕ) :
    (C.addCheck w hw).wireValN x u = C.wireValN x u := rfl

@[simp] lemma addCheck_outputsVal {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) (x : Fin nIn → Bool) :
    (C.addCheck w hw).outputsVal x = C.outputsVal x := rfl

@[simp] lemma addCheck_outIdx {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) (o : Fin nOut) :
    (C.addCheck w hw).outIdx o = C.outIdx o := rfl

private lemma addCheck_checks_lt {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) (c : Fin C.nChecks) :
    (C.addCheck w hw).checks ⟨c.1, by simp only [addCheck_nChecks]; omega⟩ = C.checks c := by
  dsimp only [addCheck]; simp only [c.2, ↓reduceDIte]

private lemma addCheck_checks_last {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) :
    (C.addCheck w hw).checks ⟨C.nChecks, by simp only [addCheck_nChecks]; omega⟩ = ⟨w, hw⟩ := by
  dsimp only [addCheck]
  have hnot : ¬ (C.nChecks < C.nChecks) := lt_irrefl _
  simp only [hnot, ↓reduceDIte]

@[simp] lemma addCheck_checksHold {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : ℕ) (hw : w < 2 + nIn + C.nGates) (x : Fin nIn → Bool) :
    (C.addCheck w hw).checksHold x = (C.checksHold x && C.wireValN x w) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, checksHold_iff, checksHold_iff]
  constructor
  · intro h
    refine ⟨fun c => ?_, ?_⟩
    · have hc := h ⟨c.1, by simp only [addCheck_nChecks]; omega⟩
      rw [addCheck_checks_lt] at hc
      exact hc
    · have hc := h ⟨C.nChecks, by simp only [addCheck_nChecks]; omega⟩
      rw [addCheck_checks_last] at hc
      rw [C.wireValN_lt x w hw]
      exact hc
  · rintro ⟨h1, h2⟩ c
    by_cases hc : c.1 < C.nChecks
    · have hce : c = ⟨(⟨c.1, hc⟩ : Fin C.nChecks).1, by simp only [addCheck_nChecks]; omega⟩ := rfl
      rw [hce, addCheck_checks_lt]
      exact h1 ⟨c.1, hc⟩
    · have hcl : c = ⟨C.nChecks, by simp only [addCheck_nChecks]; omega⟩ :=
        Fin.ext (by have hc' := c.2; simp only [addCheck_nChecks] at hc'; dsimp only; omega)
      rw [hcl, addCheck_checks_last]
      change C.wireVal x ⟨w, hw⟩ = true
      rw [← C.wireValN_lt x w hw]; exact h2

def primGate (op : GateOp) : CheckedDAG 2 1 where
  nGates := 1
  gates := fun _ => ⟨op, ⟨2, by omega⟩, ⟨3, by omega⟩⟩
  nChecks := 0
  checks := fun c => Fin.elim0 c
  outputs := fun _ => ⟨4, by omega⟩

@[simp] lemma primGate_nGates (op : GateOp) : (primGate op).nGates = 1 := rfl
@[simp] lemma primGate_nChecks (op : GateOp) : (primGate op).nChecks = 0 := rfl

@[simp] lemma primGate_checksHold (op : GateOp) (x : Fin 2 → Bool) :
    (primGate op).checksHold x = true := by
  rw [checksHold_iff]; intro c; exact Fin.elim0 c

@[simp] lemma primGate_outputsVal (op : GateOp) (x : Fin 2 → Bool) :
    (primGate op).outputsVal x 0 = op.eval (x 0) (x 1) := by
  have hg0 : 0 < (primGate op).nGates := by simp only [primGate_nGates]; omega
  change (primGate op).wireValN x (2 + 2 + 0) = _
  rw [wireValN_gate (primGate op) x ⟨0, hg0⟩]
  have h1 : (primGate op).wireValN x ((primGate op).gates ⟨0, hg0⟩).in1.1 = x 0 :=
    wireValN_eq_in _ x 2 0 rfl
  have h2 : (primGate op).wireValN x ((primGate op).gates ⟨0, hg0⟩).in2.1 = x 1 :=
    wireValN_eq_in _ x 3 1 rfl
  rw [h1, h2]
  rfl

def assertTrue : CheckedDAG 1 0 :=
  (emptyDAG 1).addCheck 2 (by simp only [emptyDAG_nGates]; omega)

@[simp] lemma assertTrue_nGates : assertTrue.nGates = 0 := rfl
@[simp] lemma assertTrue_nChecks : assertTrue.nChecks = 1 := rfl

@[simp] lemma assertTrue_checksHold (x : Fin 1 → Bool) :
    assertTrue.checksHold x = x 0 := by
  unfold assertTrue
  rw [addCheck_checksHold, emptyDAG_checksHold, Bool.true_and]
  exact wireValN_in (emptyDAG 1) x 0

/-- Lift a wire index of `sub` (`2 + k + gSub`) into `C.callSub sub args` (`2 + nIn + gC + gSub`). -/
def liftSubWire {nIn gC k : ℕ} (args : Fin k → Fin (2 + nIn + gC))
    (gSub : ℕ) (w : Fin (2 + k + gSub)) : Fin (2 + nIn + (gC + gSub)) :=
  if h0 : w.1 = 0 then ⟨0, by omega⟩
  else if h1 : w.1 = 1 then ⟨1, by omega⟩
  else if hin : w.1 < 2 + k then
    ⟨(args ⟨w.1 - 2, by omega⟩).1, by have := (args ⟨w.1 - 2, by omega⟩).2; omega⟩
  else ⟨2 + nIn + gC + (w.1 - (2 + k)), by have hw := w.2; omega⟩

/-- Append subcircuit `sub : CheckedDAG k m` onto `C`, feeding `ℕ`-indexed `args : Fin k → ℕ` as inputs.
Preserves all prior wire values and exposes `sub`'s `m` lifted output wires as the new outputs. -/
def callSub {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut) (sub : CheckedDAG k m)
    (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates := by omega) :
    CheckedDAG nIn m where
  nGates := C.nGates + sub.nGates
  gates := fun g =>
    let args' : Fin k → Fin (2 + nIn + C.nGates) := fun i => ⟨args i, hargs i⟩
    if hg : g.1 < C.nGates then
      let gt := C.gates ⟨g.1, hg⟩
      ⟨gt.op,
        ⟨gt.in1.1, by have h := gt.in1.2; dsimp only at h; omega⟩,
        ⟨gt.in2.1, by have h := gt.in2.2; dsimp only at h; omega⟩⟩
    else
      let g2 : Fin sub.nGates := ⟨g.1 - C.nGates, by have hg' := g.2; omega⟩
      let gt := sub.gates g2
      let w1 := liftSubWire args' g2.1 gt.in1
      let w2 := liftSubWire args' g2.1 gt.in2
      ⟨gt.op,
        ⟨w1.1, by have h := w1.2; dsimp only [g2] at h; omega⟩,
        ⟨w2.1, by have h := w2.2; dsimp only [g2] at h; omega⟩⟩
  nChecks := C.nChecks + sub.nChecks
  checks := fun c =>
    let args' : Fin k → Fin (2 + nIn + C.nGates) := fun i => ⟨args i, hargs i⟩
    if hc : c.1 < C.nChecks then
      ⟨(C.checks ⟨c.1, hc⟩).1, by have := (C.checks ⟨c.1, hc⟩).2; omega⟩
    else
      liftSubWire args' sub.nGates (sub.checks ⟨c.1 - C.nChecks, by have hc' := c.2; omega⟩)
  outputs := fun o =>
    let args' : Fin k → Fin (2 + nIn + C.nGates) := fun i => ⟨args i, hargs i⟩
    liftSubWire args' sub.nGates (sub.outputs o)

@[simp] lemma callSub_nGates {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut) (sub : CheckedDAG k m)
    (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates) :
    (C.callSub sub args hargs).nGates = C.nGates + sub.nGates := rfl

@[simp] lemma callSub_nChecks {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut) (sub : CheckedDAG k m)
    (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates) :
    (C.callSub sub args hargs).nChecks = C.nChecks + sub.nChecks := rfl

private lemma callSub_gates_lo {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut) (sub : CheckedDAG k m)
    (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates) (g : Fin C.nGates) :
    let g' : Fin (C.callSub sub args hargs).nGates := ⟨g.1, by simp only [callSub_nGates]; omega⟩
    ((C.callSub sub args hargs).gates g').op = (C.gates g).op ∧
    ((C.callSub sub args hargs).gates g').in1.1 = (C.gates g).in1.1 ∧
    ((C.callSub sub args hargs).gates g').in2.1 = (C.gates g).in2.1 := by
  dsimp only [callSub]
  simp only [g.2, ↓reduceDIte]
  exact ⟨trivial, trivial, trivial⟩

private lemma subGate_cast_eq {nIn gC k n : ℕ} (gates : (g : Fin n) → GateNode (2 + k + g.1))
    (args' : Fin k → Fin (2 + nIn + gC)) {a b : Fin n} (h : a = b) :
    (gates a).op = (gates b).op ∧
    (liftSubWire args' a.1 (gates a).in1).1 = (liftSubWire args' b.1 (gates b).in1).1 ∧
    (liftSubWire args' a.1 (gates a).in2).1 = (liftSubWire args' b.1 (gates b).in2).1 := by
  subst h; exact ⟨rfl, rfl, rfl⟩

private lemma callSub_gates_hi {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut) (sub : CheckedDAG k m)
    (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates) (g2 : Fin sub.nGates) :
    let args' : Fin k → Fin (2 + nIn + C.nGates) := fun i => ⟨args i, hargs i⟩
    let g' : Fin (C.callSub sub args hargs).nGates := ⟨C.nGates + g2.1, by simp only [callSub_nGates]; omega⟩
    ((C.callSub sub args hargs).gates g').op = (sub.gates g2).op ∧
    ((C.callSub sub args hargs).gates g').in1.1 = (liftSubWire args' g2.1 (sub.gates g2).in1).1 ∧
    ((C.callSub sub args hargs).gates g').in2.1 = (liftSubWire args' g2.1 (sub.gates g2).in2).1 := by
  dsimp only [callSub]
  have hnot : ¬ (C.nGates + g2.1 < C.nGates) := by omega
  rw [dite_eq_right_of_eq_false (eq_false hnot)]
  exact subGate_cast_eq sub.gates _ (Fin.ext (by simp))

private lemma callSub_wireVal_prefix {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut)
    (sub : CheckedDAG k m) (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) :
    ∀ (s : ℕ) (hs : s ≤ C.nGates) (w : Fin (2 + nIn + s)),
      (C.callSub sub args hargs).wireVal x ⟨w.1, by simp only [callSub_nGates]; have hw := w.2; omega⟩ =
        C.wireVal x ⟨w.1, by have hw := w.2; omega⟩
  | 0, _, w => by
    have hw' := w.2
    by_cases h0 : w.1 = 0
    · have hA : (⟨w.1, by simp only [callSub_nGates]; omega⟩ :
          Fin (2 + nIn + (C.callSub sub args hargs).nGates)) = ⟨0, by omega⟩ := Fin.ext h0
      have hB : (⟨w.1, by omega⟩ : Fin (2 + nIn + C.nGates)) = ⟨0, by omega⟩ := Fin.ext h0
      rw [hA, hB, wireVal_const0, wireVal_const0]
    · by_cases h1 : w.1 = 1
      · have hA : (⟨w.1, by simp only [callSub_nGates]; omega⟩ :
            Fin (2 + nIn + (C.callSub sub args hargs).nGates)) = ⟨1, by omega⟩ := Fin.ext h1
        have hB : (⟨w.1, by omega⟩ : Fin (2 + nIn + C.nGates)) = ⟨1, by omega⟩ := Fin.ext h1
        rw [hA, hB, wireVal_const1, wireVal_const1]
      · let i : Fin nIn := ⟨w.1 - 2, by omega⟩
        have hw : w.1 = 2 + i.1 := by dsimp only [i]; omega
        have hA : (⟨w.1, by simp only [callSub_nGates]; omega⟩ :
            Fin (2 + nIn + (C.callSub sub args hargs).nGates)) = ⟨2 + i.1, by omega⟩ := Fin.ext hw
        have hB : (⟨w.1, by omega⟩ : Fin (2 + nIn + C.nGates)) = ⟨2 + i.1, by omega⟩ := Fin.ext hw
        rw [hA, hB, wireVal_in, wireVal_in]
  | s + 1, hs, w => by
    have hw' := w.2
    by_cases hlt : w.1 < 2 + nIn + s
    · exact callSub_wireVal_prefix C sub args hargs x s (Nat.le_of_succ_le hs) ⟨w.1, hlt⟩
    · have hw : w.1 = 2 + nIn + s := by omega
      let g : Fin C.nGates := ⟨s, hs⟩
      let g' : Fin (C.callSub sub args hargs).nGates := ⟨s, by simp only [callSub_nGates]; omega⟩
      have hA : (⟨w.1, by simp only [callSub_nGates]; omega⟩ :
          Fin (2 + nIn + (C.callSub sub args hargs).nGates)) = ⟨2 + nIn + g'.1, by omega⟩ := Fin.ext hw
      have hB : (⟨w.1, by omega⟩ : Fin (2 + nIn + C.nGates)) = ⟨2 + nIn + g.1, by omega⟩ := Fin.ext hw
      rw [hA, hB, wireVal_gate, wireVal_gate]
      rcases callSub_gates_lo C sub args hargs g with ⟨hop, hi1, hi2⟩
      have heq1 : (⟨((C.callSub sub args hargs).gates g').in1.1, by
            have h1 := ((C.callSub sub args hargs).gates g').in1.2
            dsimp only [g'] at h1; simp only [callSub_nGates]; omega⟩ :
            Fin (2 + nIn + (C.callSub sub args hargs).nGates)) =
          ⟨(C.gates g).in1.1, by have := (C.gates g).in1.2; simp only [callSub_nGates]; omega⟩ :=
        Fin.ext hi1
      have heq2 : (⟨((C.callSub sub args hargs).gates g').in2.1, by
            have h2 := ((C.callSub sub args hargs).gates g').in2.2
            dsimp only [g'] at h2; simp only [callSub_nGates]; omega⟩ :
            Fin (2 + nIn + (C.callSub sub args hargs).nGates)) =
          ⟨(C.gates g).in2.1, by have := (C.gates g).in2.2; simp only [callSub_nGates]; omega⟩ :=
        Fin.ext hi2
      rw [hop, heq1, heq2,
          callSub_wireVal_prefix C sub args hargs x s (Nat.le_of_succ_le hs) (C.gates g).in1,
          callSub_wireVal_prefix C sub args hargs x s (Nat.le_of_succ_le hs) (C.gates g).in2]

lemma callSub_wireVal_old {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut)
    (sub : CheckedDAG k m) (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) (w : Fin (2 + nIn + C.nGates)) :
    (C.callSub sub args hargs).wireVal x ⟨w.1, by simp only [callSub_nGates]; have hw := w.2; omega⟩ =
      C.wireVal x w :=
  callSub_wireVal_prefix C sub args hargs x C.nGates le_rfl w

@[simp] lemma callSub_wireValN_old {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut)
    (sub : CheckedDAG k m) (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) (w : ℕ) (hw : w < 2 + nIn + C.nGates) :
    (C.callSub sub args hargs).wireValN x w = C.wireValN x w := by
  rw [wireValN_lt (C.callSub sub args hargs) x w (by simp only [callSub_nGates]; omega),
      wireValN_lt C x w hw]
  exact callSub_wireVal_old C sub args hargs x ⟨w, hw⟩

lemma callSub_wireValN_of {nIn nOut k m : ℕ} {C : CheckedDAG nIn nOut}
    {sub : CheckedDAG k m} {args : Fin k → ℕ} {hargs : ∀ i, args i < 2 + nIn + C.nGates}
    {x : Fin nIn → Bool} {w : ℕ} (hw : w < 2 + nIn + C.nGates) :
    (C.callSub sub args hargs).wireValN x w = C.wireValN x w :=
  callSub_wireValN_old C sub args hargs x w hw

private lemma callSub_wireVal_lift {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut)
    (sub : CheckedDAG k m) (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) :
    let args' : Fin k → Fin (2 + nIn + C.nGates) := fun i => ⟨args i, hargs i⟩
    ∀ (s : ℕ) (hs : s ≤ sub.nGates) (w : Fin (2 + k + s)),
      (C.callSub sub args hargs).wireVal x ⟨(liftSubWire args' s w).1, by
          have := (liftSubWire args' s w).2; simp only [callSub_nGates]; omega⟩ =
        sub.wireVal (fun i => C.wireValN x (args i)) ⟨w.1, by have hw := w.2; omega⟩
  | 0, _, w => by
    have hw' := w.2
    by_cases h0 : w.1 = 0
    · have hl : (liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).1 = 0 := by
        unfold liftSubWire; simp only [h0, ↓reduceDIte]
      have hA : (⟨(liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).1, by
          have := (liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).2
          simp only [callSub_nGates]; omega⟩ :
          Fin (2 + nIn + (C.callSub sub args hargs).nGates)) = ⟨0, by omega⟩ := Fin.ext hl
      have hB : (⟨w.1, by omega⟩ : Fin (2 + k + sub.nGates)) = ⟨0, by omega⟩ := Fin.ext h0
      rw [hA, hB, wireVal_const0, wireVal_const0]
    · by_cases h1 : w.1 = 1
      · have hl : (liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).1 = 1 := by
          unfold liftSubWire
          simp only [h0, ↓reduceDIte]
          simp only [h1, ↓reduceDIte]
        have hA : (⟨(liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).1, by
            have := (liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).2
            simp only [callSub_nGates]; omega⟩ :
            Fin (2 + nIn + (C.callSub sub args hargs).nGates)) = ⟨1, by omega⟩ := Fin.ext hl
        have hB : (⟨w.1, by omega⟩ : Fin (2 + k + sub.nGates)) = ⟨1, by omega⟩ := Fin.ext h1
        rw [hA, hB, wireVal_const1, wireVal_const1]
      · have hin : w.1 < 2 + k := by omega
        let i : Fin k := ⟨w.1 - 2, by omega⟩
        have hl : (liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).1 = args i := by
          unfold liftSubWire; simp only [h0, h1, hin, ↓reduceDIte]; rfl
        have hA : (⟨(liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).1, by
            have := (liftSubWire (fun i => ⟨args i, hargs i⟩) 0 w).2
            simp only [callSub_nGates]; omega⟩ :
            Fin (2 + nIn + (C.callSub sub args hargs).nGates)) =
            ⟨args i, by simp only [callSub_nGates]; have := hargs i; omega⟩ := Fin.ext hl
        have hB : (⟨w.1, by omega⟩ : Fin (2 + k + sub.nGates)) = ⟨2 + i.1, by omega⟩ :=
          Fin.ext (by dsimp only [i]; omega)
        rw [hA, hB, wireVal_in, C.wireValN_lt x (args i) (hargs i)]
        exact callSub_wireVal_old C sub args hargs x ⟨args i, hargs i⟩
  | s + 1, hs, w => by
    have hw' := w.2
    let args' : Fin k → Fin (2 + nIn + C.nGates) := fun i => ⟨args i, hargs i⟩
    by_cases hlt : w.1 < 2 + k + s
    · have hsame : (liftSubWire args' (s + 1) w).1 = (liftSubWire args' s ⟨w.1, hlt⟩).1 := by
        unfold liftSubWire; split_ifs <;> rfl
      have hA : (⟨(liftSubWire args' (s + 1) w).1, by
          have := (liftSubWire args' (s + 1) w).2; simp only [callSub_nGates]; omega⟩ :
          Fin (2 + nIn + (C.callSub sub args hargs).nGates)) =
          ⟨(liftSubWire args' s ⟨w.1, hlt⟩).1, by
          have := (liftSubWire args' s ⟨w.1, hlt⟩).2; simp only [callSub_nGates]; omega⟩ :=
        Fin.ext hsame
      rw [hA]
      exact callSub_wireVal_lift C sub args hargs x s (Nat.le_of_succ_le hs) ⟨w.1, hlt⟩
    · have hw : w.1 = 2 + k + s := by omega
      have hl : (liftSubWire args' (s + 1) w).1 = 2 + nIn + (C.nGates + s) := by
        unfold liftSubWire
        have h0 : w.1 ≠ 0 := by omega
        have h1 : w.1 ≠ 1 := by omega
        have hin : ¬ w.1 < 2 + k := by omega
        simp only [h0, h1, hin, ↓reduceDIte]; omega
      let g2 : Fin sub.nGates := ⟨s, hs⟩
      let g' : Fin (C.callSub sub args hargs).nGates := ⟨C.nGates + s, by simp only [callSub_nGates]; omega⟩
      have hA : (⟨(liftSubWire args' (s + 1) w).1, by
          have := (liftSubWire args' (s + 1) w).2; simp only [callSub_nGates]; omega⟩ :
          Fin (2 + nIn + (C.callSub sub args hargs).nGates)) = ⟨2 + nIn + g'.1, by omega⟩ := Fin.ext hl
      have hB : (⟨w.1, by omega⟩ : Fin (2 + k + sub.nGates)) = ⟨2 + k + g2.1, by omega⟩ := Fin.ext hw
      rw [hA, hB, wireVal_gate, wireVal_gate]
      rcases callSub_gates_hi C sub args hargs g2 with ⟨hop, hi1, hi2⟩
      have heq1 : (⟨((C.callSub sub args hargs).gates g').in1.1, by
            have := ((C.callSub sub args hargs).gates g').in1.2; omega⟩ :
            Fin (2 + nIn + (C.callSub sub args hargs).nGates)) =
          ⟨(liftSubWire args' s (sub.gates g2).in1).1, by
            have := (liftSubWire args' s (sub.gates g2).in1).2; simp only [callSub_nGates]; omega⟩ :=
        Fin.ext hi1
      have heq2 : (⟨((C.callSub sub args hargs).gates g').in2.1, by
            have := ((C.callSub sub args hargs).gates g').in2.2; omega⟩ :
            Fin (2 + nIn + (C.callSub sub args hargs).nGates)) =
          ⟨(liftSubWire args' s (sub.gates g2).in2).1, by
            have := (liftSubWire args' s (sub.gates g2).in2).2; simp only [callSub_nGates]; omega⟩ :=
        Fin.ext hi2
      rw [hop, heq1, heq2,
          callSub_wireVal_lift C sub args hargs x s (Nat.le_of_succ_le hs) (sub.gates g2).in1,
          callSub_wireVal_lift C sub args hargs x s (Nat.le_of_succ_le hs) (sub.gates g2).in2]

@[simp] lemma callSub_outputsVal {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut)
    (sub : CheckedDAG k m) (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) :
    (C.callSub sub args hargs).outputsVal x = sub.outputsVal (fun i => C.wireValN x (args i)) := by
  ext o
  exact callSub_wireVal_lift C sub args hargs x sub.nGates le_rfl (sub.outputs o)

private lemma callSub_checks_lt {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut)
    (sub : CheckedDAG k m) (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates)
    (c1 : Fin C.nChecks) :
    (C.callSub sub args hargs).checks ⟨c1.1, by simp only [callSub_nChecks]; have := c1.2; omega⟩ =
      ⟨(C.checks c1).1, by have := (C.checks c1).2; simp only [callSub_nGates]; omega⟩ := by
  dsimp only [callSub]; simp only [c1.2, ↓reduceDIte]

private lemma callSub_checks_hi {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut)
    (sub : CheckedDAG k m) (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates)
    (c2 : Fin sub.nChecks) :
    (C.callSub sub args hargs).checks
        ⟨C.nChecks + c2.1, by simp only [callSub_nChecks]; have := c2.2; omega⟩ =
      liftSubWire (fun i => ⟨args i, hargs i⟩) sub.nGates (sub.checks c2) := by
  dsimp only [callSub]
  have hnot : ¬ (C.nChecks + c2.1 < C.nChecks) := by omega
  simp only [hnot, ↓reduceDIte]
  have hc2 : (⟨C.nChecks + c2.1 - C.nChecks, by omega⟩ : Fin sub.nChecks) = c2 := Fin.ext (by simp)
  rw [hc2]

@[simp] lemma callSub_checksHold {nIn nOut k m : ℕ} (C : CheckedDAG nIn nOut)
    (sub : CheckedDAG k m) (args : Fin k → ℕ) (hargs : ∀ i, args i < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) :
    (C.callSub sub args hargs).checksHold x =
      (C.checksHold x && sub.checksHold (fun i => C.wireValN x (args i))) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, checksHold_iff, checksHold_iff, checksHold_iff]
  constructor
  · intro h
    refine ⟨fun c1 => ?_, fun c2 => ?_⟩
    · have hc := h ⟨c1.1, by simp only [callSub_nChecks]; have hc1 := c1.2; omega⟩
      rw [callSub_checks_lt, callSub_wireVal_old] at hc; exact hc
    · have hc := h ⟨C.nChecks + c2.1, by simp only [callSub_nChecks]; have hc2 := c2.2; omega⟩
      rw [callSub_checks_hi] at hc
      have hlift := callSub_wireVal_lift C sub args hargs x sub.nGates le_rfl (sub.checks c2)
      exact hlift.symm.trans hc
  · rintro ⟨h1, h2⟩ c
    have hc' := c.2
    by_cases hc : c.1 < C.nChecks
    · have hcw : c = ⟨(⟨c.1, hc⟩ : Fin C.nChecks).1, by simp only [callSub_nChecks]; omega⟩ := rfl
      rw [hcw, callSub_checks_lt, callSub_wireVal_old]; exact h1 ⟨c.1, hc⟩
    · let c2 : Fin sub.nChecks := ⟨c.1 - C.nChecks, by simp only [callSub_nChecks] at hc'; omega⟩
      have hcw : c = ⟨C.nChecks + c2.1, by simp only [callSub_nChecks]; have := c2.2; omega⟩ :=
        Fin.ext (by dsimp only [c2]; omega)
      rw [hcw, callSub_checks_hi]
      exact (callSub_wireVal_lift C sub args hargs x sub.nGates le_rfl (sub.checks c2)).trans (h2 c2)

/-! ## 3. Universal Daisy-Chain Degree-3 BTN Compiler (`toDegree3BTN`) -/

def slotWire {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (u : Fin (2 * C.nGates + C.nChecks)) : Fin (2 + nIn + C.nGates) :=
  if hg1 : u.1 < C.nGates then
    let g := C.gates ⟨u.1, hg1⟩
    ⟨g.in1.1, by have h := g.in1.2; dsimp only at h; omega⟩
  else if hg2 : u.1 < 2 * C.nGates then
    let g := C.gates ⟨u.1 - C.nGates, by omega⟩
    ⟨g.in2.1, by have h := g.in2.2; dsimp only at h; omega⟩
  else
    C.checks ⟨u.1 - 2 * C.nGates, by have hu := u.2; omega⟩

private def findPrev {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : Fin (2 + nIn + C.nGates)) : ℕ → Option (Fin (2 * C.nGates + C.nChecks))
  | 0 => none
  | k + 1 =>
    if hk : k < 2 * C.nGates + C.nChecks then
      if C.slotWire ⟨k, hk⟩ = w then some ⟨k, hk⟩ else findPrev C w k
    else findPrev C w k

private lemma findPrev_spec {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : Fin (2 + nIn + C.nGates)) :
    ∀ n u', findPrev C w n = some u' → u'.1 < n ∧ C.slotWire u' = w
  | 0, _, h => by simp [findPrev] at h
  | k + 1, u', h => by
    unfold findPrev at h
    split_ifs at h with hk heq
    · cases h; exact ⟨Nat.lt_succ_self _, heq⟩
    · have ih := findPrev_spec C w k u' h
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    · have ih := findPrev_spec C w k u' h
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

private lemma findPrev_of_exists {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : Fin (2 + nIn + C.nGates)) :
    ∀ n k, k < n → ∀ hk : k < 2 * C.nGates + C.nChecks, C.slotWire ⟨k, hk⟩ = w →
      ∃ u', findPrev C w n = some u' ∧ k ≤ u'.1
  | 0, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | n + 1, k, hlt, hk, heq => by
    unfold findPrev
    by_cases hn : n < 2 * C.nGates + C.nChecks
    · simp only [hn, ↓reduceDIte]
      by_cases hnw : C.slotWire ⟨n, hn⟩ = w
      · simp only [hnw, ↓reduceIte]; exact ⟨⟨n, hn⟩, rfl, Nat.le_of_lt_succ hlt⟩
      · simp only [hnw, ↓reduceIte]
        have hk' : k < n := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h' | rfl
          · exact h'
          · exact absurd heq hnw
        exact findPrev_of_exists C w n k hk' hk heq
    · simp only [hn, ↓reduceDIte]
      have hk' : k < n := by omega
      exact findPrev_of_exists C w n k hk' hk heq

inductive DAGEdge (nIn nGates nChecks : ℕ) where
  | prodConst0
  | prodConst1
  | prodIn (i : Fin nIn)
  | prodGate (g : Fin nGates)
  | useEdge (u : Fin (2 * nGates + nChecks))
  | copyIn (u : Fin (2 * nGates + nChecks))
  | copyOut (u : Fin (2 * nGates + nChecks))
  deriving DecidableEq

private def dagEdgeEquiv (nIn nGates nChecks : ℕ) :
    DAGEdge nIn nGates nChecks ≃
      Unit ⊕ Unit ⊕ Fin nIn ⊕ Fin nGates ⊕
        Fin (2 * nGates + nChecks) ⊕ Fin (2 * nGates + nChecks) ⊕ Fin (2 * nGates + nChecks) where
  toFun
    | .prodConst0 => .inl ()
    | .prodConst1 => .inr (.inl ())
    | .prodIn i => .inr (.inr (.inl i))
    | .prodGate g => .inr (.inr (.inr (.inl g)))
    | .useEdge u => .inr (.inr (.inr (.inr (.inl u))))
    | .copyIn u => .inr (.inr (.inr (.inr (.inr (.inl u)))))
    | .copyOut u => .inr (.inr (.inr (.inr (.inr (.inr u)))))
  invFun
    | .inl () => .prodConst0
    | .inr (.inl ()) => .prodConst1
    | .inr (.inr (.inl i)) => .prodIn i
    | .inr (.inr (.inr (.inl g))) => .prodGate g
    | .inr (.inr (.inr (.inr (.inl u)))) => .useEdge u
    | .inr (.inr (.inr (.inr (.inr (.inl u))))) => .copyIn u
    | .inr (.inr (.inr (.inr (.inr (.inr u))))) => .copyOut u
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟨⟩ | i | g | u | u | u⟩ <;> rfl

instance (nIn nGates nChecks : ℕ) : Fintype (DAGEdge nIn nGates nChecks) :=
  Fintype.ofEquiv _ (dagEdgeEquiv nIn nGates nChecks).symm

inductive DAGCon (nIn nGates nChecks : ℕ) where
  | conConst0
  | conConst1
  | conIn (i : Fin nIn)
  | conGate (g : Fin nGates)
  | conCheck (c : Fin nChecks)
  | conCopy (u : Fin (2 * nGates + nChecks))
  deriving DecidableEq

private def dagConEquiv (nIn nGates nChecks : ℕ) :
    DAGCon nIn nGates nChecks ≃
      Unit ⊕ Unit ⊕ Fin nIn ⊕ Fin nGates ⊕ Fin nChecks ⊕ Fin (2 * nGates + nChecks) where
  toFun
    | .conConst0 => .inl ()
    | .conConst1 => .inr (.inl ())
    | .conIn i => .inr (.inr (.inl i))
    | .conGate g => .inr (.inr (.inr (.inl g)))
    | .conCheck c => .inr (.inr (.inr (.inr (.inl c))))
    | .conCopy u => .inr (.inr (.inr (.inr (.inr u))))
  invFun
    | .inl () => .conConst0
    | .inr (.inl ()) => .conConst1
    | .inr (.inr (.inl i)) => .conIn i
    | .inr (.inr (.inr (.inl g))) => .conGate g
    | .inr (.inr (.inr (.inr (.inl c)))) => .conCheck c
    | .inr (.inr (.inr (.inr (.inr u)))) => .conCopy u
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟨⟩ | i | g | c | u⟩ <;> rfl

instance (nIn nGates nChecks : ℕ) : Fintype (DAGCon nIn nGates nChecks) :=
  Fintype.ofEquiv _ (dagConEquiv nIn nGates nChecks).symm

abbrev DAGVar (W U : ℕ) := Fin W ⊕ Fin U

private def prevNode {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (u : Fin (2 * C.nGates + C.nChecks)) :
    DAGVar (2 + nIn + C.nGates) (2 * C.nGates + C.nChecks) :=
  match findPrev C (C.slotWire u) u.1 with
  | none => .inl (C.slotWire u)
  | some u' => .inr u'

private lemma prevNode_injective {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    Function.Injective (prevNode C) := by
  intro u1 u2 heq
  unfold prevNode at heq
  cases h1 : findPrev C (C.slotWire u1) u1.1 <;> cases h2 : findPrev C (C.slotWire u2) u2.1
  · rw [h1, h2] at heq
    have hw : C.slotWire u1 = C.slotWire u2 := Sum.inl.inj heq
    rcases lt_trichotomy u1.1 u2.1 with hlt | heqN | hgt
    · have hw' : C.slotWire ⟨u1.1, u1.2⟩ = C.slotWire u2 := hw
      obtain ⟨u', hu', _⟩ := findPrev_of_exists C (C.slotWire u2) u2.1 u1.1 hlt u1.2 hw'
      rw [h2] at hu'; cases hu'
    · exact Fin.ext heqN
    · have hw' : C.slotWire ⟨u2.1, u2.2⟩ = C.slotWire u1 := hw.symm
      obtain ⟨u', hu', _⟩ := findPrev_of_exists C (C.slotWire u1) u1.1 u2.1 hgt u2.2 hw'
      rw [h1] at hu'; cases hu'
  · rw [h1, h2] at heq; cases heq
  · rw [h1, h2] at heq; cases heq
  · rw [h1, h2] at heq
    have hu' := Sum.inr.inj heq
    subst hu'
    rename_i u'
    have hs1 := findPrev_spec C (C.slotWire u1) u1.1 u' h1
    have hs2 := findPrev_spec C (C.slotWire u2) u2.1 u' h2
    have hw : C.slotWire u1 = C.slotWire u2 := hs1.2.symm.trans hs2.2
    rcases lt_trichotomy u1.1 u2.1 with hlt | heqN | hgt
    · have hw' : C.slotWire ⟨u1.1, u1.2⟩ = C.slotWire u2 := hw
      obtain ⟨u'', hu'', _⟩ := findPrev_of_exists C (C.slotWire u2) u2.1 u1.1 hlt u1.2 hw'
      rw [h2] at hu''; cases hu''; exact absurd hs1.1 (by omega)
    · exact Fin.ext heqN
    · have hw' : C.slotWire ⟨u2.1, u2.2⟩ = C.slotWire u1 := hw.symm
      obtain ⟨u'', hu'', _⟩ := findPrev_of_exists C (C.slotWire u1) u1.1 u2.1 hgt u2.2 hw'
      rw [h1] at hu''; cases hu''; exact absurd hs2.1 (by omega)

private def dagSrc {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    DAGEdge nIn C.nGates C.nChecks → DAGVar (2 + nIn + C.nGates) (2 * C.nGates + C.nChecks)
  | .prodConst0 => .inl ⟨0, by omega⟩
  | .prodConst1 => .inl ⟨1, by omega⟩
  | .prodIn i => .inl ⟨2 + i.1, by have := i.2; omega⟩
  | .prodGate g => .inl ⟨2 + nIn + g.1, by have := g.2; omega⟩
  | .useEdge u => prevNode C u
  | .copyIn u => prevNode C u
  | .copyOut u => .inr u

private def dagDst {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    DAGEdge nIn C.nGates C.nChecks → DAGCon nIn C.nGates C.nChecks
  | .prodConst0 => .conConst0
  | .prodConst1 => .conConst1
  | .prodIn i => .conIn i
  | .prodGate g => .conGate g
  | .useEdge u =>
    if hg1 : u.1 < C.nGates then .conGate ⟨u.1, hg1⟩
    else if hg2 : u.1 < 2 * C.nGates then .conGate ⟨u.1 - C.nGates, by omega⟩
    else .conCheck ⟨u.1 - 2 * C.nGates, by have := u.2; omega⟩
  | .copyIn u => .conCopy u
  | .copyOut u => .conCopy u

private def prodWireEdge {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : Fin (2 + nIn + C.nGates)) : DAGEdge nIn C.nGates C.nChecks :=
  if h0 : w.1 = 0 then .prodConst0
  else if h1 : w.1 = 1 then .prodConst1
  else if hin : w.1 < 2 + nIn then .prodIn ⟨w.1 - 2, by omega⟩
  else .prodGate ⟨w.1 - (2 + nIn), by have := w.2; omega⟩

private lemma dagSrc_prodWireEdge {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (w : Fin (2 + nIn + C.nGates)) :
    dagSrc C (prodWireEdge C w) = .inl w := by
  have hw := w.2
  unfold prodWireEdge
  split_ifs with h0 h1 hin
  · simp only [dagSrc]; exact congrArg Sum.inl (Fin.ext h0.symm)
  · simp only [dagSrc]; exact congrArg Sum.inl (Fin.ext h1.symm)
  · simp only [dagSrc]; congr 1; exact Fin.ext (by dsimp only; omega)
  · simp only [dagSrc]; congr 1; exact Fin.ext (by dsimp only; omega)

private def varMainEdge {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    (v : DAGVar (2 + nIn + C.nGates) (2 * C.nGates + C.nChecks)) :
    {e : DAGEdge nIn C.nGates C.nChecks // dagSrc C e = v} :=
  match v with
  | .inl w => ⟨prodWireEdge C w, dagSrc_prodWireEdge C w⟩
  | .inr u => ⟨.copyOut u, rfl⟩

/-- **Universal Daisy-Chain Degree-3 BTN Compiler:**
Compiles any `CheckedDAG` into a `BipartiteBTN` with `maxDegree ≤ 3` (local truth-table size `≤ 8`),
exact `edgeCount = 2 + nIn + 7 * nGates + 3 * nChecks`, and exact `#P` partition function. -/
def toDegree3BTN {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) : BipartiteBTN where
  V_var := DAGVar (2 + nIn + C.nGates) (2 * C.nGates + C.nChecks)
  V_con := DAGCon nIn C.nGates C.nChecks
  E := DAGEdge nIn C.nGates C.nChecks
  src := dagSrc C
  dst := dagDst C
  predVar v val :=
    let ref := val (varMainEdge C v)
    ∀ e : {e : DAGEdge nIn C.nGates C.nChecks // dagSrc C e = v}, val e = ref
  predCon v val :=
    match v with
    | .conConst0 => val ⟨.prodConst0, rfl⟩ = false
    | .conConst1 => val ⟨.prodConst1, rfl⟩ = true
    | .conIn _ => True
    | .conGate g =>
      val ⟨.prodGate g, rfl⟩ = (C.gates g).op.eval
        (val ⟨.useEdge ⟨g.1, by have := g.2; omega⟩, by simp [dagDst, g.2]⟩)
        (val ⟨.useEdge ⟨C.nGates + g.1, by have := g.2; omega⟩, by
          simp [dagDst, show ¬ (C.nGates + g.1 < C.nGates) by omega,
            show C.nGates + g.1 < 2 * C.nGates by have := g.2; omega]⟩)
    | .conCheck c =>
      val ⟨.useEdge ⟨2 * C.nGates + c.1, by have := c.2; omega⟩, by
        simp [dagDst, show ¬ (2 * C.nGates + c.1 < C.nGates) by omega,
          show ¬ (2 * C.nGates + c.1 < 2 * C.nGates) by omega]⟩ = true
    | .conCopy u => val ⟨.copyIn u, rfl⟩ = val ⟨.copyOut u, rfl⟩

theorem toDegree3BTN_edgeCount {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    C.toDegree3BTN.edgeCount = 2 + nIn + 7 * C.nGates + 3 * C.nChecks := by
  unfold BipartiteBTN.edgeCount toDegree3BTN
  rw [Fintype.card_congr (dagEdgeEquiv nIn C.nGates C.nChecks)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  ring

private lemma degVar_le_3 {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    ∀ v : C.toDegree3BTN.V_var, C.toDegree3BTN.degVar v ≤ 3 := by
  unfold BipartiteBTN.degVar toDegree3BTN
  dsimp only
  intro v
  let f : {e : DAGEdge nIn C.nGates C.nChecks // dagSrc C e = v} → Fin 3 :=
    fun ⟨e, _⟩ => match e with
      | .useEdge _ => 1
      | .copyIn _ => 2
      | _ => 0
  have hinj : Function.Injective f := by
    rintro ⟨e1, h1⟩ ⟨e2, h2⟩ heq
    apply Subtype.ext; dsimp only
    have hsrc : dagSrc C e1 = dagSrc C e2 := h1.trans h2.symm
    rcases e1 with _ | _ | i1 | g1 | u1 | u1 | u1 <;>
      rcases e2 with _ | _ | i2 | g2 | u2 | u2 | u2 <;>
      dsimp only [f] at heq <;>
      dsimp only [dagSrc] at hsrc
    all_goals
      first
      | exact absurd heq (by decide)
      | rfl
      | (have hu : u1 = u2 := prevNode_injective C hsrc; subst hu; rfl)
      | (simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] at hsrc <;>
         ((try have := i1.2); (try have := i2.2); (try have := g1.2); (try have := g2.2);
          first
          | omega
          | (congr 1; exact Fin.ext (by omega))))
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

private lemma degCon_le_3 {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    ∀ v : C.toDegree3BTN.V_con, C.toDegree3BTN.degCon v ≤ 3 := by
  unfold BipartiteBTN.degCon toDegree3BTN
  dsimp only
  intro v
  let f : {e : DAGEdge nIn C.nGates C.nChecks // dagDst C e = v} → Fin 3 :=
    fun ⟨e, _⟩ => match e with
      | .copyOut _ => 1
      | .useEdge u => if u.1 < C.nGates then 1 else 2
      | _ => 0
  have hinj : Function.Injective f := by
    rintro ⟨e1, h1⟩ ⟨e2, h2⟩ heq
    apply Subtype.ext; dsimp only
    have hdst : dagDst C e1 = dagDst C e2 := h1.trans h2.symm
    rcases e1 with _ | _ | i1 | g1 | u1 | u1 | u1 <;>
      rcases e2 with _ | _ | i2 | g2 | u2 | u2 | u2 <;>
      dsimp only [f] at heq <;>
      dsimp only [dagDst] at hdst <;>
      first
      | exact absurd heq (by decide)
      | rfl
      | (simp only [DAGCon.conIn.injEq, DAGCon.conGate.injEq, DAGCon.conCopy.injEq, reduceCtorEq] at hdst <;>
         (subst hdst; rfl))
      | (split_ifs at hdst heq <;>
         first
         | exact absurd heq (by decide)
         | (simp only [DAGCon.conGate.injEq, DAGCon.conCheck.injEq, Fin.ext_iff] at hdst;
            congr 1; exact Fin.ext (by omega)))
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem toDegree3BTN_maxDegree {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    C.toDegree3BTN.maxDegree ≤ 3 := by
  unfold BipartiteBTN.maxDegree
  rw [max_le_iff]
  exact ⟨Finset.sup_le fun v _ => degVar_le_3 C v, Finset.sup_le fun v _ => degCon_le_3 C v⟩

theorem toDegree3BTN_table_le_8 {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    2 ^ C.toDegree3BTN.maxDegree ≤ 8 := by
  calc
    2 ^ C.toDegree3BTN.maxDegree ≤ 2 ^ 3 :=
      Nat.pow_le_pow_right (by norm_num) (toDegree3BTN_maxDegree C)
    _ = 8 := by norm_num

private def edgeWire {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    DAGEdge nIn C.nGates C.nChecks → Fin (2 + nIn + C.nGates)
  | .prodConst0 => ⟨0, by omega⟩
  | .prodConst1 => ⟨1, by omega⟩
  | .prodIn i => ⟨2 + i.1, by have := i.2; omega⟩
  | .prodGate g => ⟨2 + nIn + g.1, by have := g.2; omega⟩
  | .useEdge u => C.slotWire u
  | .copyIn u => C.slotWire u
  | .copyOut u => C.slotWire u

private lemma prevNode_edgeWire {nIn nOut : ℕ} (C : CheckedDAG nIn nOut)
    {e : DAGEdge nIn C.nGates C.nChecks}
    {v : DAGVar (2 + nIn + C.nGates) (2 * C.nGates + C.nChecks)}
    (h : dagSrc C e = v) :
    edgeWire C e = Sum.elim id C.slotWire v := by
  rcases e with _ | _ | i | g | u | u | u
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · simp only [dagSrc, prevNode] at h
    cases hfp : findPrev C (C.slotWire u) u.1 with
    | none => rw [hfp] at h; cases h; rfl
    | some u' =>
      rw [hfp] at h; cases h
      exact (findPrev_spec C (C.slotWire u) u.1 u' hfp).2.symm
  · simp only [dagSrc, prevNode] at h
    cases hfp : findPrev C (C.slotWire u) u.1 with
    | none => rw [hfp] at h; cases h; rfl
    | some u' =>
      rw [hfp] at h; cases h
      exact (findPrev_spec C (C.slotWire u) u.1 u' hfp).2.symm
  · cases h; rfl

private lemma gate_in2_val_eq {nIn nGates : ℕ} (gates : (g : Fin nGates) → GateNode (2 + nIn + g.1))
    {a b : Fin nGates} (h : a = b) : (gates a).in2.1 = (gates b).in2.1 := by
  subst h; rfl

theorem toDegree3BTN_Z {nIn nOut : ℕ} (C : CheckedDAG nIn nOut) :
    C.toDegree3BTN.Z = Nat.card {x : Fin nIn → Bool // C.checksHold x = true} := by
  rw [BipartiteBTN.Z_eq_card_valid]
  refine Nat.card_congr ?_
  have σ_var_eq : ∀ (σ : DAGEdge nIn C.nGates C.nChecks → Bool),
      (∀ v, C.toDegree3BTN.predVar v (fun e => σ e.1)) →
      ∀ (e1 e2 : DAGEdge nIn C.nGates C.nChecks), dagSrc C e1 = dagSrc C e2 → σ e1 = σ e2 := by
    intro σ hvar e1 e2 heq
    have h1 := hvar (dagSrc C e1) ⟨e1, rfl⟩
    have h2 := hvar (dagSrc C e1) ⟨e2, heq.symm⟩
    exact h1.trans h2.symm
  have σ_u_eq : ∀ (σ : DAGEdge nIn C.nGates C.nChecks → Bool),
      (∀ v, C.toDegree3BTN.predVar v (fun e => σ e.1)) →
      (∀ v, C.toDegree3BTN.predCon v (fun e => σ e.1)) →
      ∀ k : ℕ, ∀ hk : k < 2 * C.nGates + C.nChecks,
        let u : Fin (2 * C.nGates + C.nChecks) := ⟨k, hk⟩
        σ (.useEdge u) = σ (prodWireEdge C (C.slotWire u)) ∧
        σ (.copyOut u) = σ (prodWireEdge C (C.slotWire u)) := by
    intro σ hvar hcon k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let u : Fin (2 * C.nGates + C.nChecks) := ⟨k, hk⟩
      have hcopy : σ (.copyIn u) = σ (.copyOut u) := hcon (.conCopy u)
      have huse_copy : σ (.useEdge u) = σ (.copyIn u) := σ_var_eq σ hvar _ _ rfl
      cases hfp : findPrev C (C.slotWire u) u.1 with
      | none =>
        have hs1 : dagSrc C (.useEdge u) = dagSrc C (prodWireEdge C (C.slotWire u)) := by
          simp only [dagSrc, prevNode, hfp]
          exact (dagSrc_prodWireEdge C (C.slotWire u)).symm
        have hu1 := σ_var_eq σ hvar _ _ hs1
        exact ⟨hu1, hcopy.symm.trans (huse_copy.symm.trans hu1)⟩
      | some u' =>
        have hspec := findPrev_spec C (C.slotWire u) u.1 u' hfp
        have hs1 : dagSrc C (.useEdge u) = dagSrc C (.copyOut u') := by
          simp only [dagSrc, prevNode, hfp]
        have hu' := (ih u'.1 hspec.1 u'.2).2
        rw [hspec.2] at hu'
        have hu1 := (σ_var_eq σ hvar _ _ hs1).trans hu'
        exact ⟨hu1, hcopy.symm.trans (huse_copy.symm.trans hu1)⟩
  have σ_wire_eq : ∀ (σ : DAGEdge nIn C.nGates C.nChecks → Bool),
      (∀ v, C.toDegree3BTN.predVar v (fun e => σ e.1)) →
      (∀ v, C.toDegree3BTN.predCon v (fun e => σ e.1)) →
      ∀ (s : ℕ) (hs : s ≤ C.nGates) (w : Fin (2 + nIn + s)),
        σ (prodWireEdge C ⟨w.1, by have := w.2; omega⟩) =
          C.wireVal (fun i => σ (.prodIn i)) ⟨w.1, by have := w.2; omega⟩ := by
    intro σ hvar hcon s
    induction s with
    | zero =>
      intro _ w
      have hw' := w.2
      by_cases h0 : w.1 = 0
      · have hw : (⟨w.1, by omega⟩ : Fin (2 + nIn + C.nGates)) = ⟨0, by omega⟩ := Fin.ext h0
        rw [hw, wireVal_const0]
        have hp : prodWireEdge C ⟨0, by omega⟩ = .prodConst0 := by simp [prodWireEdge]
        rw [hp]; exact hcon .conConst0
      · by_cases h1 : w.1 = 1
        · have hw : (⟨w.1, by omega⟩ : Fin (2 + nIn + C.nGates)) = ⟨1, by omega⟩ := Fin.ext h1
          rw [hw, wireVal_const1]
          have hp : prodWireEdge C ⟨1, by omega⟩ = .prodConst1 := by simp [prodWireEdge]
          rw [hp]; exact hcon .conConst1
        · let i : Fin nIn := ⟨w.1 - 2, by omega⟩
          have hw : (⟨w.1, by omega⟩ : Fin (2 + nIn + C.nGates)) = ⟨2 + i.1, by omega⟩ :=
            Fin.ext (by dsimp only [i]; omega)
          have hp : prodWireEdge C ⟨2 + i.1, by omega⟩ = .prodIn i := by
            unfold prodWireEdge
            have h0' : 2 + i.1 ≠ 0 := by omega
            have h1' : 2 + i.1 ≠ 1 := by omega
            have hin : 2 + i.1 < 2 + nIn := by have := i.2; omega
            simp only [h0', h1', hin, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          rw [hw, hp, wireVal_in]
    | succ s ih =>
      intro hs w
      have hw' := w.2
      by_cases hlt : w.1 < 2 + nIn + s
      · exact ih (Nat.le_of_succ_le hs) ⟨w.1, hlt⟩
      · have hw : w.1 = 2 + nIn + s := by omega
        let g : Fin C.nGates := ⟨s, hs⟩
        have hw'' : (⟨w.1, by omega⟩ : Fin (2 + nIn + C.nGates)) = ⟨2 + nIn + g.1, by omega⟩ :=
          Fin.ext hw
        have hpg : prodWireEdge C ⟨2 + nIn + g.1, by omega⟩ = .prodGate g := by
          unfold prodWireEdge
          have h0' : 2 + nIn + g.1 ≠ 0 := by omega
          have h1' : 2 + nIn + g.1 ≠ 1 := by omega
          have hin : ¬ (2 + nIn + g.1 < 2 + nIn) := by omega
          simp only [h0', h1', hin, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp)
        rw [hw'', hpg, wireVal_gate]
        have hg := hcon (.conGate g)
        dsimp only [toDegree3BTN] at hg
        have hu1 := (σ_u_eq σ hvar hcon g.1 (by omega)).1
        have hu2 := (σ_u_eq σ hvar hcon (C.nGates + g.1) (by omega)).1
        have hsw1 : C.slotWire ⟨g.1, by omega⟩ =
            ⟨(C.gates g).in1.1, by have := (C.gates g).in1.2; omega⟩ := by
          unfold slotWire; simp only [g.2, ↓reduceDIte]
        have hsw2 : C.slotWire ⟨C.nGates + g.1, by omega⟩ =
            ⟨(C.gates g).in2.1, by have := (C.gates g).in2.2; omega⟩ := by
          unfold slotWire
          have hnot1 : ¬ C.nGates + g.1 < C.nGates := by omega
          have hlt2 : C.nGates + g.1 < 2 * C.nGates := by omega
          simp only [hnot1, hlt2, ↓reduceDIte]
          exact Fin.ext (gate_in2_val_eq C.gates (Fin.ext (by simp)))
        rw [hsw1] at hu1; rw [hsw2] at hu2
        have ih1 := ih (Nat.le_of_succ_le hs) (C.gates g).in1
        have ih2 := ih (Nat.le_of_succ_le hs) (C.gates g).in2
        rw [hg, hu1, hu2, ih1, ih2]
  refine
    { toFun := fun ⟨σ, hvar, hcon⟩ =>
        ⟨fun i => σ (.prodIn i), by
          rw [checksHold_iff]
          intro c
          have hc := hcon (.conCheck c)
          have hu := (σ_u_eq σ hvar hcon (2 * C.nGates + c.1) (by have := c.2; omega)).1
          have hsw : C.slotWire ⟨2 * C.nGates + c.1, by have := c.2; omega⟩ = C.checks c := by
            unfold slotWire
            have h1 : ¬ 2 * C.nGates + c.1 < C.nGates := by omega
            have h2 : ¬ 2 * C.nGates + c.1 < 2 * C.nGates := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          rw [hsw] at hu
          have hw := σ_wire_eq σ hvar hcon C.nGates le_rfl (C.checks c)
          exact (hw.symm.trans hu.symm).trans hc⟩
      invFun := fun ⟨x, hx⟩ =>
        ⟨fun e => C.wireVal x (edgeWire C e),
          by
            intro v e
            dsimp only [toDegree3BTN]
            have he1 := prevNode_edgeWire C e.2
            have he2 := prevNode_edgeWire C (varMainEdge C v).2
            rw [he1, he2],
          by
            intro v
            cases v with
            | conConst0 => exact wireVal_const0 C x
            | conConst1 => exact wireVal_const1 C x
            | conIn _ => trivial
            | conGate g =>
              change C.wireVal x ⟨2 + nIn + g.1, by have := g.2; omega⟩ =
                (C.gates g).op.eval (C.wireVal x (C.slotWire ⟨g.1, by have := g.2; omega⟩))
                  (C.wireVal x (C.slotWire ⟨C.nGates + g.1, by have := g.2; omega⟩))
              have hs1 : C.slotWire ⟨g.1, by have := g.2; omega⟩ =
                  ⟨(C.gates g).in1.1, by have := (C.gates g).in1.2; omega⟩ := by
                unfold slotWire; simp only [g.2, ↓reduceDIte]
              have hs2 : C.slotWire ⟨C.nGates + g.1, by have := g.2; omega⟩ =
                  ⟨(C.gates g).in2.1, by have := (C.gates g).in2.2; omega⟩ := by
                unfold slotWire
                have hnot1 : ¬ C.nGates + g.1 < C.nGates := by omega
                have hlt2 : C.nGates + g.1 < 2 * C.nGates := by have := g.2; omega
                simp only [hnot1, hlt2, ↓reduceDIte]
                exact Fin.ext (gate_in2_val_eq C.gates (Fin.ext (by simp)))
              rw [hs1, hs2]
              exact wireVal_gate C x g
            | conCheck c =>
              change C.wireVal x (C.slotWire ⟨2 * C.nGates + c.1, by have := c.2; omega⟩) = true
              have hsw : C.slotWire ⟨2 * C.nGates + c.1, by have := c.2; omega⟩ = C.checks c := by
                unfold slotWire
                have h1 : ¬ 2 * C.nGates + c.1 < C.nGates := by omega
                have h2 : ¬ 2 * C.nGates + c.1 < 2 * C.nGates := by omega
                simp only [h1, h2, ↓reduceDIte]
                congr 1; exact Fin.ext (by simp)
              rw [hsw]
              exact (checksHold_iff C x).mp hx c
            | conCopy _ => rfl⟩
      left_inv := fun ⟨σ, hvar, hcon⟩ => by
        apply Subtype.ext
        ext e
        have hwire : ∀ w : Fin (2 + nIn + C.nGates),
            C.wireVal (fun i => σ (.prodIn i)) w = σ (prodWireEdge C w) :=
          fun w => (σ_wire_eq σ hvar hcon C.nGates le_rfl w).symm
        change C.wireVal (fun i => σ (.prodIn i)) (edgeWire C e) = σ e
        rw [hwire]
        rcases e with _ | _ | i | g | u | u | u
        · simp [edgeWire, prodWireEdge]
        · simp [edgeWire, prodWireEdge]
        · have hp : prodWireEdge C (edgeWire C (.prodIn i)) = .prodIn i := by
            unfold edgeWire prodWireEdge
            have h0 : 2 + i.1 ≠ 0 := by omega
            have h1 : 2 + i.1 ≠ 1 := by omega
            have hin : 2 + i.1 < 2 + nIn := by have := i.2; omega
            simp only [h0, h1, hin, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          rw [hp]
        · have hp : prodWireEdge C (edgeWire C (.prodGate g)) = .prodGate g := by
            unfold edgeWire prodWireEdge
            have h0 : 2 + nIn + g.1 ≠ 0 := by omega
            have h1 : 2 + nIn + g.1 ≠ 1 := by omega
            have hin : ¬ (2 + nIn + g.1 < 2 + nIn) := by omega
            simp only [h0, h1, hin, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          rw [hp]
        · exact (σ_u_eq σ hvar hcon u.1 u.2).1.symm
        · have huse_copy : σ (.useEdge u) = σ (.copyIn u) := σ_var_eq σ hvar _ _ rfl
          exact (σ_u_eq σ hvar hcon u.1 u.2).1.symm.trans huse_copy
        · exact (σ_u_eq σ hvar hcon u.1 u.2).2.symm
      right_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext
        ext i
        exact wireVal_in C x i }

end CheckedDAG

/-! ## 4. Verified Gate-Level Arithmetic & Comparison Library -/

section GateArithmetic

open CheckedDAG

/-- Constant `w`-bit vector (`0` gates, `0` checks). -/
def constBitsDAG (w n : ℕ) : CheckedDAG 0 w :=
  (emptyDAG 0).withOutputs (fun i => (n.testBit i.1).toNat)
    (fun i => by simp only [emptyDAG_nGates]; cases n.testBit i.1 <;> decide)

@[simp] lemma constBitsDAG_nGates (w n : ℕ) : (constBitsDAG w n).nGates = 0 := rfl
@[simp] lemma constBitsDAG_nChecks (w n : ℕ) : (constBitsDAG w n).nChecks = 0 := rfl
@[simp] lemma constBitsDAG_checksHold (w n : ℕ) (x : Fin 0 → Bool) :
    (constBitsDAG w n).checksHold x = true := rfl

@[simp] lemma constBitsDAG_outputsVal (w n : ℕ) (x : Fin 0 → Bool) :
    bitVecVal ((constBitsDAG w n).outputsVal x) = n % 2 ^ w := by
  have heq : (constBitsDAG w n).outputsVal x = ofNatBits w n := by
    ext i
    unfold constBitsDAG
    rw [withOutputs_outputsVal, wireValN_constBool]
    rfl
  rw [heq]
  exact bitVecVal_ofNatBits_mod

/-- `1`-bit `NOT` (`1` gate via `xorG` with constant rail `1`). -/
def notDAG : CheckedDAG 1 1 :=
  (emptyDAG 1).callSub (primGate .xorG) (fun | 0 => 2 | 1 => 1)
    (fun j => by fin_cases j <;> simp only [emptyDAG_nGates] <;> omega)

@[simp] lemma notDAG_nGates : notDAG.nGates = 1 := rfl
@[simp] lemma notDAG_nChecks : notDAG.nChecks = 0 := rfl
@[simp] lemma notDAG_checksHold (x : Fin 1 → Bool) : notDAG.checksHold x = true := by
  unfold notDAG; rw [callSub_checksHold, emptyDAG_checksHold, primGate_checksHold]; rfl

@[simp] lemma notDAG_outputsVal (x : Fin 1 → Bool) :
    notDAG.outputsVal x 0 = !(x 0) := by
  unfold notDAG
  rw [callSub_outputsVal, primGate_outputsVal]
  simp only [GateOp.eval, wireValN_const1, Bool.xor_true]
  rw [wireValN_eq_in _ x 2 0 rfl]

/-- Bitwise `NOT` over `w` bits (`w` gates). -/
def notVecDAG : (w : ℕ) → CheckedDAG w w
  | 0 => emptyDAG 0
  | w + 1 =>
    let C1 := (emptyDAG (w + 1)).callSub (notVecDAG w) (fun i => 2 + i.1)
      (fun i => by simp only [emptyDAG_nGates]; have := i.2; omega)
    let C2 := C1.callSub notDAG (fun _ => 2 + w)
      (fun _ => by omega)
    C2.withOutputs
      (fun i => if hi : i.1 < w then C1.outIdx ⟨i.1, hi⟩ else C2.outIdx 0)
      (fun i => by
        split_ifs with hi
        · exact Nat.lt_of_lt_of_le (C1.outIdx_lt ⟨i.1, hi⟩) (by simp only [C2, callSub_nGates]; omega)
        · exact C2.outIdx_lt 0)

@[simp] lemma notVecDAG_nGates (w : ℕ) : (notVecDAG w).nGates = w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold notVecDAG
    simp only [withOutputs_nGates, callSub_nGates, emptyDAG_nGates, notDAG_nGates, ih, zero_add]

@[simp] lemma notVecDAG_nChecks (w : ℕ) : (notVecDAG w).nChecks = 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold notVecDAG
    simp only [withOutputs_nChecks, callSub_nChecks, emptyDAG_nChecks, notDAG_nChecks, ih, add_zero]

@[simp] lemma notVecDAG_checksHold (w : ℕ) (x : Fin w → Bool) :
    (notVecDAG w).checksHold x = true := by
  induction w with
  | zero => simp [notVecDAG]
  | succ w ih =>
    unfold notVecDAG
    simp only [withOutputs_checksHold, callSub_checksHold, emptyDAG_checksHold, notDAG_checksHold,
      ih, Bool.and_self]

lemma notVecDAG_outputsVal (w : ℕ) (x : Fin w → Bool) (i : Fin w) :
    (notVecDAG w).outputsVal x i = !(x i) := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    have hi' := i.2
    unfold notVecDAG
    rw [withOutputs_outputsVal]
    by_cases hi : i.1 < w
    · simp only [hi, ↓reduceDIte]
      rw [callSub_wireValN_of (outIdx_lt _ _), wireValN_out, callSub_outputsVal, ih]
      simp only [wireValN_in]
    · simp only [hi, ↓reduceDIte]
      rw [wireValN_out, callSub_outputsVal, notDAG_outputsVal,
          callSub_wireValN_of (by omega)]
      have hil : i = ⟨w, by omega⟩ := Fin.ext (show i.1 = w by omega)
      rw [wireValN_eq_in _ x (2 + w) ⟨w, by omega⟩ rfl, hil]

lemma notVecDAG_bitVecVal (w : ℕ) (x : Fin w → Bool) :
    bitVecVal ((notVecDAG w).outputsVal x) = 2 ^ w - 1 - bitVecVal x := by
  induction w with
  | zero => simp [bitVecVal]
  | succ w ih =>
    rw [bitVecVal_succ_top, bitVecVal_succ_top (b := x)]
    have hlo : (fun i : Fin w => (notVecDAG (w + 1)).outputsVal x i.castSucc) =
        (notVecDAG w).outputsVal (fun i : Fin w => x i.castSucc) := by
      ext i; simp [notVecDAG_outputsVal]
    rw [hlo, notVecDAG_outputsVal]
    have hxlo : bitVecVal (fun i : Fin w => x i.castSucc) < 2 ^ w := bitVecVal_lt _
    have ih' := ih (fun i : Fin w => x i.castSucc)
    have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by ring
    cases hb : x (Fin.last w)
    · simp only [Bool.not_false, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, add_zero]
      omega
    · simp only [Bool.not_true, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero]
      omega

/-- 1-bit Full Adder: inputs `(a, b, cin)` → outputs `(sum, cout)` in `5` gates. -/
def fullAdderDAG : CheckedDAG 3 2 where
  nGates := 5
  gates
    | 0 => ⟨.xorG, ⟨2, by omega⟩, ⟨3, by omega⟩⟩
    | 1 => ⟨.xorG, ⟨5, by omega⟩, ⟨4, by omega⟩⟩
    | 2 => ⟨.andG, ⟨2, by omega⟩, ⟨3, by omega⟩⟩
    | 3 => ⟨.andG, ⟨5, by omega⟩, ⟨4, by omega⟩⟩
    | 4 => ⟨.orG, ⟨7, by omega⟩, ⟨8, by omega⟩⟩
  nChecks := 0
  checks := fun c => Fin.elim0 c
  outputs
    | 0 => ⟨6, by omega⟩
    | 1 => ⟨9, by omega⟩

@[simp] lemma fullAdderDAG_nGates : fullAdderDAG.nGates = 5 := rfl
@[simp] lemma fullAdderDAG_nChecks : fullAdderDAG.nChecks = 0 := rfl
@[simp] lemma fullAdderDAG_checksHold (x : Fin 3 → Bool) : fullAdderDAG.checksHold x = true := by
  rw [checksHold_iff]; intro c; exact Fin.elim0 c

lemma fullAdderDAG_spec (x : Fin 3 → Bool) :
    (fullAdderDAG.outputsVal x 0).toNat + 2 * (fullAdderDAG.outputsVal x 1).toNat =
      (x 0).toNat + (x 1).toNat + (x 2).toNat := by
  have hx0 : fullAdderDAG.wireValN x 2 = x 0 := wireValN_eq_in _ x 2 0 rfl
  have hx1 : fullAdderDAG.wireValN x 3 = x 1 := wireValN_eq_in _ x 3 1 rfl
  have hx2 : fullAdderDAG.wireValN x 4 = x 2 := wireValN_eq_in _ x 4 2 rfl
  have hg0 : fullAdderDAG.wireValN x 5 = Bool.xor (x 0) (x 1) := by
    have h := wireValN_gate fullAdderDAG x ⟨0, by decide⟩
    exact h.trans (by change GateOp.xorG.eval (fullAdderDAG.wireValN x 2) (fullAdderDAG.wireValN x 3) = _; rw [hx0, hx1]; rfl)
  have hg1 : fullAdderDAG.outputsVal x 0 = Bool.xor (Bool.xor (x 0) (x 1)) (x 2) := by
    change fullAdderDAG.wireValN x (2 + 3 + 1) = _
    rw [wireValN_gate fullAdderDAG x ⟨1, by decide⟩]
    change GateOp.xorG.eval (fullAdderDAG.wireValN x 5) (fullAdderDAG.wireValN x 4) = _
    rw [hg0, hx2]; rfl
  have hg2 : fullAdderDAG.wireValN x 7 = (x 0 && x 1) := by
    have h := wireValN_gate fullAdderDAG x ⟨2, by decide⟩
    exact h.trans (by change GateOp.andG.eval (fullAdderDAG.wireValN x 2) (fullAdderDAG.wireValN x 3) = _; rw [hx0, hx1]; rfl)
  have hg3 : fullAdderDAG.wireValN x 8 = (Bool.xor (x 0) (x 1) && x 2) := by
    have h := wireValN_gate fullAdderDAG x ⟨3, by decide⟩
    exact h.trans (by change GateOp.andG.eval (fullAdderDAG.wireValN x 5) (fullAdderDAG.wireValN x 4) = _; rw [hg0, hx2]; rfl)
  have hg4 : fullAdderDAG.outputsVal x 1 = ((x 0 && x 1) || (Bool.xor (x 0) (x 1) && x 2)) := by
    change fullAdderDAG.wireValN x (2 + 3 + 4) = _
    rw [wireValN_gate fullAdderDAG x ⟨4, by decide⟩]
    change GateOp.orG.eval (fullAdderDAG.wireValN x 7) (fullAdderDAG.wireValN x 8) = _
    rw [hg2, hg3]; rfl
  rw [hg1, hg4]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- `w`-bit ripple-carry adder with carry-in and carry-out (`5 * w` gates).
Input `[a : w | b : w | cin : 1]` → output `[sum : w | cout : 1]`. -/
def rippleAddCarryDAG : (w : ℕ) → CheckedDAG (w + w + 1) (w + 1)
  | 0 => (emptyDAG 1).withOutputs (fun _ => 2) (fun _ => by simp only [emptyDAG_nGates]; omega)
  | w + 1 =>
    let C0 := emptyDAG ((w + 1) + (w + 1) + 1)
    let C1 := C0.callSub (rippleAddCarryDAG w)
      (fun i =>
        if i.1 < w then 2 + i.1
        else if i.1 < w + w then 2 + (w + 1) + (i.1 - w)
        else 2 + (w + 1) + (w + 1))
      (fun i => by
        simp only [C0, emptyDAG_nGates]
        have hi := i.2
        split_ifs <;> omega)
    let C2 := C1.callSub fullAdderDAG
      (fun | 0 => 2 + w | 1 => 2 + (w + 1) + w | 2 => C1.outIdx ⟨w, by omega⟩)
      (fun j => by
        fin_cases j
        · simp only [C1, C0, callSub_nGates, emptyDAG_nGates]; omega
        · simp only [C1, C0, callSub_nGates, emptyDAG_nGates]; omega
        · exact C1.outIdx_lt ⟨w, by omega⟩)
    C2.withOutputs
      (fun o =>
        if ho : o.1 < w then C1.outIdx ⟨o.1, by omega⟩
        else if o.1 = w then C2.outIdx 0
        else C2.outIdx 1)
      (fun o => by
        split_ifs with h1 h2
        · exact Nat.lt_of_lt_of_le (C1.outIdx_lt ⟨o.1, by omega⟩) (by simp only [C2, callSub_nGates]; omega)
        · exact C2.outIdx_lt 0
        · exact C2.outIdx_lt 1)

@[simp] lemma rippleAddCarryDAG_nGates (w : ℕ) : (rippleAddCarryDAG w).nGates = 5 * w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold rippleAddCarryDAG
    simp only [withOutputs_nGates, callSub_nGates, emptyDAG_nGates, fullAdderDAG_nGates, ih]
    ring

@[simp] lemma rippleAddCarryDAG_nChecks (w : ℕ) : (rippleAddCarryDAG w).nChecks = 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold rippleAddCarryDAG
    simp only [withOutputs_nChecks, callSub_nChecks, emptyDAG_nChecks, fullAdderDAG_nChecks,
      ih, add_zero]

@[simp] lemma rippleAddCarryDAG_checksHold (w : ℕ) (x : Fin (w + w + 1) → Bool) :
    (rippleAddCarryDAG w).checksHold x = true := by
  induction w with
  | zero =>
    unfold rippleAddCarryDAG
    rw [withOutputs_checksHold, emptyDAG_checksHold]
  | succ w ih =>
    unfold rippleAddCarryDAG
    simp only [withOutputs_checksHold, callSub_checksHold, emptyDAG_checksHold,
      fullAdderDAG_checksHold, ih, Bool.and_self]

theorem rippleAddCarryDAG_spec (w : ℕ) (a b : Fin w → Bool) (cin : Bool) :
    let x : Fin (w + w + 1) → Bool := fun i =>
      if h1 : i.1 < w then a ⟨i.1, h1⟩ else if h2 : i.1 < w + w then b ⟨i.1 - w, by omega⟩ else cin
    let out := (rippleAddCarryDAG w).outputsVal x
    bitVecVal (fun i : Fin w => out ⟨i.1, by omega⟩) + 2 ^ w * (out ⟨w, by omega⟩).toNat =
      bitVecVal a + bitVecVal b + cin.toNat := by
  induction w generalizing cin with
  | zero =>
    intro x out
    have h0 : out 0 = cin := by
      dsimp only [out, rippleAddCarryDAG]
      rw [withOutputs_outputsVal]
      exact wireValN_eq_in _ x 2 0 rfl
    simp [bitVecVal, h0]
  | succ w ih =>
    intro x out
    let aLo : Fin w → Bool := fun i => a i.castSucc
    let bLo : Fin w → Bool := fun i => b i.castSucc
    let xLo : Fin (w + w + 1) → Bool := fun i =>
      if h1 : i.1 < w then aLo ⟨i.1, h1⟩ else if h2 : i.1 < w + w then bLo ⟨i.1 - w, by omega⟩ else cin
    let yLo := (rippleAddCarryDAG w).outputsVal xLo
    let cMid := yLo ⟨w, by omega⟩
    let faIn : Fin 3 → Bool := fun | 0 => a (Fin.last w) | 1 => b (Fin.last w) | 2 => cMid
    have hfa := fullAdderDAG_spec faIn
    have hih := ih aLo bLo cin
    dsimp only [xLo] at hih
    have harg1 : (fun i : Fin (w + w + 1) =>
        (emptyDAG ((w + 1) + (w + 1) + 1)).wireValN x
          (if i.1 < w then 2 + i.1 else if i.1 < w + w then 2 + (w + 1) + (i.1 - w) else 2 + (w + 1) + (w + 1))) =
        xLo := by
      ext i
      have hi' := i.2
      dsimp only [xLo, aLo, bLo]
      split_ifs with h1 h2
      · rw [wireValN_eq_in _ x (2 + i.1) ⟨i.1, by omega⟩ rfl]
        dsimp only [x]
        have hlt : i.1 < w + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        rfl
      · rw [wireValN_eq_in _ x (2 + (w + 1) + (i.1 - w)) ⟨w + 1 + (i.1 - w), by omega⟩ (by dsimp only; omega)]
        dsimp only [x]
        have hn1 : ¬ (w + 1 + (i.1 - w) < w + 1) := by omega
        have hn2 : w + 1 + (i.1 - w) < w + 1 + (w + 1) := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp)
      · rw [wireValN_eq_in _ x (2 + (w + 1) + (w + 1)) ⟨w + 1 + (w + 1), by omega⟩ (by dsimp only; omega)]
        dsimp only [x]
        have hn1 : ¬ (w + 1 + (w + 1) < w + 1) := by omega
        have hn2 : ¬ (w + 1 + (w + 1) < w + 1 + (w + 1)) := by omega
        simp only [hn1, hn2, ↓reduceDIte]
    have harg2 : ∀ (C1 : CheckedDAG ((w + 1) + (w + 1) + 1) (w + 1)),
        (hC1 : C1 = (emptyDAG ((w + 1) + (w + 1) + 1)).callSub (rippleAddCarryDAG w)
          (fun i => if i.1 < w then 2 + i.1 else if i.1 < w + w then 2 + (w + 1) + (i.1 - w) else 2 + (w + 1) + (w + 1))
          (fun i => by simp only [emptyDAG_nGates]; have hi := i.2; split_ifs <;> omega)) →
        (fun j : Fin 3 => C1.wireValN x ((fun | 0 => 2 + w | 1 => 2 + (w + 1) + w | 2 => C1.outIdx ⟨w, by omega⟩) j)) = faIn := by
      intro C1 hC1
      subst hC1
      ext j
      fin_cases j
      · change _ = a (Fin.last w)
        rw [wireValN_eq_in _ x (2 + w) ⟨w, by omega⟩ rfl]; simp [x, Fin.last]
      · change _ = b (Fin.last w)
        rw [wireValN_eq_in _ x (2 + (w + 1) + w) ⟨w + 1 + w, by omega⟩ (by dsimp only; omega)]
        dsimp only [x]
        have hn1 : ¬ (w + 1 + w < w + 1) := by omega
        have hn2 : w + 1 + w < w + 1 + (w + 1) := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp [Fin.last])
      · change ((emptyDAG _).callSub (rippleAddCarryDAG w) _ _).wireValN x _ = cMid
        rw [wireValN_out, callSub_outputsVal, harg1]
    have hlo : ∀ i : Fin w, out ⟨i.1, by omega⟩ = yLo ⟨i.1, by omega⟩ := by
      intro i
      dsimp only [out, rippleAddCarryDAG]
      rw [withOutputs_outputsVal]
      simp only [i.2, ↓reduceDIte]
      rw [callSub_wireValN_of (outIdx_lt _ _), wireValN_out, callSub_outputsVal, harg1]
    have htop0 : out ⟨w, by omega⟩ = fullAdderDAG.outputsVal faIn 0 := by
      dsimp only [out, rippleAddCarryDAG]
      rw [withOutputs_outputsVal]
      have h1 : ¬ w < w := lt_irrefl _
      simp only [h1, ↓reduceIte, ↓reduceDIte]
      rw [wireValN_out, callSub_outputsVal]
      congr 1; exact harg2 _ rfl
    have htop1 : out ⟨w + 1, by omega⟩ = fullAdderDAG.outputsVal faIn 1 := by
      dsimp only [out, rippleAddCarryDAG]
      rw [withOutputs_outputsVal]
      have h1 : ¬ w + 1 < w := by omega
      have h2 : ¬ w + 1 = w := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      rw [wireValN_out, callSub_outputsVal]
      congr 1; exact harg2 _ rfl
    rw [bitVecVal_succ_top (fun i : Fin (w + 1) => out ⟨i.1, by omega⟩)]
    have hsum_lo : bitVecVal (fun i : Fin w => out ⟨(i.castSucc).1, by omega⟩) =
        bitVecVal (fun i : Fin w => yLo ⟨i.1, by omega⟩) := by
      congr 1; ext i; exact hlo i
    change bitVecVal (fun i : Fin w => out ⟨(i.castSucc).1, by omega⟩) +
        2 ^ w * (out ⟨(Fin.last w).1, by omega⟩).toNat +
        2 ^ (w + 1) * (out ⟨w + 1, by omega⟩).toNat = _
    have hlast : (⟨(Fin.last w).1, by omega⟩ : Fin (w + 1 + 1)) = ⟨w, by omega⟩ := rfl
    rw [hsum_lo, hlast, htop0, htop1,
        bitVecVal_succ_top a, bitVecVal_succ_top b]
    have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := by ring
    rw [hpow]
    have haLo : bitVecVal aLo = bitVecVal (fun i : Fin w => a i.castSucc) := rfl
    have hbLo : bitVecVal bLo = bitVecVal (fun i : Fin w => b i.castSucc) := rfl
    have hfa' : (fullAdderDAG.outputsVal faIn 0).toNat + 2 * (fullAdderDAG.outputsVal faIn 1).toNat =
        (a (Fin.last w)).toNat + (b (Fin.last w)).toNat + cMid.toNat := hfa
    change bitVecVal (fun i : Fin w => yLo ⟨i.1, by omega⟩) + 2 ^ w * cMid.toNat =
      bitVecVal aLo + bitVecVal bLo + cin.toNat at hih
    rw [haLo, hbLo] at hih
    have hm : 2 ^ w * (fullAdderDAG.outputsVal faIn 0).toNat +
        2 ^ w * 2 * (fullAdderDAG.outputsVal faIn 1).toNat =
        2 ^ w * (a (Fin.last w)).toNat + 2 ^ w * (b (Fin.last w)).toNat + 2 ^ w * cMid.toNat := by
      calc 2 ^ w * (fullAdderDAG.outputsVal faIn 0).toNat +
             2 ^ w * 2 * (fullAdderDAG.outputsVal faIn 1).toNat
          = 2 ^ w * ((fullAdderDAG.outputsVal faIn 0).toNat + 2 * (fullAdderDAG.outputsVal faIn 1).toNat) := by ring
        _ = 2 ^ w * ((a (Fin.last w)).toNat + (b (Fin.last w)).toNat + cMid.toNat) := by rw [hfa']
        _ = 2 ^ w * (a (Fin.last w)).toNat + 2 ^ w * (b (Fin.last w)).toNat + 2 ^ w * cMid.toNat := by ring
    omega

/-- `w`-bit unsigned adder (`cin = false`), `5 * w` gates. Input `[a : w | b : w]` → output `w + 1` bits. -/
def addDAG (w : ℕ) : CheckedDAG (w + w) (w + 1) :=
  (emptyDAG (w + w)).callSub (rippleAddCarryDAG w)
    (fun i => if i.1 < w + w then 2 + i.1 else 0)
    (fun i => by simp only [emptyDAG_nGates]; split_ifs <;> omega)

@[simp] lemma addDAG_nGates (w : ℕ) : (addDAG w).nGates = 5 * w := by
  unfold addDAG; simp only [callSub_nGates, emptyDAG_nGates, rippleAddCarryDAG_nGates, zero_add]

@[simp] lemma addDAG_nChecks (w : ℕ) : (addDAG w).nChecks = 0 := by
  unfold addDAG; simp only [callSub_nChecks, emptyDAG_nChecks, rippleAddCarryDAG_nChecks]

@[simp] lemma addDAG_checksHold (w : ℕ) (x : Fin (w + w) → Bool) :
    (addDAG w).checksHold x = true := by
  unfold addDAG; simp only [callSub_checksHold, emptyDAG_checksHold, rippleAddCarryDAG_checksHold]; rfl

theorem addDAG_spec (w : ℕ) (x : Fin (w + w) → Bool) :
    bitVecVal ((addDAG w).outputsVal x) =
      bitVecVal (fun i : Fin w => x ⟨i.1, by omega⟩) +
      bitVecVal (fun i : Fin w => x ⟨w + i.1, by omega⟩) := by
  let a : Fin w → Bool := fun i => x ⟨i.1, by omega⟩
  let b : Fin w → Bool := fun i => x ⟨w + i.1, by omega⟩
  have hspec := rippleAddCarryDAG_spec w a b false
  have harg : (fun i : Fin (w + w + 1) =>
      (emptyDAG (w + w)).wireValN x (if i.1 < w + w then 2 + i.1 else 0)) =
      (fun i : Fin (w + w + 1) =>
        if h1 : i.1 < w then a ⟨i.1, h1⟩ else if h2 : i.1 < w + w then b ⟨i.1 - w, by omega⟩ else false) := by
    ext i
    have hi' := i.2
    by_cases hw : i.1 < w + w
    · simp only [hw, ↓reduceIte, ↓reduceDIte]
      rw [wireValN_eq_in _ x (2 + i.1) ⟨i.1, hw⟩ rfl]
      by_cases h1 : i.1 < w
      · simp only [h1, ↓reduceDIte]; rfl
      · simp only [h1, ↓reduceDIte]
        dsimp only [b]; congr 1; exact Fin.ext (by dsimp only; omega)
    · have h1 : ¬ i.1 < w := by omega
      simp only [hw, h1, ↓reduceIte, ↓reduceDIte]
      exact wireValN_const0 _ _
  unfold addDAG
  rw [callSub_outputsVal, harg, bitVecVal_succ_top]
  dsimp only at hspec
  change bitVecVal (fun i : Fin w =>
      (rippleAddCarryDAG w).outputsVal _ ⟨i.1, by omega⟩) +
      2 ^ w * ((rippleAddCarryDAG w).outputsVal _ ⟨(Fin.last w).1, by omega⟩).toNat = _
  have hlast : (⟨(Fin.last w).1, by omega⟩ : Fin (w + 1)) = ⟨w, by omega⟩ := rfl
  rw [hlast, hspec]
  simp [Bool.toNat_false]
  rfl

/-- Two's-complement subtractor: computes `a + (~b) + 1` in `6 * w` gates.
Outputs `[diff : w | noBorrow : 1]` with `bitVecVal diff + 2^w * noBorrow.toNat = 2^w + a - b`. -/
def subBorrowDAG (w : ℕ) : CheckedDAG (w + w) (w + 1) :=
  let C0 := emptyDAG (w + w)
  let C1 := C0.callSub (notVecDAG w) (fun i => 2 + w + i.1)
    (fun i => by simp only [C0, emptyDAG_nGates]; have := i.2; omega)
  C1.callSub (rippleAddCarryDAG w)
    (fun i =>
      if h1 : i.1 < w then 2 + i.1
      else if h2 : i.1 < w + w then C1.outIdx ⟨i.1 - w, by omega⟩
      else 1)
    (fun i => by
      have hi := i.2
      split_ifs with h1 h2
      · simp only [C1, C0, callSub_nGates, emptyDAG_nGates]; omega
      · exact C1.outIdx_lt ⟨i.1 - w, by omega⟩
      · simp only [C1, C0, callSub_nGates, emptyDAG_nGates]; omega)

@[simp] lemma subBorrowDAG_nGates (w : ℕ) : (subBorrowDAG w).nGates = 6 * w := by
  unfold subBorrowDAG
  simp only [callSub_nGates, emptyDAG_nGates, notVecDAG_nGates, rippleAddCarryDAG_nGates]
  ring

@[simp] lemma subBorrowDAG_nChecks (w : ℕ) : (subBorrowDAG w).nChecks = 0 := by
  unfold subBorrowDAG
  simp only [callSub_nChecks, emptyDAG_nChecks, notVecDAG_nChecks, rippleAddCarryDAG_nChecks]

@[simp] lemma subBorrowDAG_checksHold (w : ℕ) (x : Fin (w + w) → Bool) :
    (subBorrowDAG w).checksHold x = true := by
  unfold subBorrowDAG
  simp only [callSub_checksHold, emptyDAG_checksHold, notVecDAG_checksHold,
    rippleAddCarryDAG_checksHold, Bool.and_self]

theorem subBorrowDAG_spec (w : ℕ) (x : Fin (w + w) → Bool) :
    let a := bitVecVal (fun i : Fin w => x ⟨i.1, by omega⟩)
    let b := bitVecVal (fun i : Fin w => x ⟨w + i.1, by omega⟩)
    let out := (subBorrowDAG w).outputsVal x
    bitVecVal (fun i : Fin w => out ⟨i.1, by omega⟩) + 2 ^ w * (out ⟨w, by omega⟩).toNat + b =
      2 ^ w + a ∧
    (out ⟨w, by omega⟩ = true ↔ b ≤ a) ∧
    (b ≤ a → bitVecVal (fun i : Fin w => out ⟨i.1, by omega⟩) = a - b) := by
  intro a b out
  let av : Fin w → Bool := fun i => x ⟨i.1, by omega⟩
  let bv : Fin w → Bool := fun i => x ⟨w + i.1, by omega⟩
  let nbv := (notVecDAG w).outputsVal bv
  have hnb : bitVecVal nbv = 2 ^ w - 1 - b := notVecDAG_bitVecVal w bv
  let sbIn : Fin (w + w + 1) → Bool := fun i =>
    if h1 : i.1 < w then av ⟨i.1, h1⟩ else if h2 : i.1 < w + w then nbv ⟨i.1 - w, by omega⟩ else true
  let sbOut := (rippleAddCarryDAG w).outputsVal sbIn
  have hspec := rippleAddCarryDAG_spec w av nbv true
  have harg : (fun i : Fin (w + w + 1) =>
      ((emptyDAG (w + w)).callSub (notVecDAG w) (fun j => 2 + w + j.1)
        (fun j => by simp only [emptyDAG_nGates]; have := j.2; omega)).wireValN x
        (if h1 : i.1 < w then 2 + i.1
         else if h2 : i.1 < w + w then
           ((emptyDAG (w + w)).callSub (notVecDAG w) (fun j => 2 + w + j.1)
             (fun j => by simp only [emptyDAG_nGates]; have := j.2; omega)).outIdx ⟨i.1 - w, by omega⟩
         else 1)) = sbIn := by
    ext i
    have hi' := i.2
    dsimp only [sbIn]
    split_ifs with h1 h2
    · rw [wireValN_eq_in _ x (2 + i.1) ⟨i.1, by omega⟩ rfl]
    · rw [wireValN_out, callSub_outputsVal]
      congr 1; ext j
      exact wireValN_eq_in _ x (2 + w + j.1) ⟨w + j.1, by omega⟩ (by dsimp only; omega)
    · exact wireValN_const1 _ _
  have hout_eq : out = sbOut := by
    unfold out subBorrowDAG
    rw [callSub_outputsVal, harg]
  rw [hout_eq]
  have hlt_a : a < 2 ^ w := bitVecVal_lt av
  have hlt_b : b < 2 ^ w := bitVecVal_lt bv
  have hlt_d : bitVecVal (fun i : Fin w => sbOut ⟨i.1, by omega⟩) < 2 ^ w := bitVecVal_lt _
  have h1 : bitVecVal (fun i : Fin w => sbOut ⟨i.1, by omega⟩) +
      2 ^ w * (sbOut ⟨w, by omega⟩).toNat + b = 2 ^ w + a := by
    have hpow : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have hspec' : bitVecVal (fun i : Fin w => sbOut ⟨i.1, by omega⟩) +
        2 ^ w * (sbOut ⟨w, by omega⟩).toNat = a + bitVecVal nbv + 1 := hspec
    rw [hnb] at hspec'
    omega
  refine ⟨h1, ?_, ?_⟩
  · cases hc : sbOut ⟨w, by omega⟩ <;> simp [hc] at h1 ⊢ <;> omega
  · intro hle
    have htrue : sbOut ⟨w, by omega⟩ = true := by
      cases hc : sbOut ⟨w, by omega⟩ <;> simp [hc] at h1 ⊢ ; omega
    rw [htrue] at h1
    simp only [Bool.toNat_true, mul_one] at h1
    omega

/-- Strict unsigned comparator `a < b` in `6 * w + 1` gates. -/
def ltDAG (w : ℕ) : CheckedDAG (w + w) 1 :=
  let C1 := subBorrowDAG w
  C1.callSub notDAG (fun _ => C1.outIdx ⟨w, by omega⟩) (fun _ => C1.outIdx_lt ⟨w, by omega⟩)

@[simp] lemma ltDAG_nGates (w : ℕ) : (ltDAG w).nGates = 6 * w + 1 := by
  unfold ltDAG; simp only [callSub_nGates, subBorrowDAG_nGates, notDAG_nGates]

@[simp] lemma ltDAG_nChecks (w : ℕ) : (ltDAG w).nChecks = 0 := by
  unfold ltDAG; simp only [callSub_nChecks, subBorrowDAG_nChecks, notDAG_nChecks]

@[simp] lemma ltDAG_checksHold (w : ℕ) (x : Fin (w + w) → Bool) :
    (ltDAG w).checksHold x = true := by
  unfold ltDAG; simp only [callSub_checksHold, subBorrowDAG_checksHold, notDAG_checksHold]; rfl

theorem ltDAG_spec (w : ℕ) (x : Fin (w + w) → Bool) :
    (ltDAG w).outputsVal x 0 =
      decide (bitVecVal (fun i : Fin w => x ⟨i.1, by omega⟩) <
              bitVecVal (fun i : Fin w => x ⟨w + i.1, by omega⟩)) := by
  unfold ltDAG
  rw [callSub_outputsVal, notDAG_outputsVal]
  have hsb := (subBorrowDAG_spec w x).2.1
  have hout0 : (subBorrowDAG w).wireValN x ((subBorrowDAG w).outIdx ⟨w, by omega⟩) =
      (subBorrowDAG w).outputsVal x ⟨w, by omega⟩ := wireValN_out _ _ _
  rw [hout0, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_true_eq]
  cases hc : (subBorrowDAG w).outputsVal x ⟨w, by omega⟩
  · simp only [hc, Bool.false_eq_true, false_iff, not_le] at hsb
    simpa using hsb
  · simp only [hc, true_iff] at hsb
    simp [not_lt.mpr hsb]

/-- Bitwise `OR`-fold over `w` bits (`w - 1` gates for `w ≥ 1`, `0` gates for `w = 0`). -/
def orFoldDAG : (w : ℕ) → CheckedDAG w 1
  | 0 => (emptyDAG 0).withOutputs (fun _ => 0) (fun _ => by simp only [emptyDAG_nGates]; omega)
  | 1 => (emptyDAG 1).withOutputs (fun _ => 2) (fun _ => by simp only [emptyDAG_nGates]; omega)
  | w + 2 =>
    let C0 := emptyDAG (w + 2)
    let C1 := C0.callSub (orFoldDAG (w + 1)) (fun i => 2 + i.1)
      (fun i => by simp only [C0, emptyDAG_nGates]; have := i.2; omega)
    C1.callSub (primGate .orG) (fun | 0 => C1.outIdx 0 | 1 => 2 + (w + 1))
      (fun j => by
        fin_cases j
        · exact C1.outIdx_lt 0
        · simp only [C1, C0, callSub_nGates, emptyDAG_nGates]; omega)

@[simp] lemma orFoldDAG_nGates (w : ℕ) : (orFoldDAG w).nGates = w - 1 := by
  match w with
  | 0 => rfl
  | 1 => rfl
  | w + 2 =>
    unfold orFoldDAG
    have ih := orFoldDAG_nGates (w + 1)
    simp only [callSub_nGates, emptyDAG_nGates, primGate_nGates, ih]
    omega

@[simp] lemma orFoldDAG_nChecks (w : ℕ) : (orFoldDAG w).nChecks = 0 := by
  match w with
  | 0 => rfl
  | 1 => rfl
  | w + 2 =>
    unfold orFoldDAG
    have ih := orFoldDAG_nChecks (w + 1)
    simp only [callSub_nChecks, emptyDAG_nChecks, primGate_nChecks, ih, add_zero]

@[simp] lemma orFoldDAG_checksHold (w : ℕ) (x : Fin w → Bool) :
    (orFoldDAG w).checksHold x = true := by
  match w with
  | 0 => unfold orFoldDAG; rw [withOutputs_checksHold, emptyDAG_checksHold]
  | 1 => unfold orFoldDAG; rw [withOutputs_checksHold, emptyDAG_checksHold]
  | w + 2 =>
    unfold orFoldDAG
    have ih := orFoldDAG_checksHold (w + 1)
    simp only [callSub_checksHold, emptyDAG_checksHold, primGate_checksHold, ih, Bool.and_self]

lemma orFoldDAG_spec (w : ℕ) (x : Fin w → Bool) :
    (orFoldDAG w).outputsVal x 0 = true ↔ ∃ i : Fin w, x i = true := by
  match w with
  | 0 =>
    unfold orFoldDAG
    rw [withOutputs_outputsVal, wireValN_const0]
    simp
  | 1 =>
    unfold orFoldDAG
    rw [withOutputs_outputsVal, wireValN_eq_in _ x 2 0 rfl, Fin.exists_fin_one]
  | w + 2 =>
    unfold orFoldDAG
    rw [callSub_outputsVal, primGate_outputsVal]
    simp only [GateOp.eval, Bool.or_eq_true]
    let C1 := (emptyDAG (w + 2)).callSub (orFoldDAG (w + 1)) (fun i => 2 + i.1)
      (fun i => by simp only [emptyDAG_nGates]; have := i.2; omega)
    have h0 : C1.wireValN x (C1.outIdx 0) = true ↔
        ∃ i : Fin (w + 1), x ⟨i.1, by omega⟩ = true := by
      rw [wireValN_out, callSub_outputsVal, orFoldDAG_spec (w + 1)]
      exact exists_congr fun i => by rw [wireValN_eq_in _ x (2 + i.1) ⟨i.1, by omega⟩ rfl]
    have h1 : C1.wireValN x (2 + (w + 1)) = x ⟨w + 1, by omega⟩ :=
      wireValN_eq_in _ x (2 + (w + 1)) ⟨w + 1, by omega⟩ rfl
    change C1.wireValN x (C1.outIdx 0) = true ∨ C1.wireValN x (2 + (w + 1)) = true ↔ _
    rw [h0, h1]
    constructor
    · rintro (⟨i, hi⟩ | hl)
      · exact ⟨⟨i.1, by omega⟩, hi⟩
      · exact ⟨⟨w + 1, by omega⟩, hl⟩
    · rintro ⟨i, hi⟩
      have hi' := i.2
      by_cases hlt : i.1 < w + 1
      · exact .inl ⟨⟨i.1, hlt⟩, hi⟩
      · have heq : i = ⟨w + 1, by omega⟩ := Fin.ext (show i.1 = w + 1 by omega)
        exact .inr (heq ▸ hi)

/-- Bitwise `XOR` of two `w`-bit vectors (`w` gates). -/
def xorVecDAG : (w : ℕ) → CheckedDAG (w + w) w
  | 0 => emptyDAG 0
  | w + 1 =>
    let C0 := emptyDAG ((w + 1) + (w + 1))
    let C1 := C0.callSub (xorVecDAG w)
      (fun i => if i.1 < w then 2 + i.1 else 2 + (w + 1) + (i.1 - w))
      (fun i => by simp only [C0, emptyDAG_nGates]; have := i.2; split_ifs <;> omega)
    let C2 := C1.callSub (primGate .xorG) (fun | 0 => 2 + w | 1 => 2 + (w + 1) + w)
      (fun j => by fin_cases j <;> simp only [C1, C0, callSub_nGates, emptyDAG_nGates] <;> omega)
    C2.withOutputs
      (fun i => if hi : i.1 < w then C1.outIdx ⟨i.1, hi⟩ else C2.outIdx 0)
      (fun i => by
        split_ifs with hi
        · exact Nat.lt_of_lt_of_le (C1.outIdx_lt ⟨i.1, hi⟩) (by simp only [C2, callSub_nGates]; omega)
        · exact C2.outIdx_lt 0)

@[simp] lemma xorVecDAG_nGates (w : ℕ) : (xorVecDAG w).nGates = w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold xorVecDAG
    simp only [withOutputs_nGates, callSub_nGates, emptyDAG_nGates, primGate_nGates, ih, zero_add]

@[simp] lemma xorVecDAG_nChecks (w : ℕ) : (xorVecDAG w).nChecks = 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold xorVecDAG
    simp only [withOutputs_nChecks, callSub_nChecks, emptyDAG_nChecks, primGate_nChecks, ih, add_zero]

@[simp] lemma xorVecDAG_checksHold (w : ℕ) (x : Fin (w + w) → Bool) :
    (xorVecDAG w).checksHold x = true := by
  induction w with
  | zero => simp [xorVecDAG]
  | succ w ih =>
    unfold xorVecDAG
    simp only [withOutputs_checksHold, callSub_checksHold, emptyDAG_checksHold,
      primGate_checksHold, ih, Bool.and_self]

lemma xorVecDAG_outputsVal (w : ℕ) (x : Fin (w + w) → Bool) (i : Fin w) :
    (xorVecDAG w).outputsVal x i = Bool.xor (x ⟨i.1, by omega⟩) (x ⟨w + i.1, by omega⟩) := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    have hi' := i.2
    unfold xorVecDAG
    rw [withOutputs_outputsVal]
    by_cases hi : i.1 < w
    · simp only [hi, ↓reduceDIte]
      rw [callSub_wireValN_of (outIdx_lt _ _), wireValN_out, callSub_outputsVal, ih]
      have h1 : (emptyDAG ((w + 1) + (w + 1))).wireValN x
          (if i.1 < w then 2 + i.1 else 2 + (w + 1) + (i.1 - w)) = x ⟨i.1, by omega⟩ := by
        simp only [hi, ↓reduceIte]
        exact wireValN_eq_in _ x (2 + i.1) ⟨i.1, by omega⟩ rfl
      have h2 : (emptyDAG ((w + 1) + (w + 1))).wireValN x
          (if w + i.1 < w then 2 + (w + i.1) else 2 + (w + 1) + (w + i.1 - w)) =
          x ⟨w + 1 + i.1, by omega⟩ := by
        have hnot : ¬ (w + i.1 < w) := by omega
        simp only [hnot, ↓reduceIte]
        exact wireValN_eq_in _ x (2 + (w + 1) + (w + i.1 - w)) ⟨w + 1 + i.1, by omega⟩
          (by dsimp only; omega)
      exact congrArg₂ Bool.xor h1 h2
    · simp only [hi, ↓reduceDIte]
      rw [wireValN_out, callSub_outputsVal, primGate_outputsVal]
      simp only [GateOp.eval]
      have heq1 : i.1 = w := by omega
      simp only [heq1]
      rw [wireValN_eq_in _ x (2 + w) ⟨w, by omega⟩ rfl,
          wireValN_eq_in _ x (2 + (w + 1) + w) ⟨w + 1 + w, by omega⟩ (by dsimp only; omega)]

/-- `w`-bit equality assertion DAG (`2 * w` gates for `w ≥ 1`, `1` check). -/
def eqCheckDAG (w : ℕ) : CheckedDAG (w + w) 0 :=
  let C1 := xorVecDAG w
  let C2 := C1.callSub (orFoldDAG w) C1.outIdx (fun i => C1.outIdx_lt i)
  let C3 := C2.callSub notDAG (fun _ => C2.outIdx 0) (fun _ => C2.outIdx_lt 0)
  (C3.addCheck (C3.outIdx 0) (C3.outIdx_lt 0)).withOutputs Fin.elim0 (fun o => Fin.elim0 o)

@[simp] lemma eqCheckDAG_nGates (w : ℕ) (hw : 1 ≤ w) : (eqCheckDAG w).nGates = 2 * w := by
  unfold eqCheckDAG
  simp only [withOutputs_nGates, addCheck_nGates, callSub_nGates, xorVecDAG_nGates,
    orFoldDAG_nGates, notDAG_nGates]
  omega

@[simp] lemma eqCheckDAG_nChecks (w : ℕ) : (eqCheckDAG w).nChecks = 1 := by
  unfold eqCheckDAG
  simp only [withOutputs_nChecks, addCheck_nChecks, callSub_nChecks, xorVecDAG_nChecks,
    orFoldDAG_nChecks, notDAG_nChecks]

theorem eqCheckDAG_spec (w : ℕ) (x : Fin (w + w) → Bool) :
    (eqCheckDAG w).checksHold x = true ↔
      bitVecVal (fun i : Fin w => x ⟨i.1, by omega⟩) =
      bitVecVal (fun i : Fin w => x ⟨w + i.1, by omega⟩) := by
  unfold eqCheckDAG
  rw [withOutputs_checksHold, addCheck_checksHold]
  simp only [callSub_checksHold, xorVecDAG_checksHold, orFoldDAG_checksHold, notDAG_checksHold,
    Bool.true_and, wireValN_out]
  rw [callSub_outputsVal, notDAG_outputsVal, Bool.not_eq_true']
  let C2 := (xorVecDAG w).callSub (orFoldDAG w) (xorVecDAG w).outIdx (fun i => (xorVecDAG w).outIdx_lt i)
  have hor : C2.wireValN x (C2.outIdx 0) = true ↔
      ∃ i : Fin w, Bool.xor (x ⟨i.1, by omega⟩) (x ⟨w + i.1, by omega⟩) = true := by
    rw [wireValN_out, callSub_outputsVal, orFoldDAG_spec]
    simp only [wireValN_out, xorVecDAG_outputsVal]
  constructor
  · intro hf
    have hno : ¬ ∃ i : Fin w, Bool.xor (x ⟨i.1, by omega⟩) (x ⟨w + i.1, by omega⟩) = true := by
      intro hex
      exact Bool.false_ne_true (hf.symm.trans (hor.mpr hex))
    congr 1; ext i
    by_contra hne
    apply hno
    exact ⟨i, by cases hx1 : x ⟨i.1, by omega⟩ <;> cases hx2 : x ⟨w + i.1, by omega⟩ <;> simp_all⟩
  · intro heq
    have hvec := bitVecVal_inj heq
    cases hb : C2.wireValN x (C2.outIdx 0)
    · rfl
    · obtain ⟨i, hi⟩ := hor.mp hb
      have hbi := congrFun hvec i
      simp [hbi] at hi

/-- 1-bit 2-to-1 multiplexer `sel ? t : f` in `3` gates (`(sel ∧ t) ∨ (f ∧ ¬sel)`). -/
def mux1DAG : CheckedDAG 3 1 where
  nGates := 3
  gates
    | 0 => ⟨.andG, ⟨2, by omega⟩, ⟨3, by omega⟩⟩
    | 1 => ⟨.andNotG, ⟨4, by omega⟩, ⟨2, by omega⟩⟩
    | 2 => ⟨.orG, ⟨5, by omega⟩, ⟨6, by omega⟩⟩
  nChecks := 0
  checks := fun c => Fin.elim0 c
  outputs := fun _ => ⟨7, by omega⟩

@[simp] lemma mux1DAG_nGates : mux1DAG.nGates = 3 := rfl
@[simp] lemma mux1DAG_nChecks : mux1DAG.nChecks = 0 := rfl
@[simp] lemma mux1DAG_checksHold (x : Fin 3 → Bool) : mux1DAG.checksHold x = true := by
  rw [checksHold_iff]; intro c; exact Fin.elim0 c

@[simp] lemma mux1DAG_spec (x : Fin 3 → Bool) :
    mux1DAG.outputsVal x 0 = if x 0 then x 1 else x 2 := by
  have hx0 : mux1DAG.wireValN x 2 = x 0 := wireValN_eq_in _ x 2 0 rfl
  have hx1 : mux1DAG.wireValN x 3 = x 1 := wireValN_eq_in _ x 3 1 rfl
  have hx2 : mux1DAG.wireValN x 4 = x 2 := wireValN_eq_in _ x 4 2 rfl
  have hg0 : mux1DAG.wireValN x 5 = (x 0 && x 1) := by
    have h := wireValN_gate mux1DAG x ⟨0, by decide⟩
    exact h.trans (by change GateOp.andG.eval (mux1DAG.wireValN x 2) (mux1DAG.wireValN x 3) = _; rw [hx0, hx1]; rfl)
  have hg1 : mux1DAG.wireValN x 6 = (x 2 && !x 0) := by
    have h := wireValN_gate mux1DAG x ⟨1, by decide⟩
    exact h.trans (by change GateOp.andNotG.eval (mux1DAG.wireValN x 4) (mux1DAG.wireValN x 2) = _; rw [hx2, hx0]; rfl)
  have hg2 : mux1DAG.outputsVal x 0 = ((x 0 && x 1) || (x 2 && !x 0)) := by
    change mux1DAG.wireValN x (2 + 3 + 2) = _
    rw [wireValN_gate mux1DAG x ⟨2, by decide⟩]
    change GateOp.orG.eval (mux1DAG.wireValN x 5) (mux1DAG.wireValN x 6) = _
    rw [hg0, hg1]; rfl
  rw [hg2]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- `w`-bit 2-to-1 multiplexer (`3 * w` gates): input `[sel : 1 | t : w | f : w]`. -/
def muxDAG : (w : ℕ) → CheckedDAG (1 + w + w) w
  | 0 => emptyDAG 1
  | w + 1 =>
    let C0 := emptyDAG (1 + (w + 1) + (w + 1))
    let C1 := C0.callSub (muxDAG w)
      (fun i =>
        if i.1 = 0 then 2
        else if i.1 < 1 + w then 2 + i.1
        else 2 + (1 + (w + 1)) + (i.1 - (1 + w)))
      (fun i => by simp only [C0, emptyDAG_nGates]; have := i.2; split_ifs <;> omega)
    let C2 := C1.callSub mux1DAG (fun | 0 => 2 | 1 => 2 + (1 + w) | 2 => 2 + (1 + (w + 1) + w))
      (fun j => by fin_cases j <;> simp only [C1, C0, callSub_nGates, emptyDAG_nGates] <;> omega)
    C2.withOutputs
      (fun i => if hi : i.1 < w then C1.outIdx ⟨i.1, hi⟩ else C2.outIdx 0)
      (fun i => by
        split_ifs with hi
        · exact Nat.lt_of_lt_of_le (C1.outIdx_lt ⟨i.1, hi⟩) (by simp only [C2, callSub_nGates]; omega)
        · exact C2.outIdx_lt 0)

@[simp] lemma muxDAG_nGates (w : ℕ) : (muxDAG w).nGates = 3 * w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold muxDAG
    simp only [withOutputs_nGates, callSub_nGates, emptyDAG_nGates, mux1DAG_nGates, ih]
    ring

@[simp] lemma muxDAG_nChecks (w : ℕ) : (muxDAG w).nChecks = 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold muxDAG
    simp only [withOutputs_nChecks, callSub_nChecks, emptyDAG_nChecks, mux1DAG_nChecks, ih, add_zero]

@[simp] lemma muxDAG_checksHold (w : ℕ) (x : Fin (1 + w + w) → Bool) :
    (muxDAG w).checksHold x = true := by
  induction w with
  | zero => simp [muxDAG]
  | succ w ih =>
    unfold muxDAG
    simp only [withOutputs_checksHold, callSub_checksHold, emptyDAG_checksHold,
      mux1DAG_checksHold, ih, Bool.and_self]

theorem muxDAG_outputsVal (w : ℕ) (x : Fin (1 + w + w) → Bool) (i : Fin w) :
    (muxDAG w).outputsVal x i = if x 0 then x ⟨1 + i.1, by omega⟩ else x ⟨1 + w + i.1, by omega⟩ := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    have hi' := i.2
    unfold muxDAG
    rw [withOutputs_outputsVal]
    by_cases hi : i.1 < w
    · simp only [hi, ↓reduceDIte]
      rw [callSub_wireValN_of (outIdx_lt _ _), wireValN_out, callSub_outputsVal, ih]
      have h0 : (emptyDAG (1 + (w + 1) + (w + 1))).wireValN x
          (if (0 : Fin (1 + w + w)).1 = 0 then 2
           else if (0 : Fin (1 + w + w)).1 < 1 + w then 2 + (0 : Fin (1 + w + w)).1
           else 2 + (1 + (w + 1)) + ((0 : Fin (1 + w + w)).1 - (1 + w))) = x 0 := by
        simp only [show (0 : Fin (1 + w + w)).1 = 0 from rfl, ↓reduceIte]
        exact wireValN_eq_in _ x 2 0 rfl
      have h1 : (emptyDAG (1 + (w + 1) + (w + 1))).wireValN x
          (if 1 + i.1 = 0 then 2 else if 1 + i.1 < 1 + w then 2 + (1 + i.1)
           else 2 + (1 + (w + 1)) + (1 + i.1 - (1 + w))) = x ⟨1 + i.1, by omega⟩ := by
        have hn0 : 1 + i.1 ≠ 0 := by omega
        have hlt : 1 + i.1 < 1 + w := by omega
        simp only [hn0, hlt, ↓reduceIte]
        exact wireValN_eq_in _ x (2 + (1 + i.1)) ⟨1 + i.1, by omega⟩ rfl
      have h2 : (emptyDAG (1 + (w + 1) + (w + 1))).wireValN x
          (if 1 + w + i.1 = 0 then 2 else if 1 + w + i.1 < 1 + w then 2 + (1 + w + i.1)
           else 2 + (1 + (w + 1)) + (1 + w + i.1 - (1 + w))) = x ⟨1 + (w + 1) + i.1, by omega⟩ := by
        have hn0 : 1 + w + i.1 ≠ 0 := by omega
        have hn1 : ¬ (1 + w + i.1 < 1 + w) := by omega
        simp only [hn0, hn1, ↓reduceIte]
        exact wireValN_eq_in _ x (2 + (1 + (w + 1)) + (1 + w + i.1 - (1 + w)))
          ⟨1 + (w + 1) + i.1, by omega⟩ (by dsimp only; omega)
      simp only [h0, h1, h2]
    · simp only [hi, ↓reduceDIte]
      rw [wireValN_out, callSub_outputsVal, mux1DAG_spec]
      have heq : i.1 = w := by omega
      simp only [heq]
      rw [wireValN_eq_in _ x 2 0 rfl,
          wireValN_eq_in _ x (2 + (1 + w)) ⟨1 + w, by omega⟩ rfl,
          wireValN_eq_in _ x (2 + (1 + (w + 1) + w)) ⟨1 + (w + 1) + w, by omega⟩ rfl]

lemma muxDAG_bitVecVal (w : ℕ) (x : Fin (1 + w + w) → Bool) :
    bitVecVal ((muxDAG w).outputsVal x) =
      if x 0 then bitVecVal (fun i : Fin w => x ⟨1 + i.1, by omega⟩)
      else bitVecVal (fun i : Fin w => x ⟨1 + w + i.1, by omega⟩) := by
  cases hs : x 0
  · congr 1; ext i; rw [muxDAG_outputsVal, hs]; rfl
  · congr 1; ext i; rw [muxDAG_outputsVal, hs]; rfl

/-- Scale a `w`-bit vector by a `1`-bit scalar `s ∧ b_i` in `w` gates. Input `[s : 1 | b : w]`. -/
def scaleBitDAG : (w : ℕ) → CheckedDAG (1 + w) w
  | 0 => emptyDAG 1
  | w + 1 =>
    let C0 := emptyDAG (1 + (w + 1))
    let C1 := C0.callSub (scaleBitDAG w) (fun i => 2 + i.1)
      (fun i => by simp only [C0, emptyDAG_nGates]; have := i.2; omega)
    let C2 := C1.callSub (primGate .andG) (fun | 0 => 2 | 1 => 2 + (1 + w))
      (fun j => by fin_cases j <;> simp only [C1, C0, callSub_nGates, emptyDAG_nGates] <;> omega)
    C2.withOutputs
      (fun i => if hi : i.1 < w then C1.outIdx ⟨i.1, hi⟩ else C2.outIdx 0)
      (fun i => by
        split_ifs with hi
        · exact Nat.lt_of_lt_of_le (C1.outIdx_lt ⟨i.1, hi⟩) (by simp only [C2, callSub_nGates]; omega)
        · exact C2.outIdx_lt 0)

@[simp] lemma scaleBitDAG_nGates (w : ℕ) : (scaleBitDAG w).nGates = w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold scaleBitDAG
    simp only [withOutputs_nGates, callSub_nGates, emptyDAG_nGates, primGate_nGates, ih, zero_add]

@[simp] lemma scaleBitDAG_nChecks (w : ℕ) : (scaleBitDAG w).nChecks = 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold scaleBitDAG
    simp only [withOutputs_nChecks, callSub_nChecks, emptyDAG_nChecks, primGate_nChecks, ih, add_zero]

@[simp] lemma scaleBitDAG_checksHold (w : ℕ) (x : Fin (1 + w) → Bool) :
    (scaleBitDAG w).checksHold x = true := by
  induction w with
  | zero => simp [scaleBitDAG]
  | succ w ih =>
    unfold scaleBitDAG
    simp only [withOutputs_checksHold, callSub_checksHold, emptyDAG_checksHold,
      primGate_checksHold, ih, Bool.and_self]

lemma scaleBitDAG_outputsVal (w : ℕ) (x : Fin (1 + w) → Bool) (i : Fin w) :
    (scaleBitDAG w).outputsVal x i = (x 0 && x ⟨1 + i.1, by omega⟩) := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    have hi' := i.2
    unfold scaleBitDAG
    rw [withOutputs_outputsVal]
    by_cases hi : i.1 < w
    · simp only [hi, ↓reduceDIte]
      rw [callSub_wireValN_of (outIdx_lt _ _), wireValN_out, callSub_outputsVal, ih]
      rw [wireValN_eq_in _ x (2 + (0 : Fin (1 + w)).1) 0 (by simp),
          wireValN_eq_in _ x (2 + (1 + i.1)) ⟨1 + i.1, by omega⟩ rfl]
    · simp only [hi, ↓reduceDIte]
      rw [wireValN_out, callSub_outputsVal, primGate_outputsVal]
      simp only [GateOp.eval]
      have heq : i.1 = w := by omega
      simp only [heq]
      rw [wireValN_eq_in _ x 2 0 rfl,
          wireValN_eq_in _ x (2 + (1 + w)) ⟨1 + w, by omega⟩ rfl]

lemma scaleBitDAG_bitVecVal (w : ℕ) (x : Fin (1 + w) → Bool) :
    bitVecVal ((scaleBitDAG w).outputsVal x) =
      (x 0).toNat * bitVecVal (fun i : Fin w => x ⟨1 + i.1, by omega⟩) := by
  cases hs : x 0
  · simp only [Bool.toNat_false, zero_mul]
    unfold bitVecVal
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [scaleBitDAG_outputsVal, hs]; rfl
  · simp only [Bool.toNat_true, one_mul]
    congr 1; ext i; rw [scaleBitDAG_outputsVal, hs]; rfl

/-- Schoolbook `w1 × w2`-bit unsigned multiplier (`6 * w1 * w2` gates, exact top-bit recursion).
Input `[a : w1 | b : w2]` → output `w1 + w2` bits. -/
def mulDAG : (w1 w2 : ℕ) → CheckedDAG (w1 + w2) (w1 + w2)
  | 0, w2 => (emptyDAG (0 + w2)).withOutputs (fun _ => 0) (fun _ => by simp only [emptyDAG_nGates]; omega)
  | w1 + 1, w2 =>
    let C0 := emptyDAG ((w1 + 1) + w2)
    let C1 := C0.callSub (mulDAG w1 w2)
      (fun i => if i.1 < w1 then 2 + i.1 else 2 + (w1 + 1) + (i.1 - w1))
      (fun i => by simp only [C0, emptyDAG_nGates]; have := i.2; split_ifs <;> omega)
    let C2 := C1.callSub (scaleBitDAG w2)
      (fun i => if i.1 = 0 then 2 + w1 else 2 + (w1 + 1) + (i.1 - 1))
      (fun i => by
        simp only [C1, C0, callSub_nGates, emptyDAG_nGates]
        have := i.2; split_ifs <;> omega)
    let C3 := C2.callSub (addDAG w2)
      (fun i => if h : i.1 < w2 then C1.outIdx ⟨w1 + i.1, by omega⟩ else C2.outIdx ⟨i.1 - w2, by have := i.2; omega⟩)
      (fun i => by
        split_ifs with h
        · exact Nat.lt_of_lt_of_le (C1.outIdx_lt ⟨w1 + i.1, by omega⟩) (by simp only [C2, callSub_nGates]; omega)
        · exact C2.outIdx_lt ⟨i.1 - w2, by have := i.2; omega⟩)
    C3.withOutputs
      (fun o => if ho : o.1 < w1 then C1.outIdx ⟨o.1, by omega⟩ else C3.outIdx ⟨o.1 - w1, by have := o.2; omega⟩)
      (fun o => by
        split_ifs with ho
        · exact Nat.lt_of_lt_of_le (C1.outIdx_lt ⟨o.1, by omega⟩) (by simp only [C3, C2, callSub_nGates]; omega)
        · exact C3.outIdx_lt ⟨o.1 - w1, by have := o.2; omega⟩)

@[simp] lemma mulDAG_nGates (w1 w2 : ℕ) : (mulDAG w1 w2).nGates = 6 * w1 * w2 := by
  induction w1 with
  | zero => unfold mulDAG; rw [withOutputs_nGates, emptyDAG_nGates]; ring
  | succ w1 ih =>
    unfold mulDAG
    simp only [withOutputs_nGates, callSub_nGates, emptyDAG_nGates, scaleBitDAG_nGates,
      addDAG_nGates, ih]
    ring

@[simp] lemma mulDAG_nChecks (w1 w2 : ℕ) : (mulDAG w1 w2).nChecks = 0 := by
  induction w1 with
  | zero => unfold mulDAG; rw [withOutputs_nChecks, emptyDAG_nChecks]
  | succ w1 ih =>
    unfold mulDAG
    simp only [withOutputs_nChecks, callSub_nChecks, emptyDAG_nChecks, scaleBitDAG_nChecks,
      addDAG_nChecks, ih, add_zero]

@[simp] lemma mulDAG_checksHold (w1 w2 : ℕ) (x : Fin (w1 + w2) → Bool) :
    (mulDAG w1 w2).checksHold x = true := by
  induction w1 with
  | zero => unfold mulDAG; rw [withOutputs_checksHold, emptyDAG_checksHold]
  | succ w1 ih =>
    unfold mulDAG
    simp only [withOutputs_checksHold, callSub_checksHold, emptyDAG_checksHold,
      scaleBitDAG_checksHold, addDAG_checksHold, ih, Bool.and_self]

theorem mulDAG_spec (w1 w2 : ℕ) (x : Fin (w1 + w2) → Bool) :
    bitVecVal ((mulDAG w1 w2).outputsVal x) =
      bitVecVal (fun i : Fin w1 => x ⟨i.1, by omega⟩) *
      bitVecVal (fun j : Fin w2 => x ⟨w1 + j.1, by omega⟩) := by
  induction w1 with
  | zero =>
    have hz : bitVecVal ((mulDAG 0 w2).outputsVal x) = 0 := by
      unfold bitVecVal
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold mulDAG
      rw [withOutputs_outputsVal, wireValN_const0]; rfl
    rw [hz]
    simp [bitVecVal]
  | succ w1 ih =>
    let a : Fin (w1 + 1) → Bool := fun i => x ⟨i.1, by omega⟩
    let b : Fin w2 → Bool := fun j => x ⟨(w1 + 1) + j.1, by omega⟩
    let xLo : Fin (w1 + w2) → Bool := fun i =>
      if h : i.1 < w1 then x ⟨i.1, by omega⟩ else x ⟨(w1 + 1) + (i.1 - w1), by omega⟩
    let C0 := emptyDAG ((w1 + 1) + w2)
    let C1 := C0.callSub (mulDAG w1 w2)
      (fun i => if i.1 < w1 then 2 + i.1 else 2 + (w1 + 1) + (i.1 - w1))
      (fun i => by simp only [C0, emptyDAG_nGates]; have := i.2; split_ifs <;> omega)
    let C2 := C1.callSub (scaleBitDAG w2)
      (fun i => if i.1 = 0 then 2 + w1 else 2 + (w1 + 1) + (i.1 - 1))
      (fun i => by simp only [C1, C0, callSub_nGates, emptyDAG_nGates]; have := i.2; split_ifs <;> omega)
    let C3 := C2.callSub (addDAG w2)
      (fun i => if h : i.1 < w2 then C1.outIdx ⟨w1 + i.1, by omega⟩ else C2.outIdx ⟨i.1 - w2, by have := i.2; omega⟩)
      (fun i => by
        split_ifs with h
        · exact Nat.lt_of_lt_of_le (C1.outIdx_lt ⟨w1 + i.1, by omega⟩) (by simp only [C2, callSub_nGates]; omega)
        · exact C2.outIdx_lt ⟨i.1 - w2, by have := i.2; omega⟩)
    have hC1_out : C1.outputsVal x = (mulDAG w1 w2).outputsVal xLo := by
      dsimp only [C1]
      rw [callSub_outputsVal]
      congr 1; ext i; have hi' := i.2; dsimp only [xLo]
      split_ifs with h
      · exact wireValN_eq_in _ x (2 + i.1) ⟨i.1, by omega⟩ rfl
      · exact wireValN_eq_in _ x (2 + (w1 + 1) + (i.1 - w1)) ⟨(w1 + 1) + (i.1 - w1), by omega⟩ (by dsimp only; omega)
    have harg2 : (fun i : Fin (1 + w2) =>
        C1.wireValN x (if i.1 = 0 then 2 + w1 else 2 + (w1 + 1) + (i.1 - 1))) =
        (fun i : Fin (1 + w2) => if h : i.1 = 0 then a (Fin.last w1) else b ⟨i.1 - 1, by omega⟩) := by
      ext i; have hi := i.2
      split_ifs with h0
      · rw [wireValN_eq_in _ x (2 + w1) ⟨w1, by omega⟩ rfl]; rfl
      · rw [wireValN_eq_in _ x (2 + (w1 + 1) + (i.1 - 1)) ⟨(w1 + 1) + (i.1 - 1), by omega⟩ (by dsimp only; omega)]
    have hC2_out : bitVecVal (C2.outputsVal x) = (a (Fin.last w1)).toNat * bitVecVal b := by
      dsimp only [C2]
      rw [callSub_outputsVal, harg2, scaleBitDAG_bitVecVal]
      have h0 : (if h : (0 : Fin (1 + w2)).1 = 0 then a (Fin.last w1)
          else b ⟨(0 : Fin (1 + w2)).1 - 1, by omega⟩) = a (Fin.last w1) := rfl
      have htail : (fun i : Fin w2 =>
          if h : (⟨1 + i.1, by omega⟩ : Fin (1 + w2)).1 = 0 then a (Fin.last w1)
          else b ⟨(⟨1 + i.1, by omega⟩ : Fin (1 + w2)).1 - 1, by omega⟩) = b := by
        ext i
        rw [dite_eq_right_of_eq_false (by show (1 + i.1 = 0) = False; simp)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [h0, htail]
    have hC3_out : bitVecVal (C3.outputsVal x) =
        bitVecVal (fun j : Fin w2 => (C1.outputsVal x) ⟨w1 + j.1, by omega⟩) +
        (a (Fin.last w1)).toNat * bitVecVal b := by
      dsimp only [C3]
      rw [callSub_outputsVal, addDAG_spec, ← hC2_out]
      congr 1
      · congr 1; ext j
        simp only [j.2, ↓reduceDIte]
        rw [callSub_wireValN_of (C1.outIdx_lt _), wireValN_out]
      · congr 1; ext j
        have hnot : ¬ (w2 + j.1 < w2) := by omega
        simp only [hnot, ↓reduceDIte]
        rw [wireValN_out]
        congr 1; exact Fin.ext (by simp)
    have hsplit : bitVecVal ((mulDAG (w1 + 1) w2).outputsVal x) =
        bitVecVal (fun i : Fin w1 => (C1.outputsVal x) ⟨i.1, by omega⟩) +
        2 ^ w1 * bitVecVal (C3.outputsVal x) := by
      have heq_w : (w1 + 1) + w2 = w1 + (w2 + 1) := by omega
      have hout_reidx : bitVecVal ((mulDAG (w1 + 1) w2).outputsVal x) =
          bitVecVal (fun i : Fin (w1 + (w2 + 1)) => (mulDAG (w1 + 1) w2).outputsVal x ⟨i.1, by omega⟩) := by
        unfold bitVecVal
        refine Fintype.sum_equiv (finCongr heq_w) _ _ fun i => rfl
      rw [hout_reidx, bitVecVal_split]
      congr 1
      · congr 1; ext i
        unfold mulDAG
        rw [withOutputs_outputsVal]
        simp only [i.2, ↓reduceDIte]
        rw [callSub_wireValN_of (Nat.lt_of_lt_of_le (C1.outIdx_lt _) (by simp only [C1, C0, callSub_nGates, emptyDAG_nGates]; omega)),
            callSub_wireValN_of (C1.outIdx_lt _), wireValN_out]
      · congr 1; congr 1; ext j
        unfold mulDAG
        rw [withOutputs_outputsVal]
        have hnot : ¬ (w1 + j.1 < w1) := by omega
        simp only [hnot, ↓reduceDIte, wireValN_out]
        congr 1; exact Fin.ext (by simp)
    rw [hsplit, hC3_out, mul_add, ← add_assoc, ← bitVecVal_split (f := C1.outputsVal x), hC1_out, ih xLo]
    have ha_lo : (fun i : Fin w1 => xLo ⟨i.1, by omega⟩) = fun i : Fin w1 => a i.castSucc := by
      ext i; simp [xLo, a, i.2]
    have hb_lo : (fun j : Fin w2 => xLo ⟨w1 + j.1, by omega⟩) = b := by
      ext j; simp [xLo, b, show ¬ (w1 + j.1 < w1) by omega]
    rw [ha_lo, hb_lo]
    change bitVecVal (fun i : Fin w1 => a i.castSucc) * bitVecVal b +
        2 ^ w1 * ((a (Fin.last w1)).toNat * bitVecVal b) = bitVecVal a * bitVecVal b
    rw [bitVecVal_succ_top a]
    ring

end GateArithmetic

attribute [irreducible]
  CheckedDAG.wireVal CheckedDAG.wireValN CheckedDAG.outputsVal CheckedDAG.checksHold
  CheckedDAG.callSub
  constBitsDAG notDAG notVecDAG fullAdderDAG rippleAddCarryDAG addDAG subBorrowDAG
  ltDAG orFoldDAG xorVecDAG eqCheckDAG mux1DAG muxDAG scaleBitDAG mulDAG

/-! ## 5. Verified 2-Fold 64-Bit Pseudo-Mersenne RNS Gate Library & Compiler -/

section PseudoMersenneRNS

open CheckedDAG

/-- Offsets `δ_j` for `secpRnsModuli j = 2^64 - δ_j` (`0 < δ_j < 1024`). -/
def secpRnsDeltas : Fin 9 → ℕ :=
  ![59, 83, 95, 179, 189, 257, 279, 323, 353]

lemma secpRnsModuli_eq_sub_delta (j : Fin 9) :
    secpRnsModuli j = 2 ^ 64 - secpRnsDeltas j := by
  fin_cases j <;> rfl

lemma secpRnsDeltas_bounds (j : Fin 9) :
    0 < secpRnsDeltas j ∧ secpRnsDeltas j < 1024 := by
  fin_cases j <;> decide

lemma bitVecVal_head_eq_of_top_false {w : ℕ} {b : Fin (w + 1) → Bool}
    (hlt : bitVecVal b < 2 ^ w) :
    bitVecVal (fun i : Fin w => b i.castSucc) = bitVecVal b := by
  rw [bitVecVal_succ_top b]
  cases htop : b (Fin.last w)
  · simp
  · exfalso
    rw [bitVecVal_succ_top b, htop, Bool.toNat_true, mul_one] at hlt
    omega

lemma zmod_natCast_eq_of_lt {M a b : ℕ} (hM : 0 < M) (ha : a < M) (hb : b < M)
    (h : (a : ZMod M) = (b : ZMod M)) : a = b := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb, h]

lemma mod64_congr_delta {δ : ℕ} (hδ : 0 < δ ∧ δ < 1024) :
    ((2 ^ 64 : ℕ) : ZMod (2 ^ 64 - δ)) = (δ : ZMod (2 ^ 64 - δ)) := by
  have h1024 : 1024 < 2 ^ 64 := by norm_num
  have hsum : (2 ^ 64 : ℕ) = (2 ^ 64 - δ) + δ := by omega
  have hc := congrArg (Nat.cast (R := ZMod (2 ^ 64 - δ))) hsum
  simpa [ZMod.natCast_self] using hc

/-- Canonical representative of `v : ℤ` in `{0, ..., M - 1}`. -/
def intModNat (v : ℤ) (M : ℕ) : ℕ := (v % (M : ℤ)).toNat

lemma intModNat_lt {v : ℤ} {M : ℕ} (hM : 0 < M) : intModNat v M < M := by
  unfold intModNat
  have hpos : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  have hlt : v % (M : ℤ) < M := Int.emod_lt_of_pos v hpos
  omega

lemma intModNat_zmod {v : ℤ} {M : ℕ} (hM : 0 < M) :
    ((intModNat v M : ℕ) : ZMod M) = (v : ZMod M) := by
  unfold intModNat
  have hMnz : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hnn : 0 ≤ v % (M : ℤ) := Int.emod_nonneg v hMnz
  have hdvd : (M : ℤ) ∣ (v - v % (M : ℤ)) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
  have hz : ((v - v % (M : ℤ) : ℤ) : ZMod M) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  rw [Int.cast_sub] at hz
  have hmod : ((v % (M : ℤ) : ℤ) : ZMod M) = (v : ZMod M) := (sub_eq_zero.mp hz).symm
  rw [← Int.cast_natCast (R := ZMod M), Int.toNat_of_nonneg hnn, hmod]

lemma constBitsDAG_outputsVal_any (w n : ℕ) (f : Fin 0 → Bool) :
    (constBitsDAG w n).outputsVal f = (constBitsDAG w n).outputsVal Fin.elim0 := by
  congr 1; funext j; exact Fin.elim0 j

/-- Multiply a `w`-bit input by a `cw`-bit constant `c % 2^cw` in `6 * cw * w` gates. -/
private def mulConst_C1 (cw w c : ℕ) : CheckedDAG w cw :=
  (emptyDAG w).callSub (constBitsDAG cw c) Fin.elim0 (fun j => Fin.elim0 j)

@[simp] private lemma mulConst_C1_nGates (cw w c : ℕ) : (mulConst_C1 cw w c).nGates = 0 := by
  unfold mulConst_C1; simp only [callSub_nGates, emptyDAG_nGates, constBitsDAG_nGates]

@[simp] private lemma mulConst_C1_nChecks (cw w c : ℕ) : (mulConst_C1 cw w c).nChecks = 0 := by
  unfold mulConst_C1; simp only [callSub_nChecks, emptyDAG_nChecks, constBitsDAG_nChecks]

@[simp] private lemma mulConst_C1_checksHold (cw w c : ℕ) (x : Fin w → Bool) :
    (mulConst_C1 cw w c).checksHold x = true := by
  unfold mulConst_C1; simp only [callSub_checksHold, emptyDAG_checksHold, constBitsDAG_checksHold]; rfl

def mulConstDAG (cw w c : ℕ) : CheckedDAG w (cw + w) :=
  (mulConst_C1 cw w c).callSub (mulDAG cw w)
    (fun i => if h : i.1 < cw then (mulConst_C1 cw w c).outIdx ⟨i.1, h⟩ else 2 + (i.1 - cw))
    (fun i => by
      have hi := i.2
      split_ifs with h
      · exact (mulConst_C1 cw w c).outIdx_lt ⟨i.1, h⟩
      · simp only [mulConst_C1_nGates]; omega)

@[simp] lemma mulConstDAG_nGates (cw w c : ℕ) :
    (mulConstDAG cw w c).nGates = 6 * cw * w := by
  unfold mulConstDAG
  simp only [callSub_nGates, mulConst_C1_nGates, mulDAG_nGates, zero_add]

@[simp] lemma mulConstDAG_nChecks (cw w c : ℕ) : (mulConstDAG cw w c).nChecks = 0 := by
  unfold mulConstDAG
  simp only [callSub_nChecks, mulConst_C1_nChecks, mulDAG_nChecks]

@[simp] lemma mulConstDAG_checksHold (cw w c : ℕ) (x : Fin w → Bool) :
    (mulConstDAG cw w c).checksHold x = true := by
  unfold mulConstDAG
  simp only [callSub_checksHold, mulConst_C1_checksHold, mulDAG_checksHold, Bool.and_self]

theorem mulConstDAG_spec (cw w c : ℕ) (x : Fin w → Bool) :
    bitVecVal ((mulConstDAG cw w c).outputsVal x) = (c % 2 ^ cw) * bitVecVal x := by
  unfold mulConstDAG
  rw [callSub_outputsVal, mulDAG_spec]
  have ha : (fun i : Fin cw => (mulConst_C1 cw w c).wireValN x
      (if h : (⟨i.1, by omega⟩ : Fin (cw + w)).1 < cw then
        (mulConst_C1 cw w c).outIdx ⟨i.1, h⟩
       else 2 + (i.1 - cw))) = (constBitsDAG cw c).outputsVal Fin.elim0 := by
    ext i
    simp only [i.2, ↓reduceDIte, wireValN_out]
    unfold mulConst_C1
    rw [callSub_outputsVal, constBitsDAG_outputsVal_any]
  have hb : (fun j : Fin w => (mulConst_C1 cw w c).wireValN x
      (if h : (⟨cw + j.1, by omega⟩ : Fin (cw + w)).1 < cw then
        (mulConst_C1 cw w c).outIdx ⟨cw + j.1, h⟩
       else 2 + (cw + j.1 - cw))) = x := by
    ext j
    have hn : ¬ (cw + j.1 < cw) := by omega
    simp only [hn, ↓reduceDIte]
    exact wireValN_eq_in _ x (2 + (cw + j.1 - cw)) j (by omega)
  rw [ha, hb, constBitsDAG_outputsVal]

attribute [irreducible] mulConst_C1 mulConstDAG

private def reduce65_C1 (δ : ℕ) : CheckedDAG 65 65 :=
  (emptyDAG 65).callSub (constBitsDAG 65 (2 ^ 64 - δ)) Fin.elim0 (fun j => Fin.elim0 j)

private def reduce65_C2 (δ : ℕ) : CheckedDAG 65 66 :=
  (reduce65_C1 δ).callSub (subBorrowDAG 65)
    (fun i => if hi : i.1 < 65 then 2 + i.1 else (reduce65_C1 δ).outIdx ⟨i.1 - 65, by have := i.2; omega⟩)
    (fun i => by
      have := i.2
      split_ifs with hi
      · simp only [reduce65_C1, callSub_nGates, emptyDAG_nGates, constBitsDAG_nGates]; omega
      · exact (reduce65_C1 δ).outIdx_lt ⟨i.1 - 65, by omega⟩)

@[simp] private lemma reduce65_C1_nGates (δ : ℕ) : (reduce65_C1 δ).nGates = 0 := by
  unfold reduce65_C1; simp only [callSub_nGates, emptyDAG_nGates, constBitsDAG_nGates]

@[simp] private lemma reduce65_C2_nGates (δ : ℕ) : (reduce65_C2 δ).nGates = 390 := by
  unfold reduce65_C2; simp only [callSub_nGates, reduce65_C1_nGates, subBorrowDAG_nGates]

@[simp] private lemma reduce65_C1_nChecks (δ : ℕ) : (reduce65_C1 δ).nChecks = 0 := by
  unfold reduce65_C1; simp only [callSub_nChecks, emptyDAG_nChecks, constBitsDAG_nChecks]

@[simp] private lemma reduce65_C2_nChecks (δ : ℕ) : (reduce65_C2 δ).nChecks = 0 := by
  unfold reduce65_C2; simp only [callSub_nChecks, reduce65_C1_nChecks, subBorrowDAG_nChecks]

@[simp] private lemma reduce65_C1_checksHold (δ : ℕ) (x : Fin 65 → Bool) :
    (reduce65_C1 δ).checksHold x = true := by
  unfold reduce65_C1; simp only [callSub_checksHold, emptyDAG_checksHold, constBitsDAG_checksHold]; rfl

@[simp] private lemma reduce65_C2_checksHold (δ : ℕ) (x : Fin 65 → Bool) :
    (reduce65_C2 δ).checksHold x = true := by
  unfold reduce65_C2; simp only [callSub_checksHold, reduce65_C1_checksHold, subBorrowDAG_checksHold]; rfl

/-- Single conditional subtraction reducing a 65-bit value `< 2 * (2^64 - δ)` modulo `2^64 - δ`
(`582 = 390 + 192` gates). -/
def reduce65_pm64_DAG (δ : ℕ) : CheckedDAG 65 64 :=
  (reduce65_C2 δ).callSub (muxDAG 64)
    (fun i =>
      if h0 : i.1 = 0 then (reduce65_C2 δ).outIdx ⟨65, by omega⟩
      else if h1 : i.1 < 65 then (reduce65_C2 δ).outIdx ⟨i.1 - 1, by omega⟩
      else 2 + (i.1 - 65))
    (fun i => by
      have := i.2
      split_ifs
      · exact (reduce65_C2 δ).outIdx_lt ⟨65, by omega⟩
      · exact (reduce65_C2 δ).outIdx_lt ⟨i.1 - 1, by omega⟩
      · simp only [reduce65_C2_nGates]; omega)

@[simp] lemma reduce65_pm64_DAG_nGates (δ : ℕ) : (reduce65_pm64_DAG δ).nGates = 582 := by
  unfold reduce65_pm64_DAG; simp only [callSub_nGates, reduce65_C2_nGates, muxDAG_nGates]

@[simp] lemma reduce65_pm64_DAG_nChecks (δ : ℕ) : (reduce65_pm64_DAG δ).nChecks = 0 := by
  unfold reduce65_pm64_DAG; simp only [callSub_nChecks, reduce65_C2_nChecks, muxDAG_nChecks]

@[simp] lemma reduce65_pm64_DAG_checksHold (δ : ℕ) (x : Fin 65 → Bool) :
    (reduce65_pm64_DAG δ).checksHold x = true := by
  unfold reduce65_pm64_DAG
  simp only [callSub_checksHold, reduce65_C2_checksHold, muxDAG_checksHold, Bool.and_self]

theorem reduce65_pm64_DAG_spec {δ : ℕ} (hδ : 0 < δ ∧ δ < 1024) (x : Fin 65 → Bool)
    (hx : bitVecVal x < 2 * (2 ^ 64 - δ)) :
    bitVecVal ((reduce65_pm64_DAG δ).outputsVal x) = bitVecVal x % (2 ^ 64 - δ) := by
  set M := 2 ^ 64 - δ
  have h1024 : 1024 < 2 ^ 64 := by norm_num
  have hM_lt64 : M < 2 ^ 64 := by dsimp [M]; omega
  have hM_pos : 0 < M := by dsimp [M]; omega
  let sbArg : Fin (65 + 65) → Bool := fun i =>
    if hi : i.1 < 65 then x ⟨i.1, hi⟩
    else ((constBitsDAG 65 M).outputsVal Fin.elim0) ⟨i.1 - 65, by have := i.2; omega⟩
  have hC1_out : ∀ k : Fin 65,
      (reduce65_C1 δ).wireValN x ((reduce65_C1 δ).outIdx k) =
        (constBitsDAG 65 M).outputsVal Fin.elim0 k := by
    intro k
    rw [wireValN_out]
    unfold reduce65_C1
    rw [callSub_outputsVal, constBitsDAG_outputsVal_any]
  have hC2_arg : (fun i : Fin (65 + 65) => (reduce65_C1 δ).wireValN x
      (if hi : i.1 < 65 then 2 + i.1 else (reduce65_C1 δ).outIdx ⟨i.1 - 65, by have := i.2; omega⟩)) =
      sbArg := by
    ext i; have := i.2; dsimp only [sbArg]
    split_ifs with hi
    · exact wireValN_eq_in _ x (2 + i.1) ⟨i.1, hi⟩ rfl
    · exact hC1_out ⟨i.1 - 65, by omega⟩
  have hC2_out : (reduce65_C2 δ).outputsVal x = (subBorrowDAG 65).outputsVal sbArg := by
    unfold reduce65_C2; rw [callSub_outputsVal, hC2_arg]
  have ha_eq : bitVecVal (fun i : Fin 65 => sbArg ⟨i.1, by omega⟩) = bitVecVal x := by
    congr 1; ext i; simp [sbArg, i.2]
  have hb_eq : bitVecVal (fun j : Fin 65 => sbArg ⟨65 + j.1, by omega⟩) = M := by
    have hfn : (fun j : Fin 65 => sbArg ⟨65 + j.1, by omega⟩) =
        (constBitsDAG 65 M).outputsVal Fin.elim0 := by
      ext j
      have hn : ¬ (65 + j.1 < 65) := by omega
      simp only [sbArg, hn, ↓reduceDIte]
      exact congrArg ((constBitsDAG 65 M).outputsVal Fin.elim0) (Fin.ext (by dsimp only; omega))
    rw [hfn, constBitsDAG_outputsVal]
    exact Nat.mod_eq_of_lt (lt_trans hM_lt64 (by norm_num))
  have hsb := subBorrowDAG_spec 65 sbArg
  rw [ha_eq, hb_eq] at hsb
  have hnoBorrow : ((subBorrowDAG 65).outputsVal sbArg ⟨65, by omega⟩ = true) ↔ M ≤ bitVecVal x :=
    hsb.2.1
  let muxArg : Fin (1 + 64 + 64) → Bool := fun i =>
    if h0 : i.1 = 0 then (subBorrowDAG 65).outputsVal sbArg ⟨65, by omega⟩
    else if h1 : i.1 < 65 then (subBorrowDAG 65).outputsVal sbArg ⟨i.1 - 1, by omega⟩
    else x ⟨i.1 - 65, by have := i.2; omega⟩
  have hm_arg : (fun i : Fin (1 + 64 + 64) => (reduce65_C2 δ).wireValN x
      (if h0 : i.1 = 0 then (reduce65_C2 δ).outIdx ⟨65, by omega⟩
       else if h1 : i.1 < 65 then (reduce65_C2 δ).outIdx ⟨i.1 - 1, by omega⟩
       else 2 + (i.1 - 65))) = muxArg := by
    ext i; have := i.2; dsimp only [muxArg]
    split_ifs with h0 h1
    · rw [wireValN_out, hC2_out]
    · rw [wireValN_out, hC2_out]
    · exact wireValN_eq_in _ x (2 + (i.1 - 65)) ⟨i.1 - 65, by omega⟩ rfl
  have hout : (reduce65_pm64_DAG δ).outputsVal x = (muxDAG 64).outputsVal muxArg := by
    unfold reduce65_pm64_DAG
    rw [callSub_outputsVal, hm_arg]
  rw [hout, muxDAG_bitVecVal]
  by_cases hle : M ≤ bitVecVal x
  · have hsel : muxArg 0 = true := hnoBorrow.mpr hle
    rw [hsel, ite_eq_left rfl]
    have hsub := hsb.2.2 hle
    have hdiff65_lt : bitVecVal (fun i : Fin 65 => (subBorrowDAG 65).outputsVal sbArg ⟨i.1, by omega⟩) < 2 ^ 64 := by
      rw [hsub]; exact lt_trans (by omega) hM_lt64
    have hlo := bitVecVal_head_eq_of_top_false hdiff65_lt
    have hmux_eq : (fun i : Fin 64 => muxArg ⟨1 + i.1, by omega⟩) =
        (fun i : Fin 64 => (subBorrowDAG 65).outputsVal sbArg ⟨i.1, by omega⟩) := by
      ext i
      have hn0 : 1 + i.1 ≠ 0 := by omega
      have h1 : 1 + i.1 < 65 := by omega
      simp only [muxArg, hn0, h1, ↓reduceDIte]
      exact congrArg ((subBorrowDAG 65).outputsVal sbArg) (Fin.ext (by dsimp only; omega))
    rw [hmux_eq]
    have hcast_eq : (fun i : Fin 64 => (subBorrowDAG 65).outputsVal sbArg ⟨i.1, by omega⟩) =
        (fun i : Fin 64 => ((fun j : Fin 65 => (subBorrowDAG 65).outputsVal sbArg ⟨j.1, by omega⟩) i.castSucc)) := rfl
    rw [hcast_eq, hlo, hsub]
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  · have hsel : muxArg 0 = false := by
      cases hc : muxArg 0
      · rfl
      · exact absurd (hnoBorrow.mp hc) hle
    rw [hsel, ite_eq_right Bool.false_ne_true]
    have hx_lt_M : bitVecVal x < M := Nat.lt_of_not_le hle
    have hx_lt_64 : bitVecVal x < 2 ^ 64 := lt_trans hx_lt_M hM_lt64
    have hlo := bitVecVal_head_eq_of_top_false hx_lt_64
    have hmux_eq : (fun i : Fin 64 => muxArg ⟨1 + 64 + i.1, by omega⟩) =
        (fun i : Fin 64 => x i.castSucc) := by
      ext i
      have hn0 : 1 + 64 + i.1 ≠ 0 := by omega
      have hnot1 : ¬ (1 + 64 + i.1 < 65) := by omega
      simp only [muxArg, hn0, hnot1, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp only [Fin.val_castSucc]; omega))
    rw [hmux_eq, hlo, Nat.mod_eq_of_lt hx_lt_M]

attribute [irreducible] reduce65_C1 reduce65_C2 reduce65_pm64_DAG

private def mod128_C1 (δ : ℕ) : CheckedDAG 128 74 :=
  (emptyDAG 128).callSub (mulConstDAG 10 64 δ) (fun i => 2 + (64 + i.1))
    (fun i => by simp only [emptyDAG_nGates]; have := i.2; omega)

private def mod128_C2 (δ : ℕ) : CheckedDAG 128 75 :=
  (mod128_C1 δ).callSub (addDAG 74)
    (fun i =>
      if _h1 : i.1 < 64 then 2 + i.1
      else if _h2 : i.1 < 74 then 0
      else (mod128_C1 δ).outIdx ⟨i.1 - 74, by have := i.2; omega⟩)
    (fun i => by
      have := i.2
      split_ifs
      · simp only [mod128_C1, callSub_nGates, emptyDAG_nGates, mulConstDAG_nGates]; omega
      · omega
      · exact (mod128_C1 δ).outIdx_lt ⟨i.1 - 74, by omega⟩)

private def mod128_C3 (δ : ℕ) : CheckedDAG 128 21 :=
  (mod128_C2 δ).callSub (mulConstDAG 10 11 δ) (fun i => (mod128_C2 δ).outIdx ⟨64 + i.1, by omega⟩)
    (fun i => (mod128_C2 δ).outIdx_lt ⟨64 + i.1, by omega⟩)

private def mod128_C4_arg (δ : ℕ) (i : Fin (64 + 64)) : ℕ :=
  if _h1 : i.1 < 64 then (mod128_C2 δ).outIdx ⟨i.1, by omega⟩
  else if _h2 : i.1 < 64 + 21 then (mod128_C3 δ).outIdx ⟨i.1 - 64, by have := i.2; omega⟩
  else 0

private def mod128_C4 (δ : ℕ) : CheckedDAG 128 65 :=
  (mod128_C3 δ).callSub (addDAG 64) (mod128_C4_arg δ)
    (fun i => by
      have := i.2; dsimp only [mod128_C4_arg]; split_ifs
      · exact Nat.lt_of_lt_of_le ((mod128_C2 δ).outIdx_lt ⟨i.1, by omega⟩)
          (by simp only [mod128_C3, callSub_nGates]; omega)
      · exact (mod128_C3 δ).outIdx_lt ⟨i.1 - 64, by omega⟩
      · omega)

@[simp] private lemma mod128_C1_nGates (δ : ℕ) : (mod128_C1 δ).nGates = 3840 := by
  unfold mod128_C1; simp only [callSub_nGates, emptyDAG_nGates, mulConstDAG_nGates]
@[simp] private lemma mod128_C2_nGates (δ : ℕ) : (mod128_C2 δ).nGates = 4210 := by
  unfold mod128_C2; simp only [callSub_nGates, mod128_C1_nGates, addDAG_nGates]
@[simp] private lemma mod128_C3_nGates (δ : ℕ) : (mod128_C3 δ).nGates = 4870 := by
  unfold mod128_C3; simp only [callSub_nGates, mod128_C2_nGates, mulConstDAG_nGates]
@[simp] private lemma mod128_C4_nGates (δ : ℕ) : (mod128_C4 δ).nGates = 5190 := by
  unfold mod128_C4; simp only [callSub_nGates, mod128_C3_nGates, addDAG_nGates]

@[simp] private lemma mod128_C1_nChecks (δ : ℕ) : (mod128_C1 δ).nChecks = 0 := by
  unfold mod128_C1; simp only [callSub_nChecks, emptyDAG_nChecks, mulConstDAG_nChecks]
@[simp] private lemma mod128_C2_nChecks (δ : ℕ) : (mod128_C2 δ).nChecks = 0 := by
  unfold mod128_C2; simp only [callSub_nChecks, mod128_C1_nChecks, addDAG_nChecks]
@[simp] private lemma mod128_C3_nChecks (δ : ℕ) : (mod128_C3 δ).nChecks = 0 := by
  unfold mod128_C3; simp only [callSub_nChecks, mod128_C2_nChecks, mulConstDAG_nChecks]
@[simp] private lemma mod128_C4_nChecks (δ : ℕ) : (mod128_C4 δ).nChecks = 0 := by
  unfold mod128_C4; simp only [callSub_nChecks, mod128_C3_nChecks, addDAG_nChecks]

@[simp] private lemma mod128_C1_checksHold (δ : ℕ) (x : Fin 128 → Bool) : (mod128_C1 δ).checksHold x = true := by
  unfold mod128_C1; simp only [callSub_checksHold, emptyDAG_checksHold, mulConstDAG_checksHold]; rfl
@[simp] private lemma mod128_C2_checksHold (δ : ℕ) (x : Fin 128 → Bool) : (mod128_C2 δ).checksHold x = true := by
  unfold mod128_C2; simp only [callSub_checksHold, mod128_C1_checksHold, addDAG_checksHold]; rfl
@[simp] private lemma mod128_C3_checksHold (δ : ℕ) (x : Fin 128 → Bool) : (mod128_C3 δ).checksHold x = true := by
  unfold mod128_C3; simp only [callSub_checksHold, mod128_C2_checksHold, mulConstDAG_checksHold]; rfl
@[simp] private lemma mod128_C4_checksHold (δ : ℕ) (x : Fin 128 → Bool) : (mod128_C4 δ).checksHold x = true := by
  unfold mod128_C4; simp only [callSub_checksHold, mod128_C3_checksHold, addDAG_checksHold]; rfl

/-- Exact 2-fold 128-to-64 pseudo-Mersenne reducer modulo `2^64 - δ` (`0 < δ < 1024`)
in `5,772 = 3840 + 370 + 660 + 320 + 582` gates. -/
def mod128_pm64_DAG (δ : ℕ) : CheckedDAG 128 64 :=
  (mod128_C4 δ).callSub (reduce65_pm64_DAG δ) (mod128_C4 δ).outIdx (fun i => (mod128_C4 δ).outIdx_lt i)

@[simp] lemma mod128_pm64_DAG_nGates (δ : ℕ) : (mod128_pm64_DAG δ).nGates = 5772 := by
  unfold mod128_pm64_DAG
  simp only [callSub_nGates, mod128_C4_nGates, reduce65_pm64_DAG_nGates]

@[simp] lemma mod128_pm64_DAG_nChecks (δ : ℕ) : (mod128_pm64_DAG δ).nChecks = 0 := by
  unfold mod128_pm64_DAG
  simp only [callSub_nChecks, mod128_C4_nChecks, reduce65_pm64_DAG_nChecks]

@[simp] lemma mod128_pm64_DAG_checksHold (δ : ℕ) (x : Fin 128 → Bool) :
    (mod128_pm64_DAG δ).checksHold x = true := by
  unfold mod128_pm64_DAG
  simp only [callSub_checksHold, mod128_C4_checksHold, reduce65_pm64_DAG_checksHold, Bool.and_self]

theorem mod128_pm64_DAG_spec {δ : ℕ} (hδ : 0 < δ ∧ δ < 1024) (x : Fin 128 → Bool) :
    bitVecVal ((mod128_pm64_DAG δ).outputsVal x) = bitVecVal x % (2 ^ 64 - δ) := by
  set M := 2 ^ 64 - δ
  have h1024 : 1024 < 2 ^ 64 := by norm_num
  have hM_pos : 0 < M := by dsimp [M]; omega
  let x64 : Fin (64 + 64) → Bool := fun i => x ⟨i.1, i.2⟩
  let loVec : Fin 64 → Bool := fun i => x ⟨i.1, by omega⟩
  let hiVec : Fin 64 → Bool := fun i => x ⟨64 + i.1, by omega⟩
  let lo := bitVecVal loVec
  let hi := bitVecVal hiVec
  have hlo_lt : lo < 2 ^ 64 := bitVecVal_lt loVec
  have hhi_lt : hi < 2 ^ 64 := bitVecVal_lt hiVec
  have hx_eq : bitVecVal x = lo + 2 ^ 64 * hi := by
    have hs := bitVecVal_split x64
    have hx64 : bitVecVal x = bitVecVal x64 := rfl
    rw [hx64, hs]
  have hδ10 : δ % 2 ^ 10 = δ := Nat.mod_eq_of_lt (show δ < 2 ^ 10 by omega)
  have hC1 : bitVecVal ((mod128_C1 δ).outputsVal x) = δ * hi := by
    unfold mod128_C1; rw [callSub_outputsVal, mulConstDAG_spec, hδ10]
    exact congrArg (δ * ·) (congrArg bitVecVal (funext fun i =>
      wireValN_eq_in _ x _ ⟨64 + i.1, by omega⟩ rfl))
  have hC2_val : bitVecVal ((mod128_C2 δ).outputsVal x) = lo + δ * hi := by
    unfold mod128_C2; rw [callSub_outputsVal, addDAG_spec]
    have ha : bitVecVal (fun i : Fin 74 => (mod128_C1 δ).wireValN x
        (if _h1 : (⟨i.1, by omega⟩ : Fin (74 + 74)).1 < 64 then 2 + i.1
         else if _h2 : i.1 < 74 then 0
         else (mod128_C1 δ).outIdx ⟨i.1 - 74, by omega⟩)) = lo := by
      have harg : (fun i : Fin 74 => (mod128_C1 δ).wireValN x
          (if _h1 : i.1 < 64 then 2 + i.1
           else if _h2 : i.1 < 74 then 0
           else (mod128_C1 δ).outIdx ⟨i.1 - 74, by omega⟩)) =
          (fun i : Fin 74 => if h1 : i.1 < 64 then loVec ⟨i.1, h1⟩ else false) := by
        ext i; have := i.2
        by_cases h1 : i.1 < 64
        · simp only [h1, ↓reduceDIte]; exact wireValN_eq_in _ x (2 + i.1) ⟨i.1, by omega⟩ rfl
        · have h2 : i.1 < 74 := i.2
          simp only [h1, h2, ↓reduceDIte]; exact wireValN_const0 _ _
      rw [harg, bitVecVal_zeroExtend (by omega : 64 ≤ 74) loVec]
    have hb : bitVecVal (fun j : Fin 74 => (mod128_C1 δ).wireValN x
        (if _h1 : (⟨74 + j.1, by omega⟩ : Fin (74 + 74)).1 < 64 then 2 + (74 + j.1)
         else if _h2 : 74 + j.1 < 74 then 0
         else (mod128_C1 δ).outIdx ⟨74 + j.1 - 74, by omega⟩)) = δ * hi := by
      rw [← hC1]
      refine congrArg bitVecVal (funext fun j => ?_)
      have hn1 : ¬ (74 + j.1 < 64) := by omega
      have hn2 : ¬ (74 + j.1 < 74) := by omega
      simp only [hn1, hn2, ↓reduceDIte, wireValN_out]
      exact congrArg ((mod128_C1 δ).outputsVal x) (Fin.ext (by dsimp only; omega))
    rw [ha, hb]
  let s1 := (mod128_C2 δ).outputsVal x
  let s1_75 : Fin (64 + 11) → Bool := fun i => s1 ⟨i.1, i.2⟩
  let s1_lo : Fin 64 → Bool := fun i => s1 ⟨i.1, by omega⟩
  let s1_hi : Fin 11 → Bool := fun i => s1 ⟨64 + i.1, by omega⟩
  have hs1_split : bitVecVal s1 = bitVecVal s1_lo + 2 ^ 64 * bitVecVal s1_hi :=
    bitVecVal_split s1_75
  have hC3 : bitVecVal ((mod128_C3 δ).outputsVal x) = δ * bitVecVal s1_hi := by
    unfold mod128_C3; rw [callSub_outputsVal, mulConstDAG_spec, hδ10]
    exact congrArg (δ * ·) (congrArg bitVecVal (funext fun i =>
      wireValN_out (mod128_C2 δ) x ⟨64 + i.1, by omega⟩))
  have hC4 : bitVecVal ((mod128_C4 δ).outputsVal x) = bitVecVal s1_lo + δ * bitVecVal s1_hi := by
    unfold mod128_C4; rw [callSub_outputsVal, addDAG_spec]
    have ha : bitVecVal (fun i : Fin 64 => (mod128_C3 δ).wireValN x
        (mod128_C4_arg δ ⟨i.1, by omega⟩)) = bitVecVal s1_lo := by
      refine congrArg bitVecVal (funext fun i => ?_)
      dsimp only [mod128_C4_arg]
      simp only [i.2, ↓reduceDIte]
      rw [show (mod128_C3 δ).wireValN x ((mod128_C2 δ).outIdx ⟨i.1, by omega⟩) =
          (mod128_C2 δ).wireValN x ((mod128_C2 δ).outIdx ⟨i.1, by omega⟩) from
          (mod128_C2 δ).callSub_wireValN_of ((mod128_C2 δ).outIdx_lt _), wireValN_out]
    have hb : bitVecVal (fun j : Fin 64 => (mod128_C3 δ).wireValN x
        (mod128_C4_arg δ ⟨64 + j.1, by omega⟩)) = δ * bitVecVal s1_hi := by
      have harg : (fun j : Fin 64 => (mod128_C3 δ).wireValN x
          (mod128_C4_arg δ ⟨64 + j.1, by omega⟩)) =
          (fun j : Fin 64 => if hj : j.1 < 21 then (mod128_C3 δ).outputsVal x ⟨j.1, hj⟩ else false) := by
        ext j
        dsimp only [mod128_C4_arg]
        by_cases hj : j.1 < 21
        · have h1 : ¬ ((⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64) := by dsimp only; omega
          have h2 : (⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64 + 21 := by dsimp only; omega
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2),
              dite_eq_left_of_eq_true (eq_true hj), wireValN_out]
          exact congrArg ((mod128_C3 δ).outputsVal x) (Fin.ext (by dsimp only; omega))
        · have h1 : ¬ ((⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64) := by dsimp only; omega
          have h2 : ¬ ((⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64 + 21) := by dsimp only; omega
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
              dite_eq_right_of_eq_false (eq_false hj), wireValN_const0]
      rw [harg, bitVecVal_zeroExtend (by omega : 21 ≤ 64) ((mod128_C3 δ).outputsVal x), hC3]
    rw [ha, hb]
  have hs1_hi_lt : bitVecVal s1_hi < 1024 := by
    have hδ_le : δ ≤ 1023 := by omega
    have hmul_le : δ * hi ≤ 1023 * hi := Nat.mul_le_mul_right hi hδ_le
    have h2p64 : (2 ^ 64 : ℕ) = 18446744073709551616 := by norm_num
    rw [hC2_val] at hs1_split
    omega
  have hs2_lt : bitVecVal ((mod128_C4 δ).outputsVal x) < 2 * M := by
    have hδ_le : δ ≤ 1023 := by omega
    have hs1_hi_le : bitVecVal s1_hi ≤ 1023 := by omega
    have hmul_le : δ * bitVecVal s1_hi ≤ 1023 * 1023 := Nat.mul_le_mul hδ_le hs1_hi_le
    have hlo1_lt : bitVecVal s1_lo < 2 ^ 64 := bitVecVal_lt s1_lo
    have h2p64 : (2 ^ 64 : ℕ) = 18446744073709551616 := by norm_num
    rw [hC4]; dsimp [M]; omega
  have hout : (mod128_pm64_DAG δ).outputsVal x = (reduce65_pm64_DAG δ).outputsVal ((mod128_C4 δ).outputsVal x) := by
    unfold mod128_pm64_DAG
    rw [callSub_outputsVal]
    exact congrArg (reduce65_pm64_DAG δ).outputsVal (funext fun i => wireValN_out (mod128_C4 δ) x i)
  rw [hout, reduce65_pm64_DAG_spec hδ ((mod128_C4 δ).outputsVal x) hs2_lt]
  have h2p64_zmod : ((2 ^ 64 : ℕ) : ZMod M) = (δ : ZMod M) := mod64_congr_delta hδ
  have hz : ((bitVecVal ((mod128_C4 δ).outputsVal x) : ℕ) : ZMod M) = ((bitVecVal x : ℕ) : ZMod M) := by
    rw [hC4, hx_eq]
    simp only [Nat.cast_add, Nat.cast_mul, h2p64_zmod]
    have hs1_z : ((bitVecVal s1_lo : ℕ) : ZMod M) + (δ : ZMod M) * (bitVecVal s1_hi : ZMod M) =
        ((bitVecVal s1 : ℕ) : ZMod M) := by
      rw [hs1_split]
      simp only [Nat.cast_add, Nat.cast_mul, h2p64_zmod]
    rw [hs1_z, hC2_val]
    simp only [Nat.cast_add, Nat.cast_mul]
  exact zmod_natCast_eq_of_lt hM_pos (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) (by
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    exact hz)

attribute [irreducible] mod128_C1 mod128_C2 mod128_C3 mod128_C4 mod128_pm64_DAG

private def modAdd64_C1 : CheckedDAG 128 65 :=
  (emptyDAG 128).callSub (addDAG 64) (fun i => 2 + i.1)
    (fun i => by simp only [emptyDAG_nGates]; have := i.2; omega)

@[simp] private lemma modAdd64_C1_nGates : modAdd64_C1.nGates = 320 := by
  unfold modAdd64_C1; simp only [callSub_nGates, emptyDAG_nGates, addDAG_nGates]
@[simp] private lemma modAdd64_C1_nChecks : modAdd64_C1.nChecks = 0 := by
  unfold modAdd64_C1; simp only [callSub_nChecks, emptyDAG_nChecks, addDAG_nChecks]
@[simp] private lemma modAdd64_C1_checksHold (x : Fin 128 → Bool) : modAdd64_C1.checksHold x = true := by
  unfold modAdd64_C1; simp only [callSub_checksHold, emptyDAG_checksHold, addDAG_checksHold]; rfl

/-- 64-bit modular adder modulo `2^64 - δ` in `902 = 320 + 582` gates. -/
def modAdd64_DAG (δ : ℕ) : CheckedDAG (64 + 64) 64 :=
  modAdd64_C1.callSub (reduce65_pm64_DAG δ) modAdd64_C1.outIdx (fun i => modAdd64_C1.outIdx_lt i)

@[simp] lemma modAdd64_DAG_nGates (δ : ℕ) : (modAdd64_DAG δ).nGates = 902 := by
  unfold modAdd64_DAG; simp only [callSub_nGates, modAdd64_C1_nGates, reduce65_pm64_DAG_nGates]
@[simp] lemma modAdd64_DAG_nChecks (δ : ℕ) : (modAdd64_DAG δ).nChecks = 0 := by
  unfold modAdd64_DAG; simp only [callSub_nChecks, modAdd64_C1_nChecks, reduce65_pm64_DAG_nChecks]

@[simp] lemma modAdd64_DAG_checksHold (δ : ℕ) (x : Fin (64 + 64) → Bool) :
    (modAdd64_DAG δ).checksHold x = true := by
  unfold modAdd64_DAG
  simp only [callSub_checksHold, modAdd64_C1_checksHold, reduce65_pm64_DAG_checksHold, Bool.and_self]

theorem modAdd64_DAG_spec {δ : ℕ} (hδ : 0 < δ ∧ δ < 1024) (x : Fin (64 + 64) → Bool)
    (ha : bitVecVal (fun i : Fin 64 => x ⟨i.1, by omega⟩) < 2 ^ 64 - δ)
    (hb : bitVecVal (fun j : Fin 64 => x ⟨64 + j.1, by omega⟩) < 2 ^ 64 - δ) :
    bitVecVal ((modAdd64_DAG δ).outputsVal x) =
      (bitVecVal (fun i : Fin 64 => x ⟨i.1, by omega⟩) +
       bitVecVal (fun j : Fin 64 => x ⟨64 + j.1, by omega⟩)) % (2 ^ 64 - δ) := by
  unfold modAdd64_DAG
  rw [callSub_outputsVal]
  have harg : (fun i : Fin 65 => modAdd64_C1.wireValN x (modAdd64_C1.outIdx i)) =
      (addDAG 64).outputsVal x := by
    ext i; rw [wireValN_out]
    unfold modAdd64_C1; rw [callSub_outputsVal]
    congr 1; ext k; exact wireValN_eq_in _ x (2 + k.1) k rfl
  rw [harg, reduce65_pm64_DAG_spec hδ _ (by rw [addDAG_spec]; omega), addDAG_spec]

attribute [irreducible] modAdd64_C1 modAdd64_DAG

private def modSub64_C1 : CheckedDAG 128 65 :=
  (emptyDAG 128).callSub (subBorrowDAG 64) (fun i => 2 + i.1)
    (fun i => by simp only [emptyDAG_nGates]; have := i.2; omega)

private def modSub64_C2 (δ : ℕ) : CheckedDAG 128 64 :=
  modSub64_C1.callSub (constBitsDAG 64 δ) Fin.elim0 (fun j => Fin.elim0 j)

private def modSub64_C3 (δ : ℕ) : CheckedDAG 128 65 :=
  (modSub64_C2 δ).callSub (subBorrowDAG 64)
    (fun i => if _hi : i.1 < 64 then modSub64_C1.outIdx ⟨i.1, by omega⟩
      else (modSub64_C2 δ).outIdx ⟨i.1 - 64, by have := i.2; omega⟩)
    (fun i => by
      have := i.2; split_ifs
      · exact Nat.lt_of_lt_of_le (modSub64_C1.outIdx_lt ⟨i.1, by omega⟩)
          (by simp only [modSub64_C2, callSub_nGates]; omega)
      · exact (modSub64_C2 δ).outIdx_lt ⟨i.1 - 64, by omega⟩)

@[simp] private lemma modSub64_C1_nGates : modSub64_C1.nGates = 384 := by
  unfold modSub64_C1; simp only [callSub_nGates, emptyDAG_nGates, subBorrowDAG_nGates]
@[simp] private lemma modSub64_C2_nGates (δ : ℕ) : (modSub64_C2 δ).nGates = 384 := by
  unfold modSub64_C2; simp only [callSub_nGates, modSub64_C1_nGates, constBitsDAG_nGates]
@[simp] private lemma modSub64_C3_nGates (δ : ℕ) : (modSub64_C3 δ).nGates = 768 := by
  unfold modSub64_C3; simp only [callSub_nGates, modSub64_C2_nGates, subBorrowDAG_nGates]

@[simp] private lemma modSub64_C1_nChecks : modSub64_C1.nChecks = 0 := by
  unfold modSub64_C1; simp only [callSub_nChecks, emptyDAG_nChecks, subBorrowDAG_nChecks]
@[simp] private lemma modSub64_C2_nChecks (δ : ℕ) : (modSub64_C2 δ).nChecks = 0 := by
  unfold modSub64_C2; simp only [callSub_nChecks, modSub64_C1_nChecks, constBitsDAG_nChecks]
@[simp] private lemma modSub64_C3_nChecks (δ : ℕ) : (modSub64_C3 δ).nChecks = 0 := by
  unfold modSub64_C3; simp only [callSub_nChecks, modSub64_C2_nChecks, subBorrowDAG_nChecks]

@[simp] private lemma modSub64_C1_checksHold (x : Fin 128 → Bool) : modSub64_C1.checksHold x = true := by
  unfold modSub64_C1; simp only [callSub_checksHold, emptyDAG_checksHold, subBorrowDAG_checksHold]; rfl
@[simp] private lemma modSub64_C2_checksHold (δ : ℕ) (x : Fin 128 → Bool) : (modSub64_C2 δ).checksHold x = true := by
  unfold modSub64_C2; simp only [callSub_checksHold, modSub64_C1_checksHold, constBitsDAG_checksHold]; rfl
@[simp] private lemma modSub64_C3_checksHold (δ : ℕ) (x : Fin 128 → Bool) : (modSub64_C3 δ).checksHold x = true := by
  unfold modSub64_C3; simp only [callSub_checksHold, modSub64_C2_checksHold, subBorrowDAG_checksHold]; rfl

/-- 64-bit modular subtractor modulo `2^64 - δ` in `960 = 384 + 384 + 192` gates. -/
def modSub64_DAG (δ : ℕ) : CheckedDAG (64 + 64) 64 :=
  (modSub64_C3 δ).callSub (muxDAG 64)
    (fun i =>
      if _h0 : i.1 = 0 then modSub64_C1.outIdx ⟨64, by omega⟩
      else if _h1 : i.1 < 65 then modSub64_C1.outIdx ⟨i.1 - 1, by omega⟩
      else (modSub64_C3 δ).outIdx ⟨i.1 - 65, by have := i.2; omega⟩)
    (fun i => by
      have := i.2; split_ifs
      · exact Nat.lt_of_lt_of_le (modSub64_C1.outIdx_lt ⟨64, by omega⟩)
          (by simp only [modSub64_C3_nGates, modSub64_C1_nGates]; omega)
      · exact Nat.lt_of_lt_of_le (modSub64_C1.outIdx_lt ⟨i.1 - 1, by omega⟩)
          (by simp only [modSub64_C3_nGates, modSub64_C1_nGates]; omega)
      · exact (modSub64_C3 δ).outIdx_lt ⟨i.1 - 65, by omega⟩)

@[simp] lemma modSub64_DAG_nGates (δ : ℕ) : (modSub64_DAG δ).nGates = 960 := by
  unfold modSub64_DAG
  simp only [callSub_nGates, modSub64_C3_nGates, muxDAG_nGates]

@[simp] lemma modSub64_DAG_nChecks (δ : ℕ) : (modSub64_DAG δ).nChecks = 0 := by
  unfold modSub64_DAG
  simp only [callSub_nChecks, modSub64_C3_nChecks, muxDAG_nChecks]

@[simp] lemma modSub64_DAG_checksHold (δ : ℕ) (x : Fin (64 + 64) → Bool) :
    (modSub64_DAG δ).checksHold x = true := by
  unfold modSub64_DAG
  simp only [callSub_checksHold, modSub64_C3_checksHold, muxDAG_checksHold, Bool.and_self]

theorem modSub64_DAG_spec {δ : ℕ} (hδ : 0 < δ ∧ δ < 1024) (x : Fin (64 + 64) → Bool)
    (ha : bitVecVal (fun i : Fin 64 => x ⟨i.1, by omega⟩) < 2 ^ 64 - δ)
    (hb : bitVecVal (fun j : Fin 64 => x ⟨64 + j.1, by omega⟩) < 2 ^ 64 - δ) :
    let M := 2 ^ 64 - δ
    let a := bitVecVal (fun i : Fin 64 => x ⟨i.1, by omega⟩)
    let b := bitVecVal (fun j : Fin 64 => x ⟨64 + j.1, by omega⟩)
    bitVecVal ((modSub64_DAG δ).outputsVal x) < M ∧
      ((bitVecVal ((modSub64_DAG δ).outputsVal x) : ℕ) : ZMod M) = (a : ZMod M) - (b : ZMod M) := by
  intro M a b
  have h1024 : 1024 < 2 ^ 64 := by norm_num
  have hM_lt64 : M < 2 ^ 64 := by dsimp [M]; omega
  have hC1_out : modSub64_C1.outputsVal x = (subBorrowDAG 64).outputsVal x := by
    unfold modSub64_C1; rw [callSub_outputsVal]
    congr 1; ext i; exact wireValN_eq_in _ x (2 + i.1) i rfl
  let d1 : Fin 64 → Bool := fun i => (subBorrowDAG 64).outputsVal x ⟨i.1, by omega⟩
  have hsb1 := subBorrowDAG_spec 64 x
  change bitVecVal d1 + 2 ^ 64 * ((subBorrowDAG 64).outputsVal x ⟨64, by omega⟩).toNat + b = 2 ^ 64 + a ∧
      ((subBorrowDAG 64).outputsVal x ⟨64, by omega⟩ = true ↔ b ≤ a) ∧
      (b ≤ a → bitVecVal d1 = a - b) at hsb1
  let c3Arg : Fin (64 + 64) → Bool := fun i =>
    if hi : i.1 < 64 then d1 ⟨i.1, hi⟩
    else (constBitsDAG 64 δ).outputsVal Fin.elim0 ⟨i.1 - 64, by have := i.2; omega⟩
  have hC3_arg : (fun i : Fin (64 + 64) => (modSub64_C2 δ).wireValN x
      (if _hi : i.1 < 64 then modSub64_C1.outIdx ⟨i.1, by omega⟩
       else (modSub64_C2 δ).outIdx ⟨i.1 - 64, by have := i.2; omega⟩)) = c3Arg := by
    ext i; have := i.2; dsimp only [c3Arg]
    by_cases hi : i.1 < 64
    · simp only [hi, ↓reduceDIte]
      rw [show (modSub64_C2 δ).wireValN x (modSub64_C1.outIdx ⟨i.1, by omega⟩) =
          modSub64_C1.wireValN x (modSub64_C1.outIdx ⟨i.1, by omega⟩) from
          callSub_wireValN_of (modSub64_C1.outIdx_lt _), wireValN_out, hC1_out]
    · simp only [hi, ↓reduceDIte, wireValN_out]
      unfold modSub64_C2; rw [callSub_outputsVal, constBitsDAG_outputsVal_any]
  have hC3_out : (modSub64_C3 δ).outputsVal x = (subBorrowDAG 64).outputsVal c3Arg := by
    unfold modSub64_C3; rw [callSub_outputsVal, hC3_arg]
  let d2 : Fin 64 → Bool := fun i => (subBorrowDAG 64).outputsVal c3Arg ⟨i.1, by omega⟩
  have hc3_a : bitVecVal (fun i : Fin 64 => c3Arg ⟨i.1, by omega⟩) = bitVecVal d1 := by
    congr 1; ext i; simp [c3Arg, i.2]
  have hc3_b : bitVecVal (fun j : Fin 64 => c3Arg ⟨64 + j.1, by omega⟩) = δ := by
    have hfn : (fun j : Fin 64 => c3Arg ⟨64 + j.1, by omega⟩) = (constBitsDAG 64 δ).outputsVal Fin.elim0 := by
      ext j
      have hn : ¬ (64 + j.1 < 64) := by omega
      simp only [c3Arg, hn, ↓reduceDIte]
      exact congrArg ((constBitsDAG 64 δ).outputsVal Fin.elim0) (Fin.ext (by dsimp only; omega))
    rw [hfn, constBitsDAG_outputsVal]
    exact Nat.mod_eq_of_lt (lt_trans hδ.2 (by norm_num))
  have hsb2 := subBorrowDAG_spec 64 c3Arg
  rw [hc3_a, hc3_b] at hsb2
  let muxArg : Fin (1 + 64 + 64) → Bool := fun i =>
    if h0 : i.1 = 0 then (subBorrowDAG 64).outputsVal x ⟨64, by omega⟩
    else if h1 : i.1 < 65 then d1 ⟨i.1 - 1, by omega⟩
    else d2 ⟨i.1 - 65, by have := i.2; omega⟩
  have hm_arg : (fun i : Fin (1 + 64 + 64) => (modSub64_C3 δ).wireValN x
      (if _h0 : i.1 = 0 then modSub64_C1.outIdx ⟨64, by omega⟩
       else if _h1 : i.1 < 65 then modSub64_C1.outIdx ⟨i.1 - 1, by omega⟩
       else (modSub64_C3 δ).outIdx ⟨i.1 - 65, by have := i.2; omega⟩)) = muxArg := by
    ext i; have := i.2; dsimp only [muxArg]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]
      unfold modSub64_C3
      rw [callSub_wireValN_of (Nat.lt_of_lt_of_le (modSub64_C1.outIdx_lt _)
            (by rw [modSub64_C2_nGates, modSub64_C1_nGates]))]
      unfold modSub64_C2
      rw [callSub_wireValN_of (modSub64_C1.outIdx_lt _), wireValN_out, hC1_out]
    · by_cases h1 : i.1 < 65
      · simp only [h0, h1, ↓reduceDIte]
        unfold modSub64_C3
        rw [callSub_wireValN_of (Nat.lt_of_lt_of_le (modSub64_C1.outIdx_lt _)
              (by rw [modSub64_C2_nGates, modSub64_C1_nGates]))]
        unfold modSub64_C2
        rw [callSub_wireValN_of (modSub64_C1.outIdx_lt _), wireValN_out, hC1_out]
      · simp only [h0, h1, ↓reduceDIte, wireValN_out, hC3_out]; rfl
  have hout : (modSub64_DAG δ).outputsVal x = (muxDAG 64).outputsVal muxArg := by
    unfold modSub64_DAG
    rw [callSub_outputsVal, hm_arg]
  rw [hout, muxDAG_bitVecVal]
  by_cases hle : b ≤ a
  · have hsel : muxArg 0 = true := hsb1.2.1.mpr hle
    rw [hsel, ite_eq_left rfl]
    have hmux_eq : (fun i : Fin 64 => muxArg ⟨1 + i.1, by omega⟩) = d1 := by
      ext i
      have hn0 : 1 + i.1 ≠ 0 := by omega
      have h1 : 1 + i.1 < 65 := by omega
      simp only [muxArg, hn0, h1, ↓reduceDIte]
      exact congrArg ((subBorrowDAG 64).outputsVal x) (Fin.ext (by dsimp only; omega))
    rw [hmux_eq, hsb1.2.2 hle]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub hle]
  · have hsel : muxArg 0 = false := by
      cases hc : muxArg 0
      · rfl
      · exact absurd (hsb1.2.1.mp hc) hle
    rw [hsel, ite_eq_right Bool.false_ne_true]
    have hmux_eq : (fun i : Fin 64 => muxArg ⟨1 + 64 + i.1, by omega⟩) = d2 := by
      ext i
      have hn0 : 1 + 64 + i.1 ≠ 0 := by omega
      have hnot1 : ¬ (1 + 64 + i.1 < 65) := by omega
      simp only [muxArg, hn0, hnot1, ↓reduceDIte]
      exact congrArg ((subBorrowDAG 64).outputsVal c3Arg) (Fin.ext (by dsimp only; omega))
    rw [hmux_eq]
    have hnc : (subBorrowDAG 64).outputsVal x ⟨64, by omega⟩ = false := hsel
    have hd1_val : bitVecVal d1 = 2 ^ 64 + a - b := by
      have hs1 := hsb1.1
      rw [hnc, Bool.toNat_false, mul_zero, add_zero] at hs1
      omega
    have hδ_le_d1 : δ ≤ bitVecVal d1 := by dsimp [M] at hb; omega
    have hd2_val : bitVecVal d2 = M + a - b := by
      have hs2 := hsb2.2.2 hδ_le_d1
      change bitVecVal d2 = bitVecVal d1 - δ at hs2
      rw [hs2, hd1_val]; dsimp [M]; omega
    have hd2_lt : bitVecVal d2 < M := by omega
    refine ⟨hd2_lt, ?_⟩
    have hsum : bitVecVal d2 + b = M + a := by omega
    have hc := congrArg (Nat.cast (R := ZMod M)) hsum
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add] at hc
    exact eq_sub_of_add_eq hc

attribute [irreducible] modSub64_C1 modSub64_C2 modSub64_C3 modSub64_DAG

private def modMul64_C1 : CheckedDAG 128 128 :=
  (emptyDAG 128).callSub (mulDAG 64 64) (fun i => 2 + i.1)
    (fun i => by simp only [emptyDAG_nGates]; have := i.2; omega)

@[simp] private lemma modMul64_C1_nGates : modMul64_C1.nGates = 24576 := by
  unfold modMul64_C1; simp only [callSub_nGates, emptyDAG_nGates, mulDAG_nGates]
@[simp] private lemma modMul64_C1_nChecks : modMul64_C1.nChecks = 0 := by
  unfold modMul64_C1; simp only [callSub_nChecks, emptyDAG_nChecks, mulDAG_nChecks]
@[simp] private lemma modMul64_C1_checksHold (x : Fin 128 → Bool) : modMul64_C1.checksHold x = true := by
  unfold modMul64_C1; simp only [callSub_checksHold, emptyDAG_checksHold, mulDAG_checksHold]; rfl

/-- 64-bit modular multiplier modulo `2^64 - δ` in `30,348 = 24,576 + 5,772` gates. -/
def modMul64_DAG (δ : ℕ) : CheckedDAG (64 + 64) 64 :=
  modMul64_C1.callSub (mod128_pm64_DAG δ) modMul64_C1.outIdx (fun i => modMul64_C1.outIdx_lt i)

@[simp] lemma modMul64_DAG_nGates (δ : ℕ) : (modMul64_DAG δ).nGates = 30348 := by
  unfold modMul64_DAG
  simp only [callSub_nGates, modMul64_C1_nGates, mod128_pm64_DAG_nGates]

@[simp] lemma modMul64_DAG_nChecks (δ : ℕ) : (modMul64_DAG δ).nChecks = 0 := by
  unfold modMul64_DAG
  simp only [callSub_nChecks, modMul64_C1_nChecks, mod128_pm64_DAG_nChecks]

@[simp] lemma modMul64_DAG_checksHold (δ : ℕ) (x : Fin (64 + 64) → Bool) :
    (modMul64_DAG δ).checksHold x = true := by
  unfold modMul64_DAG
  simp only [callSub_checksHold, modMul64_C1_checksHold, mod128_pm64_DAG_checksHold,
    Bool.and_self]

theorem modMul64_DAG_spec {δ : ℕ} (hδ : 0 < δ ∧ δ < 1024) (x : Fin (64 + 64) → Bool) :
    bitVecVal ((modMul64_DAG δ).outputsVal x) =
      (bitVecVal (fun i : Fin 64 => x ⟨i.1, by omega⟩) *
       bitVecVal (fun j : Fin 64 => x ⟨64 + j.1, by omega⟩)) % (2 ^ 64 - δ) := by
  unfold modMul64_DAG
  rw [callSub_outputsVal]
  have harg : (fun i : Fin 128 => modMul64_C1.wireValN x (modMul64_C1.outIdx i)) =
      (mulDAG 64 64).outputsVal x := by
    ext i; rw [wireValN_out]
    unfold modMul64_C1; rw [callSub_outputsVal]
    congr 1; ext k; exact wireValN_eq_in _ x (2 + k.1) k rfl
  rw [harg, mod128_pm64_DAG_spec hδ, mulDAG_spec]

attribute [irreducible] modMul64_C1 modMul64_DAG

/-- Multi-limb `64 * (k + 2)`-bit Horner-style reducer modulo `2^64 - δ`
(`(k + 1) * 5,772` gates, `0` checks). -/
def reduceLimbs_pm64_DAG : (k δ : ℕ) → CheckedDAG (64 * (k + 2)) 64
  | 0, δ => mod128_pm64_DAG δ
  | k + 1, δ =>
    let C0 := emptyDAG (64 * (k + 3))
    let C1 := C0.callSub (reduceLimbs_pm64_DAG k δ) (fun i => 2 + 64 + i.1)
      (fun i => by simp only [C0, emptyDAG_nGates]; have := i.2; omega)
    C1.callSub (mod128_pm64_DAG δ)
      (fun i => if hi : i.1 < 64 then 2 + i.1 else C1.outIdx ⟨i.1 - 64, by have := i.2; omega⟩)
      (fun i => by
        have := i.2; split_ifs with hi
        · simp only [C1, C0, callSub_nGates, emptyDAG_nGates]; omega
        · exact C1.outIdx_lt ⟨i.1 - 64, by omega⟩)

@[simp] lemma reduceLimbs_pm64_DAG_nGates (k δ : ℕ) :
    (reduceLimbs_pm64_DAG k δ).nGates = (k + 1) * 5772 := by
  induction k with
  | zero => simp [reduceLimbs_pm64_DAG]
  | succ k ih =>
    unfold reduceLimbs_pm64_DAG
    simp only [callSub_nGates, emptyDAG_nGates, mod128_pm64_DAG_nGates, ih]
    ring

@[simp] lemma reduceLimbs_pm64_DAG_nChecks (k δ : ℕ) :
    (reduceLimbs_pm64_DAG k δ).nChecks = 0 := by
  induction k with
  | zero => simp [reduceLimbs_pm64_DAG]
  | succ k ih =>
    unfold reduceLimbs_pm64_DAG
    simp only [callSub_nChecks, emptyDAG_nChecks, mod128_pm64_DAG_nChecks, ih]

@[simp] lemma reduceLimbs_pm64_DAG_checksHold (k δ : ℕ) (x : Fin (64 * (k + 2)) → Bool) :
    (reduceLimbs_pm64_DAG k δ).checksHold x = true := by
  induction k with
  | zero => simp [reduceLimbs_pm64_DAG]
  | succ k ih =>
    unfold reduceLimbs_pm64_DAG
    simp only [callSub_checksHold, emptyDAG_checksHold, mod128_pm64_DAG_checksHold, ih, Bool.and_self]

theorem reduceLimbs_pm64_DAG_spec {k δ : ℕ} (hδ : 0 < δ ∧ δ < 1024)
    (x : Fin (64 * (k + 2)) → Bool) :
    bitVecVal ((reduceLimbs_pm64_DAG k δ).outputsVal x) = bitVecVal x % (2 ^ 64 - δ) := by
  induction k with
  | zero => exact mod128_pm64_DAG_spec hδ x
  | succ k ih =>
    set M := 2 ^ 64 - δ
    have h1024 : 1024 < 2 ^ 64 := by norm_num
    have hM_pos : 0 < M := by dsimp [M]; omega
    let loVec : Fin 64 → Bool := fun i => x ⟨i.1, by omega⟩
    let hiVec : Fin (64 * (k + 2)) → Bool := fun i => x ⟨64 + i.1, by omega⟩
    have hx_split : bitVecVal x = bitVecVal loVec + 2 ^ 64 * bitVecVal hiVec := by
      have heq : 64 * (k + 3) = 64 + 64 * (k + 2) := by ring
      have hre : bitVecVal x = bitVecVal (fun i : Fin (64 + 64 * (k + 2)) => x ⟨i.1, by omega⟩) := by
        unfold bitVecVal; exact Fintype.sum_equiv (finCongr heq) _ _ fun _ => rfl
      rw [hre, bitVecVal_split]
    have hstep : (reduceLimbs_pm64_DAG (k + 1) δ).outputsVal x = (mod128_pm64_DAG δ).outputsVal
        (fun i => if hi : i.1 < 64 then loVec ⟨i.1, hi⟩
          else ((reduceLimbs_pm64_DAG k δ).outputsVal hiVec) ⟨i.1 - 64, by have := i.2; omega⟩) := by
      conv_lhs => unfold reduceLimbs_pm64_DAG
      rw [callSub_outputsVal]
      refine congrArg (mod128_pm64_DAG δ).outputsVal (funext fun i => ?_)
      have := i.2
      by_cases hi : i.1 < 64
      · simp only [hi, ↓reduceDIte]
        exact wireValN_eq_in _ x (2 + i.1) ⟨i.1, by omega⟩ rfl
      · simp only [hi, ↓reduceDIte]
        rw [wireValN_out, callSub_outputsVal]
        exact congrArg (fun v => (reduceLimbs_pm64_DAG k δ).outputsVal v ⟨i.1 - 64, by omega⟩)
          (funext fun j => wireValN_eq_in _ x (2 + 64 + j.1) ⟨64 + j.1, by omega⟩ (by dsimp only; omega))
    rw [hstep, mod128_pm64_DAG_spec hδ]
    have harg_val : bitVecVal (fun i : Fin 128 =>
        if hi : i.1 < 64 then loVec ⟨i.1, hi⟩
        else ((reduceLimbs_pm64_DAG k δ).outputsVal hiVec) ⟨i.1 - 64, by have := i.2; omega⟩) =
        bitVecVal loVec + 2 ^ 64 * (bitVecVal hiVec % M) := by
      have hre : bitVecVal (fun i : Fin 128 =>
          if hi : i.1 < 64 then loVec ⟨i.1, hi⟩
          else ((reduceLimbs_pm64_DAG k δ).outputsVal hiVec) ⟨i.1 - 64, by have := i.2; omega⟩) =
          bitVecVal (fun i : Fin (64 + 64) =>
          if hi : i.1 < 64 then loVec ⟨i.1, hi⟩
          else ((reduceLimbs_pm64_DAG k δ).outputsVal hiVec) ⟨i.1 - 64, by have := i.2; omega⟩) := rfl
      rw [hre, bitVecVal_split]
      have ha : bitVecVal (fun i : Fin 64 =>
          if hi : (⟨i.1, by omega⟩ : Fin (64 + 64)).1 < 64 then loVec ⟨i.1, hi⟩
          else ((reduceLimbs_pm64_DAG k δ).outputsVal hiVec) ⟨i.1 - 64, by omega⟩) = bitVecVal loVec := by
        refine congrArg bitVecVal (funext fun i => ?_)
        have hi' : (⟨i.1, by omega⟩ : Fin (64 + 64)).1 < 64 := i.2
        rw [dite_eq_left_of_eq_true (eq_true hi')]
      have hb : bitVecVal (fun j : Fin 64 =>
          if hi : (⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64 then loVec ⟨64 + j.1, hi⟩
          else ((reduceLimbs_pm64_DAG k δ).outputsVal hiVec) ⟨64 + j.1 - 64, by omega⟩) =
          bitVecVal hiVec % M := by
        rw [← ih hiVec]
        refine congrArg bitVecVal (funext fun j => ?_)
        have hn : ¬ ((⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64) := by dsimp only; omega
        rw [dite_eq_right_of_eq_false (eq_false hn)]
        exact congrArg ((reduceLimbs_pm64_DAG k δ).outputsVal hiVec) (Fin.ext (by dsimp only; omega))
      rw [ha, hb]
    rw [harg_val]
    have hz : ((bitVecVal loVec + 2 ^ 64 * (bitVecVal hiVec % M) : ℕ) : ZMod M) =
        ((bitVecVal x : ℕ) : ZMod M) := by
      conv_rhs => rw [hx_split]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
    exact zmod_natCast_eq_of_lt hM_pos (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) (by
      rw [ZMod.natCast_mod, ZMod.natCast_mod]
      exact hz)

/-- Zero-pad an `r`-bit vector (`r ≤ 64`) to `64` bits in `0` gates. -/
def zeroPad64DAG (r : ℕ) (hr : r ≤ 64) : CheckedDAG r 64 :=
  (emptyDAG r).withOutputs (fun o => if h : o.1 < r then 2 + o.1 else 0)
    (fun o => by simp only [emptyDAG_nGates]; split_ifs <;> omega)

@[simp] lemma zeroPad64DAG_nGates (r : ℕ) (hr : r ≤ 64) : (zeroPad64DAG r hr).nGates = 0 := rfl
@[simp] lemma zeroPad64DAG_nChecks (r : ℕ) (hr : r ≤ 64) : (zeroPad64DAG r hr).nChecks = 0 := rfl

@[simp] lemma zeroPad64DAG_checksHold (r : ℕ) (hr : r ≤ 64) (x : Fin r → Bool) :
    (zeroPad64DAG r hr).checksHold x = true := by
  unfold zeroPad64DAG; rw [withOutputs_checksHold, emptyDAG_checksHold]

theorem zeroPad64DAG_spec {r : ℕ} (hr : r ≤ 64) (x : Fin r → Bool) :
    bitVecVal ((zeroPad64DAG r hr).outputsVal x) = bitVecVal x := by
  have heq : (zeroPad64DAG r hr).outputsVal x = fun o : Fin 64 => if h : o.1 < r then x ⟨o.1, h⟩ else false := by
    ext o; unfold zeroPad64DAG; rw [withOutputs_outputsVal]
    split_ifs with h
    · exact wireValN_eq_in _ x (2 + o.1) ⟨o.1, h⟩ rfl
    · exact wireValN_const0 _ _
  rw [heq, bitVecVal_zeroExtend hr x]

/-- Reduce any `w`-bit unsigned input (`w ≤ 64 * (k + 2)`) modulo `2^64 - δ` in `(k + 1) * 5,772` gates. -/
def reduceBits_pm64_DAG (k w δ : ℕ) (_hw : w ≤ 64 * (k + 2)) : CheckedDAG w 64 :=
  (emptyDAG w).callSub (reduceLimbs_pm64_DAG k δ)
    (fun i => if hi : i.1 < w then 2 + i.1 else 0)
    (fun i => by simp only [emptyDAG_nGates]; split_ifs <;> omega)

@[simp] lemma reduceBits_pm64_DAG_nGates (k w δ : ℕ) (_hw : w ≤ 64 * (k + 2)) :
    (reduceBits_pm64_DAG k w δ _hw).nGates = (k + 1) * 5772 := by
  unfold reduceBits_pm64_DAG
  simp only [callSub_nGates, emptyDAG_nGates, reduceLimbs_pm64_DAG_nGates, zero_add]

@[simp] lemma reduceBits_pm64_DAG_nChecks (k w δ : ℕ) (_hw : w ≤ 64 * (k + 2)) :
    (reduceBits_pm64_DAG k w δ _hw).nChecks = 0 := by
  unfold reduceBits_pm64_DAG
  simp only [callSub_nChecks, emptyDAG_nChecks, reduceLimbs_pm64_DAG_nChecks]

@[simp] lemma reduceBits_pm64_DAG_checksHold (k w δ : ℕ) (_hw : w ≤ 64 * (k + 2))
    (x : Fin w → Bool) :
    (reduceBits_pm64_DAG k w δ _hw).checksHold x = true := by
  unfold reduceBits_pm64_DAG
  simp only [callSub_checksHold, emptyDAG_checksHold, reduceLimbs_pm64_DAG_checksHold, Bool.and_self]

theorem reduceBits_pm64_DAG_spec {k w δ : ℕ} (hw : w ≤ 64 * (k + 2))
    (hδ : 0 < δ ∧ δ < 1024) (x : Fin w → Bool) :
    bitVecVal ((reduceBits_pm64_DAG k w δ hw).outputsVal x) = bitVecVal x % (2 ^ 64 - δ) := by
  unfold reduceBits_pm64_DAG
  rw [callSub_outputsVal, reduceLimbs_pm64_DAG_spec hδ]
  have harg : (fun i : Fin (64 * (k + 2)) => (emptyDAG w).wireValN x
      (if hi : i.1 < w then 2 + i.1 else 0)) =
      fun i : Fin (64 * (k + 2)) => if hi : i.1 < w then x ⟨i.1, hi⟩ else false := by
    ext i; split_ifs with hi
    · exact wireValN_eq_in _ x (2 + i.1) ⟨i.1, hi⟩ rfl
    · exact wireValN_const0 _ _
  rw [harg, bitVecVal_zeroExtend hw x]

attribute [irreducible] reduceLimbs_pm64_DAG zeroPad64DAG reduceBits_pm64_DAG

/-! ### First-Order Straight-Line RNS Instruction Compiler -/

/-- First-order straight-line RNS register machine instructions. -/
inductive RnsInstr where
  | const (v : ℕ)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | mul (a b : ℕ)
  | checkEq (a b : ℕ)
  deriving DecidableEq, Repr

def RnsInstr.nGates : RnsInstr → ℕ
  | .const _ => 0
  | .add _ _ => 902
  | .sub _ _ => 960
  | .mul _ _ => 30348
  | .checkEq _ _ => 128

def RnsInstr.nChecks : RnsInstr → ℕ
  | .checkEq _ _ => 1
  | _ => 0

def RnsInstr.nRegs : RnsInstr → ℕ
  | .checkEq _ _ => 0
  | _ => 1

def rnsProgGates (prog : List RnsInstr) : ℕ := (prog.map RnsInstr.nGates).sum
def rnsProgChecks (prog : List RnsInstr) : ℕ := (prog.map RnsInstr.nChecks).sum
def rnsProgRegs (prog : List RnsInstr) : ℕ := (prog.map RnsInstr.nRegs).sum

@[simp] lemma rnsProgGates_nil : rnsProgGates [] = 0 := rfl
@[simp] lemma rnsProgGates_cons (i : RnsInstr) (rest : List RnsInstr) :
    rnsProgGates (i :: rest) = i.nGates + rnsProgGates rest := rfl
@[simp] lemma rnsProgGates_append (p1 p2 : List RnsInstr) :
    rnsProgGates (p1 ++ p2) = rnsProgGates p1 + rnsProgGates p2 := by
  simp [rnsProgGates, List.map_append, List.sum_append]

@[simp] lemma rnsProgChecks_nil : rnsProgChecks [] = 0 := rfl
@[simp] lemma rnsProgChecks_cons (i : RnsInstr) (rest : List RnsInstr) :
    rnsProgChecks (i :: rest) = i.nChecks + rnsProgChecks rest := rfl
@[simp] lemma rnsProgChecks_append (p1 p2 : List RnsInstr) :
    rnsProgChecks (p1 ++ p2) = rnsProgChecks p1 + rnsProgChecks p2 := by
  simp [rnsProgChecks, List.map_append, List.sum_append]

@[simp] lemma rnsProgRegs_nil : rnsProgRegs [] = 0 := rfl
@[simp] lemma rnsProgRegs_cons (i : RnsInstr) (rest : List RnsInstr) :
    rnsProgRegs (i :: rest) = i.nRegs + rnsProgRegs rest := rfl
@[simp] lemma rnsProgRegs_append (p1 p2 : List RnsInstr) :
    rnsProgRegs (p1 ++ p2) = rnsProgRegs p1 + rnsProgRegs p2 := by
  simp [rnsProgRegs, List.map_append, List.sum_append]

structure RnsCompState (nIn : ℕ) where
  dag : CheckedDAG nIn 0
  nRegs : ℕ
  reg : ℕ → Fin 64 → ℕ
  reg_lt : ∀ r i, reg r i < 2 + nIn + dag.nGates

/-- Compile one `RnsInstr` onto `RnsCompState nIn` modulo `2^64 - δ`. -/
def stepRnsComp {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) : RnsInstr → RnsCompState nIn
  | .const v =>
    let dagSub := st.dag.callSub (constBitsDAG 64 (v % (2 ^ 64 - δ))) Fin.elim0 (fun j => Fin.elim0 j)
    let dag' := dagSub.withOutputs Fin.elim0 (fun o => Fin.elim0 o)
    { dag := dag'
      nRegs := st.nRegs + 1
      reg := fun r i => if r = st.nRegs then dagSub.outIdx i else st.reg r i
      reg_lt := fun r i => by
        split_ifs
        · exact dagSub.outIdx_lt i
        · exact Nat.lt_of_lt_of_le (st.reg_lt r i)
            (by dsimp only [dag', dagSub]; rw [withOutputs_nGates, callSub_nGates]
                exact Nat.add_le_add_left (Nat.le_add_right _ _) _) }
  | .add a b =>
    let dagSub := st.dag.callSub (modAdd64_DAG δ)
      (fun k => if hk : k.1 < 64 then st.reg a ⟨k.1, hk⟩ else st.reg b ⟨k.1 - 64, by have := k.2; omega⟩)
      (fun k => by split_ifs <;> exact st.reg_lt _ _)
    let dag' := dagSub.withOutputs Fin.elim0 (fun o => Fin.elim0 o)
    { dag := dag'
      nRegs := st.nRegs + 1
      reg := fun r i => if r = st.nRegs then dagSub.outIdx i else st.reg r i
      reg_lt := fun r i => by
        split_ifs
        · exact dagSub.outIdx_lt i
        · exact Nat.lt_of_lt_of_le (st.reg_lt r i)
            (by dsimp only [dag', dagSub]; rw [withOutputs_nGates, callSub_nGates]
                exact Nat.add_le_add_left (Nat.le_add_right _ _) _) }
  | .sub a b =>
    let dagSub := st.dag.callSub (modSub64_DAG δ)
      (fun k => if hk : k.1 < 64 then st.reg a ⟨k.1, hk⟩ else st.reg b ⟨k.1 - 64, by have := k.2; omega⟩)
      (fun k => by split_ifs <;> exact st.reg_lt _ _)
    let dag' := dagSub.withOutputs Fin.elim0 (fun o => Fin.elim0 o)
    { dag := dag'
      nRegs := st.nRegs + 1
      reg := fun r i => if r = st.nRegs then dagSub.outIdx i else st.reg r i
      reg_lt := fun r i => by
        split_ifs
        · exact dagSub.outIdx_lt i
        · exact Nat.lt_of_lt_of_le (st.reg_lt r i)
            (by dsimp only [dag', dagSub]; rw [withOutputs_nGates, callSub_nGates]
                exact Nat.add_le_add_left (Nat.le_add_right _ _) _) }
  | .mul a b =>
    let dagSub := st.dag.callSub (modMul64_DAG δ)
      (fun k => if hk : k.1 < 64 then st.reg a ⟨k.1, hk⟩ else st.reg b ⟨k.1 - 64, by have := k.2; omega⟩)
      (fun k => by split_ifs <;> exact st.reg_lt _ _)
    let dag' := dagSub.withOutputs Fin.elim0 (fun o => Fin.elim0 o)
    { dag := dag'
      nRegs := st.nRegs + 1
      reg := fun r i => if r = st.nRegs then dagSub.outIdx i else st.reg r i
      reg_lt := fun r i => by
        split_ifs
        · exact dagSub.outIdx_lt i
        · exact Nat.lt_of_lt_of_le (st.reg_lt r i)
            (by dsimp only [dag', dagSub]; rw [withOutputs_nGates, callSub_nGates]
                exact Nat.add_le_add_left (Nat.le_add_right _ _) _) }
  | .checkEq a b =>
    let dag' := st.dag.callSub (eqCheckDAG 64)
      (fun k => if hk : k.1 < 64 then st.reg a ⟨k.1, hk⟩ else st.reg b ⟨k.1 - 64, by have := k.2; omega⟩)
      (fun k => by split_ifs <;> exact st.reg_lt _ _)
    { dag := dag'
      nRegs := st.nRegs
      reg := st.reg
      reg_lt := fun r i =>
        Nat.lt_of_lt_of_le (st.reg_lt r i)
          (by dsimp only [dag']; rw [callSub_nGates]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _) }

lemma stepRnsComp_nGates {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) (instr : RnsInstr) :
    (stepRnsComp δ st instr).dag.nGates = st.dag.nGates + instr.nGates := by
  cases instr <;>
    simp only [stepRnsComp, RnsInstr.nGates, withOutputs_nGates, callSub_nGates,
      constBitsDAG_nGates, modAdd64_DAG_nGates, modSub64_DAG_nGates, modMul64_DAG_nGates,
      eqCheckDAG_nGates (w := 64) (by norm_num)]

lemma stepRnsComp_nChecks {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) (instr : RnsInstr) :
    (stepRnsComp δ st instr).dag.nChecks = st.dag.nChecks + instr.nChecks := by
  cases instr <;>
    simp only [stepRnsComp, RnsInstr.nChecks, withOutputs_nChecks, callSub_nChecks,
      constBitsDAG_nChecks, modAdd64_DAG_nChecks, modSub64_DAG_nChecks, modMul64_DAG_nChecks,
      eqCheckDAG_nChecks]

lemma stepRnsComp_nRegs {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) (instr : RnsInstr) :
    (stepRnsComp δ st instr).nRegs = st.nRegs + instr.nRegs := by
  cases instr <;> simp [stepRnsComp, RnsInstr.nRegs]

def compileRnsProg {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) (prog : List RnsInstr) :
    RnsCompState nIn :=
  prog.foldl (stepRnsComp δ) st

lemma compileRnsProg_nil {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) :
    compileRnsProg δ st [] = st := rfl

lemma compileRnsProg_cons {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) (i : RnsInstr)
    (rest : List RnsInstr) :
    compileRnsProg δ st (i :: rest) = compileRnsProg δ (stepRnsComp δ st i) rest := rfl

lemma compileRnsProg_append {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn)
    (p1 p2 : List RnsInstr) :
    compileRnsProg δ st (p1 ++ p2) = compileRnsProg δ (compileRnsProg δ st p1) p2 :=
  List.foldl_append

lemma compileRnsProg_nGates {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) (prog : List RnsInstr) :
    (compileRnsProg δ st prog).dag.nGates = st.dag.nGates + rnsProgGates prog := by
  induction prog generalizing st with
  | nil => simp [compileRnsProg]
  | cons i rest ih =>
    rw [compileRnsProg_cons, ih, stepRnsComp_nGates, rnsProgGates_cons]
    ring

lemma compileRnsProg_nChecks {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) (prog : List RnsInstr) :
    (compileRnsProg δ st prog).dag.nChecks = st.dag.nChecks + rnsProgChecks prog := by
  induction prog generalizing st with
  | nil => simp [compileRnsProg]
  | cons i rest ih =>
    rw [compileRnsProg_cons, ih, stepRnsComp_nChecks, rnsProgChecks_cons]
    ring

lemma compileRnsProg_nRegs {nIn : ℕ} (δ : ℕ) (st : RnsCompState nIn) (prog : List RnsInstr) :
    (compileRnsProg δ st prog).nRegs = st.nRegs + rnsProgRegs prog := by
  induction prog generalizing st with
  | nil => simp [compileRnsProg]
  | cons i rest ih =>
    rw [compileRnsProg_cons, ih, stepRnsComp_nRegs, rnsProgRegs_cons]
    ring

/-- Pure `ZMod M` semantics of a straight-line RNS program. -/
def evalRnsEnv (M : ℕ) : ℕ → (ℕ → ZMod M) → List RnsInstr → Prop × ℕ × (ℕ → ZMod M)
  | n, env, [] => (True, n, env)
  | n, env, instr :: rest =>
    match instr with
    | .const v => evalRnsEnv M (n + 1) (fun r => if r = n then ((v % M : ℕ) : ZMod M) else env r) rest
    | .add a b => evalRnsEnv M (n + 1) (fun r => if r = n then env a + env b else env r) rest
    | .sub a b => evalRnsEnv M (n + 1) (fun r => if r = n then env a - env b else env r) rest
    | .mul a b => evalRnsEnv M (n + 1) (fun r => if r = n then env a * env b else env r) rest
    | .checkEq a b =>
      let res := evalRnsEnv M n env rest
      (env a = env b ∧ res.1, res.2.1, res.2.2)

lemma evalRnsEnv_append (M n : ℕ) (env : ℕ → ZMod M) (p1 p2 : List RnsInstr) :
    (evalRnsEnv M n env (p1 ++ p2)).1 ↔
      (evalRnsEnv M n env p1).1 ∧
      (evalRnsEnv M (evalRnsEnv M n env p1).2.1 (evalRnsEnv M n env p1).2.2 p2).1 := by
  induction p1 generalizing n env with
  | nil => simp [evalRnsEnv]
  | cons i rest ih =>
    cases i <;> simp only [List.cons_append, evalRnsEnv] at ih ⊢
    · exact ih _ _
    · exact ih _ _
    · exact ih _ _
    · exact ih _ _
    · rw [ih n env, and_assoc]

lemma evalRnsEnv_append_snd (M n : ℕ) (env : ℕ → ZMod M) (p1 p2 : List RnsInstr) :
    (evalRnsEnv M n env (p1 ++ p2)).2 =
      (evalRnsEnv M (evalRnsEnv M n env p1).2.1 (evalRnsEnv M n env p1).2.2 p2).2 := by
  induction p1 generalizing n env with
  | nil => simp [evalRnsEnv]
  | cons i rest ih =>
    cases i <;> simp only [List.cons_append, evalRnsEnv] <;> exact ih _ _

lemma evalRnsEnv_lt_unchanged (M : ℕ) (p : List RnsInstr) :
    ∀ (n : ℕ) (env : ℕ → ZMod M) (r : ℕ), r < n →
      (evalRnsEnv M n env p).2.2 r = env r := by
  induction p with
  | nil => intro _ _ _ _; rfl
  | cons i rest ih =>
    intro n env r hr
    cases i <;> simp only [evalRnsEnv]
    · rw [ih _ _ r (by omega), ite_eq_right (by omega)]
    · rw [ih _ _ r (by omega), ite_eq_right (by omega)]
    · rw [ih _ _ r (by omega), ite_eq_right (by omega)]
    · rw [ih _ _ r (by omega), ite_eq_right (by omega)]
    · exact ih n env r hr

lemma evalRnsEnv_nRegs (M n : ℕ) (env : ℕ → ZMod M) (p : List RnsInstr) :
    (evalRnsEnv M n env p).2.1 = n + rnsProgRegs p := by
  induction p generalizing n env with
  | nil => simp [evalRnsEnv]
  | cons i rest ih =>
    cases i <;> simp only [evalRnsEnv, rnsProgRegs_cons, RnsInstr.nRegs, ih] <;> omega

private def stepVal {nIn : ℕ} (st : RnsCompState nIn) (x : Fin nIn → Bool) (r : ℕ) : ℕ :=
  bitVecVal (fun i => st.dag.wireValN x (st.reg r i))

private lemma stepRnsComp_spec {nIn δ : ℕ} (hδ : 0 < δ ∧ δ < 1024)
    (st : RnsCompState nIn) (instr : RnsInstr) (x : Fin nIn → Bool)
    (hreg : ∀ r, stepVal st x r < 2 ^ 64 - δ) :
    let st' := stepRnsComp δ st instr
    let M := 2 ^ 64 - δ
    (st'.dag.checksHold x = true ↔
      st.dag.checksHold x = true ∧
      match instr with
      | .checkEq a b => (stepVal st x a : ZMod M) = (stepVal st x b : ZMod M)
      | _ => True) ∧
    (∀ r, stepVal st' x r < M) ∧
    (∀ r, (stepVal st' x r : ZMod M) =
      match instr with
      | .const v => if r = st.nRegs then ((v % M : ℕ) : ZMod M) else (stepVal st x r : ZMod M)
      | .add a b => if r = st.nRegs then (stepVal st x a : ZMod M) + (stepVal st x b : ZMod M)
          else (stepVal st x r : ZMod M)
      | .sub a b => if r = st.nRegs then (stepVal st x a : ZMod M) - (stepVal st x b : ZMod M)
          else (stepVal st x r : ZMod M)
      | .mul a b => if r = st.nRegs then (stepVal st x a : ZMod M) * (stepVal st x b : ZMod M)
          else (stepVal st x r : ZMod M)
      | .checkEq _ _ => (stepVal st x r : ZMod M)) := by
  set M := 2 ^ 64 - δ
  have h1024 : 1024 < 2 ^ 64 := by norm_num
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hM_lt64 : M < 2 ^ 64 := by dsimp [M]; omega
  cases instr with
  | const v =>
    let st' := stepRnsComp δ st (.const v)
    have hchk : st'.dag.checksHold x = st.dag.checksHold x := by
      dsimp only [st', stepRnsComp]
      rw [withOutputs_checksHold, callSub_checksHold, constBitsDAG_checksHold, Bool.and_true]
    have hval_new : stepVal st' x st.nRegs = v % M := by
      unfold stepVal
      have hvec : (fun i : Fin 64 => st'.dag.wireValN x (st'.reg st.nRegs i)) =
          (constBitsDAG 64 (v % M)).outputsVal Fin.elim0 := by
        ext i; dsimp only [st', stepRnsComp]; simp only [↓reduceIte]
        rw [withOutputs_wireValN, wireValN_out, callSub_outputsVal, constBitsDAG_outputsVal_any]
      rw [hvec, constBitsDAG_outputsVal]
      exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt v hM_pos) hM_lt64)
    have hval_old : ∀ r, r ≠ st.nRegs → stepVal st' x r = stepVal st x r := by
      intro r hr; unfold stepVal
      refine congrArg bitVecVal (funext fun i => ?_)
      dsimp only [st', stepRnsComp]; simp only [hr, ↓reduceIte]
      rw [withOutputs_wireValN, callSub_wireValN_of (st.reg_lt r i)]
    dsimp only [st'] at hchk hval_new hval_old
    dsimp only [M] at hval_new
    refine ⟨by rw [hchk]; simp only [and_true], fun r => ?_, fun r => ?_⟩
    · by_cases hr : r = st.nRegs
      · subst hr; rw [hval_new]; exact Nat.mod_lt v hM_pos
      · rw [hval_old r hr]; exact hreg r
    · by_cases hr : r = st.nRegs
      · subst hr; simp only [↓reduceIte, hval_new]
      · simp only [hr, ↓reduceIte, hval_old r hr]
  | add a b =>
    let st' := stepRnsComp δ st (.add a b)
    have hchk : st'.dag.checksHold x = st.dag.checksHold x := by
      dsimp only [st', stepRnsComp]
      rw [withOutputs_checksHold, callSub_checksHold, modAdd64_DAG_checksHold, Bool.and_true]
    let argVec : Fin (64 + 64) → Bool := fun k => st.dag.wireValN x
      (if hk : k.1 < 64 then st.reg a ⟨k.1, hk⟩ else st.reg b ⟨k.1 - 64, by have := k.2; omega⟩)
    have hvec : (fun i : Fin 64 => st'.dag.wireValN x (st'.reg st.nRegs i)) =
        (modAdd64_DAG δ).outputsVal argVec := by
      ext i; dsimp only [st', stepRnsComp, argVec]; simp only [↓reduceIte]
      rw [withOutputs_wireValN, wireValN_out, callSub_outputsVal]
    have ha' : (fun i : Fin 64 => argVec ⟨i.1, by omega⟩) = fun i => st.dag.wireValN x (st.reg a i) := by
      ext i; dsimp only [argVec]
      rw [dite_eq_left_of_eq_true (eq_true i.2)]
    have hb' : (fun j : Fin 64 => argVec ⟨64 + j.1, by omega⟩) = fun j => st.dag.wireValN x (st.reg b j) := by
      ext j; dsimp only [argVec]
      have hn : ¬ ((⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64) := by dsimp only; omega
      rw [dite_eq_right_of_eq_false (eq_false hn)]
      exact congrArg (st.dag.wireValN x) (congrArg (st.reg b) (Fin.ext (by dsimp only; omega)))
    have hspec := modAdd64_DAG_spec hδ argVec
      (by rw [ha']; exact hreg a) (by rw [hb']; exact hreg b)
    rw [ha', hb'] at hspec
    have hval_new : stepVal st' x st.nRegs = (stepVal st x a + stepVal st x b) % M := by
      unfold stepVal; rw [hvec, hspec]
    have hval_old : ∀ r, r ≠ st.nRegs → stepVal st' x r = stepVal st x r := by
      intro r hr; unfold stepVal
      refine congrArg bitVecVal (funext fun i => ?_)
      dsimp only [st', stepRnsComp]; simp only [hr, ↓reduceIte]
      rw [withOutputs_wireValN, callSub_wireValN_of (st.reg_lt r i)]
    dsimp only [st'] at hchk hval_new hval_old
    dsimp only [M] at hval_new
    refine ⟨by rw [hchk]; simp only [and_true], fun r => ?_, fun r => ?_⟩
    · by_cases hr : r = st.nRegs
      · subst hr; rw [hval_new]; exact Nat.mod_lt _ hM_pos
      · rw [hval_old r hr]; exact hreg r
    · by_cases hr : r = st.nRegs
      · subst hr; simp only [↓reduceIte, hval_new, ZMod.natCast_mod, Nat.cast_add]
      · simp only [hr, ↓reduceIte, hval_old r hr]
  | sub a b =>
    let st' := stepRnsComp δ st (.sub a b)
    have hchk : st'.dag.checksHold x = st.dag.checksHold x := by
      dsimp only [st', stepRnsComp]
      rw [withOutputs_checksHold, callSub_checksHold, modSub64_DAG_checksHold, Bool.and_true]
    let argVec : Fin (64 + 64) → Bool := fun k => st.dag.wireValN x
      (if hk : k.1 < 64 then st.reg a ⟨k.1, hk⟩ else st.reg b ⟨k.1 - 64, by have := k.2; omega⟩)
    have hvec : (fun i : Fin 64 => st'.dag.wireValN x (st'.reg st.nRegs i)) =
        (modSub64_DAG δ).outputsVal argVec := by
      ext i; dsimp only [st', stepRnsComp, argVec]; simp only [↓reduceIte]
      rw [withOutputs_wireValN, wireValN_out, callSub_outputsVal]
    have ha' : (fun i : Fin 64 => argVec ⟨i.1, by omega⟩) = fun i => st.dag.wireValN x (st.reg a i) := by
      ext i; dsimp only [argVec]
      rw [dite_eq_left_of_eq_true (eq_true i.2)]
    have hb' : (fun j : Fin 64 => argVec ⟨64 + j.1, by omega⟩) = fun j => st.dag.wireValN x (st.reg b j) := by
      ext j; dsimp only [argVec]
      have hn : ¬ ((⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64) := by dsimp only; omega
      rw [dite_eq_right_of_eq_false (eq_false hn)]
      exact congrArg (st.dag.wireValN x) (congrArg (st.reg b) (Fin.ext (by dsimp only; omega)))
    have hspec := modSub64_DAG_spec hδ argVec
      (by rw [ha']; exact hreg a) (by rw [hb']; exact hreg b)
    rw [ha', hb'] at hspec
    have hnew_lt : stepVal st' x st.nRegs < M := by
      unfold stepVal; rw [hvec]; exact hspec.1
    have hnew_z : (stepVal st' x st.nRegs : ZMod M) = (stepVal st x a : ZMod M) - (stepVal st x b : ZMod M) := by
      unfold stepVal; rw [hvec]; exact hspec.2
    have hval_old : ∀ r, r ≠ st.nRegs → stepVal st' x r = stepVal st x r := by
      intro r hr; unfold stepVal
      refine congrArg bitVecVal (funext fun i => ?_)
      dsimp only [st', stepRnsComp]; simp only [hr, ↓reduceIte]
      rw [withOutputs_wireValN, callSub_wireValN_of (st.reg_lt r i)]
    dsimp only [st'] at hchk hnew_z hval_old
    refine ⟨by rw [hchk]; simp only [and_true], fun r => ?_, fun r => ?_⟩
    · by_cases hr : r = st.nRegs
      · subst hr; exact hnew_lt
      · rw [hval_old r hr]; exact hreg r
    · by_cases hr : r = st.nRegs
      · subst hr; simp only [↓reduceIte, hnew_z]
      · simp only [hr, ↓reduceIte, hval_old r hr]
  | mul a b =>
    let st' := stepRnsComp δ st (.mul a b)
    have hchk : st'.dag.checksHold x = st.dag.checksHold x := by
      dsimp only [st', stepRnsComp]
      rw [withOutputs_checksHold, callSub_checksHold, modMul64_DAG_checksHold, Bool.and_true]
    let argVec : Fin (64 + 64) → Bool := fun k => st.dag.wireValN x
      (if hk : k.1 < 64 then st.reg a ⟨k.1, hk⟩ else st.reg b ⟨k.1 - 64, by have := k.2; omega⟩)
    have hvec : (fun i : Fin 64 => st'.dag.wireValN x (st'.reg st.nRegs i)) =
        (modMul64_DAG δ).outputsVal argVec := by
      ext i; dsimp only [st', stepRnsComp, argVec]; simp only [↓reduceIte]
      rw [withOutputs_wireValN, wireValN_out, callSub_outputsVal]
    have ha' : (fun i : Fin 64 => argVec ⟨i.1, by omega⟩) = fun i => st.dag.wireValN x (st.reg a i) := by
      ext i; dsimp only [argVec]
      rw [dite_eq_left_of_eq_true (eq_true i.2)]
    have hb' : (fun j : Fin 64 => argVec ⟨64 + j.1, by omega⟩) = fun j => st.dag.wireValN x (st.reg b j) := by
      ext j; dsimp only [argVec]
      have hn : ¬ ((⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64) := by dsimp only; omega
      rw [dite_eq_right_of_eq_false (eq_false hn)]
      exact congrArg (st.dag.wireValN x) (congrArg (st.reg b) (Fin.ext (by dsimp only; omega)))
    have hval_new : stepVal st' x st.nRegs = (stepVal st x a * stepVal st x b) % M := by
      unfold stepVal; rw [hvec, modMul64_DAG_spec hδ argVec, ha', hb']
    have hval_old : ∀ r, r ≠ st.nRegs → stepVal st' x r = stepVal st x r := by
      intro r hr; unfold stepVal
      refine congrArg bitVecVal (funext fun i => ?_)
      dsimp only [st', stepRnsComp]; simp only [hr, ↓reduceIte]
      rw [withOutputs_wireValN, callSub_wireValN_of (st.reg_lt r i)]
    dsimp only [st'] at hchk hval_new hval_old
    dsimp only [M] at hval_new
    refine ⟨by rw [hchk]; simp only [and_true], fun r => ?_, fun r => ?_⟩
    · by_cases hr : r = st.nRegs
      · subst hr; rw [hval_new]; exact Nat.mod_lt _ hM_pos
      · rw [hval_old r hr]; exact hreg r
    · by_cases hr : r = st.nRegs
      · subst hr; simp only [↓reduceIte, hval_new, ZMod.natCast_mod, Nat.cast_mul]
      · simp only [hr, ↓reduceIte, hval_old r hr]
  | checkEq a b =>
    let st' := stepRnsComp δ st (.checkEq a b)
    have hchk : st'.dag.checksHold x = true ↔
        st.dag.checksHold x = true ∧ (stepVal st x a : ZMod M) = (stepVal st x b : ZMod M) := by
      dsimp only [st', stepRnsComp]
      rw [callSub_checksHold, Bool.and_eq_true, eqCheckDAG_spec]
      refine and_congr_right fun _ => ?_
      have ha' : bitVecVal (fun i : Fin 64 => st.dag.wireValN x
          (if hk : (⟨i.1, by omega⟩ : Fin (64 + 64)).1 < 64 then st.reg a ⟨i.1, hk⟩
           else st.reg b ⟨i.1 - 64, by omega⟩)) = stepVal st x a := by
        unfold stepVal; exact congrArg bitVecVal (funext fun i => by simp only [i.2, ↓reduceDIte])
      have hb' : bitVecVal (fun j : Fin 64 => st.dag.wireValN x
          (if hk : (⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64 then st.reg a ⟨64 + j.1, hk⟩
           else st.reg b ⟨64 + j.1 - 64, by omega⟩)) = stepVal st x b := by
        unfold stepVal
        refine congrArg bitVecVal (funext fun j => ?_)
        have hn : ¬ ((⟨64 + j.1, by omega⟩ : Fin (64 + 64)).1 < 64) := by dsimp only; omega
        rw [dite_eq_right_of_eq_false (eq_false hn)]
        exact congrArg (st.dag.wireValN x) (congrArg (st.reg b) (Fin.ext (by dsimp only; omega)))
      rw [ha', hb']
      constructor
      · intro h; rw [h]
      · intro h; exact zmod_natCast_eq_of_lt hM_pos (hreg a) (hreg b) h
    have hval_old : ∀ r, stepVal st' x r = stepVal st x r := by
      intro r; unfold stepVal; refine congrArg bitVecVal (funext fun i => ?_)
      dsimp only [st', stepRnsComp]; exact callSub_wireValN_of (st.reg_lt r i)
    refine ⟨hchk, fun r => by rw [hval_old]; exact hreg r, fun r => by rw [hval_old]⟩

theorem compileRnsProg_spec {nIn δ : ℕ} (hδ : 0 < δ ∧ δ < 1024)
    (st : RnsCompState nIn) (prog : List RnsInstr) (x : Fin nIn → Bool)
    (hreg : ∀ r, bitVecVal (fun i => st.dag.wireValN x (st.reg r i)) < 2 ^ 64 - δ) :
    let res := compileRnsProg δ st prog
    let M := 2 ^ 64 - δ
    let initEnv : ℕ → ZMod M := fun r => (bitVecVal (fun i => st.dag.wireValN x (st.reg r i)) : ZMod M)
    let ev := evalRnsEnv M st.nRegs initEnv prog
    (res.dag.checksHold x = true ↔ st.dag.checksHold x = true ∧ ev.1) ∧
    (∀ r, bitVecVal (fun i => res.dag.wireValN x (res.reg r i)) < M) ∧
    res.nRegs = ev.2.1 ∧
    (∀ r, (bitVecVal (fun i => res.dag.wireValN x (res.reg r i)) : ZMod M) = ev.2.2 r) := by
  induction prog generalizing st with
  | nil =>
    intro res M initEnv ev
    refine ⟨?_, hreg, rfl, fun _ => rfl⟩
    simp only [res, compileRnsProg, List.foldl_nil, ev, evalRnsEnv, and_true]
  | cons instr rest ih =>
    intro res M initEnv ev
    have hstep := stepRnsComp_spec hδ st instr x hreg
    have ih' := ih (stepRnsComp δ st instr) hstep.2.1
    dsimp only at hstep ih'
    have hres_eq : res = compileRnsProg δ (stepRnsComp δ st instr) rest := rfl
    have henv_eq :
        (fun r => (stepVal (stepRnsComp δ st instr) x r : ZMod M)) =
          match instr with
          | .const v => fun r => if r = st.nRegs then ((v % M : ℕ) : ZMod M) else initEnv r
          | .add a b => fun r => if r = st.nRegs then initEnv a + initEnv b else initEnv r
          | .sub a b => fun r => if r = st.nRegs then initEnv a - initEnv b else initEnv r
          | .mul a b => fun r => if r = st.nRegs then initEnv a * initEnv b else initEnv r
          | .checkEq _ _ => initEnv := by
      ext r
      have hr := hstep.2.2 r
      cases instr <;> exact hr
    rw [hres_eq]
    cases instr with
    | const v =>
      have henv_match : (fun r => (bitVecVal (fun i => (stepRnsComp δ st (.const v)).dag.wireValN x
          ((stepRnsComp δ st (.const v)).reg r i)) : ZMod M)) =
          fun r => if r = st.nRegs then ((v % M : ℕ) : ZMod M) else initEnv r := henv_eq
      have hn : (stepRnsComp δ st (.const v)).nRegs = st.nRegs + 1 := rfl
      rw [henv_match, hn] at ih'
      refine ⟨?_, ih'.2.1, ih'.2.2.1, ih'.2.2.2⟩
      rw [ih'.1, hstep.1]; simp only [ev, evalRnsEnv, M, and_true]
    | add a b =>
      have henv_match : (fun r => (bitVecVal (fun i => (stepRnsComp δ st (.add a b)).dag.wireValN x
          ((stepRnsComp δ st (.add a b)).reg r i)) : ZMod M)) =
          fun r => if r = st.nRegs then initEnv a + initEnv b else initEnv r := henv_eq
      have hn : (stepRnsComp δ st (.add a b)).nRegs = st.nRegs + 1 := rfl
      rw [henv_match, hn] at ih'
      refine ⟨?_, ih'.2.1, ih'.2.2.1, ih'.2.2.2⟩
      rw [ih'.1, hstep.1]; simp only [ev, evalRnsEnv, M, and_true]
    | sub a b =>
      have henv_match : (fun r => (bitVecVal (fun i => (stepRnsComp δ st (.sub a b)).dag.wireValN x
          ((stepRnsComp δ st (.sub a b)).reg r i)) : ZMod M)) =
          fun r => if r = st.nRegs then initEnv a - initEnv b else initEnv r := henv_eq
      have hn : (stepRnsComp δ st (.sub a b)).nRegs = st.nRegs + 1 := rfl
      rw [henv_match, hn] at ih'
      refine ⟨?_, ih'.2.1, ih'.2.2.1, ih'.2.2.2⟩
      rw [ih'.1, hstep.1]; simp only [ev, evalRnsEnv, M, and_true]
    | mul a b =>
      have henv_match : (fun r => (bitVecVal (fun i => (stepRnsComp δ st (.mul a b)).dag.wireValN x
          ((stepRnsComp δ st (.mul a b)).reg r i)) : ZMod M)) =
          fun r => if r = st.nRegs then initEnv a * initEnv b else initEnv r := henv_eq
      have hn : (stepRnsComp δ st (.mul a b)).nRegs = st.nRegs + 1 := rfl
      rw [henv_match, hn] at ih'
      refine ⟨?_, ih'.2.1, ih'.2.2.1, ih'.2.2.2⟩
      rw [ih'.1, hstep.1]; simp only [ev, evalRnsEnv, M, and_true]
    | checkEq a b =>
      have henv_match : (fun r => (bitVecVal (fun i => (stepRnsComp δ st (.checkEq a b)).dag.wireValN x
          ((stepRnsComp δ st (.checkEq a b)).reg r i)) : ZMod M)) = initEnv := henv_eq
      have hn : (stepRnsComp δ st (.checkEq a b)).nRegs = st.nRegs := rfl
      rw [henv_match, hn] at ih'
      refine ⟨?_, ih'.2.1, ih'.2.2.1, ih'.2.2.2⟩
      rw [ih'.1, hstep.1]; simp only [ev, evalRnsEnv, M, initEnv, stepVal, and_assoc]

/-- Shift-and-add gadget for `7 * r`: allocates `4` registers (`base .. base + 3`), result at `base + 3`, `3,666` gates. -/
def mul7Instrs (a base : ℕ) : List RnsInstr :=
  [.add a a, .add base base, .add (base + 1) (base + 1), .sub (base + 2) a]

/-- Shift-and-add gadget for `14 * r`: allocates `5` registers (`base .. base + 4`), result at `base + 4`, `4,568` gates. -/
def mul14Instrs (a base : ℕ) : List RnsInstr :=
  mul7Instrs a base ++ [.add (base + 3) (base + 3)]

@[simp] lemma mul7Instrs_nGates (a base : ℕ) : rnsProgGates (mul7Instrs a base) = 3666 := by
  simp [mul7Instrs, rnsProgGates, RnsInstr.nGates]

@[simp] lemma mul7Instrs_nChecks (a base : ℕ) : rnsProgChecks (mul7Instrs a base) = 0 := rfl
@[simp] lemma mul7Instrs_nRegs (a base : ℕ) : rnsProgRegs (mul7Instrs a base) = 4 := rfl

@[simp] lemma mul14Instrs_nGates (a base : ℕ) : rnsProgGates (mul14Instrs a base) = 4568 := by
  simp [mul14Instrs, mul7Instrs, rnsProgGates, RnsInstr.nGates]

@[simp] lemma mul14Instrs_nChecks (a base : ℕ) : rnsProgChecks (mul14Instrs a base) = 0 := rfl
@[simp] lemma mul14Instrs_nRegs (a base : ℕ) : rnsProgRegs (mul14Instrs a base) = 5 := rfl

lemma mul7Instrs_eval (M : ℕ) (env : ℕ → ZMod M) (a base : ℕ) (ha : a < base) :
    let res := evalRnsEnv M base env (mul7Instrs a base)
    res.1 = True ∧ res.2.1 = base + 4 ∧
      (∀ r < base, res.2.2 r = env r) ∧
      res.2.2 (base + 3) = 7 * env a := by
  refine ⟨rfl, ?_, fun r hr => evalRnsEnv_lt_unchanged M _ base env r hr, ?_⟩
  · rw [evalRnsEnv_nRegs]; simp
  · simp only [mul7Instrs, evalRnsEnv, ↓reduceIte,
      show a ≠ base + 2 by omega, show a ≠ base + 1 by omega, show a ≠ base by omega]
    ring

lemma mul14Instrs_eval (M : ℕ) (env : ℕ → ZMod M) (a base : ℕ) (ha : a < base) :
    let res := evalRnsEnv M base env (mul14Instrs a base)
    res.1 = True ∧ res.2.1 = base + 5 ∧
      (∀ r < base, res.2.2 r = env r) ∧
      res.2.2 (base + 4) = 14 * env a := by
  have h7 := mul7Instrs_eval M env a base ha
  have h1 : (evalRnsEnv M base env (mul14Instrs a base)).1 = True := by
    dsimp only [mul14Instrs]
    have hap := evalRnsEnv_append M base env (mul7Instrs a base) [.add (base + 3) (base + 3)]
    rw [propext hap]
    have hadd : (evalRnsEnv M (evalRnsEnv M base env (mul7Instrs a base)).2.1
        (evalRnsEnv M base env (mul7Instrs a base)).2.2 [.add (base + 3) (base + 3)]).1 = True := by
      simp [evalRnsEnv]
    simp [h7.1, hadd]
  have hsnd := evalRnsEnv_append_snd M base env (mul7Instrs a base) [.add (base + 3) (base + 3)]
  have hn : (evalRnsEnv M base env (mul7Instrs a base)).2.1 = base + 4 := h7.2.1
  refine ⟨h1, ?_, fun r hr => evalRnsEnv_lt_unchanged M _ base env r hr, ?_⟩
  · rw [evalRnsEnv_nRegs]; simp
  · dsimp only [mul14Instrs]
    rw [hsnd, hn]
    simp only [evalRnsEnv, ↓reduceIte]
    rw [h7.2.2.2]; ring

end PseudoMersenneRNS

/-! ## 6. Secp256k1 Degree-3 RNS BTNs and Functional-vs-Relational Separation -/

section Secp256k1Deg3BTN

open CheckedDAG

/-! ### 6.1 Witness Bit Layout & Codec -/

/-- Total exposed witness bits for `(x_0..x_{m-1}, c_0..c_{m-1}, q'_0..q'_{m+1})`:
`m * r + m * 256 + (m + 2) * 262`. -/
def qrrWitnessBits (m r : ℕ) : ℕ := m * r + m * 256 + (m + 2) * 262

def xBitIdx (m r : ℕ) (i : Fin m) (b : Fin r) : Fin (qrrWitnessBits m r) :=
  ⟨i.1 * r + b.1, by
    have hi := i.2; have hb := b.2
    have h1 : (i.1 + 1) * r ≤ m * r := Nat.mul_le_mul_right r hi
    unfold qrrWitnessBits; nlinarith⟩

def cBitIdx (m r : ℕ) (i : Fin m) (b : Fin 256) : Fin (qrrWitnessBits m r) :=
  ⟨m * r + i.1 * 256 + b.1, by
    have hi := i.2; have hb := b.2
    have h1 : (i.1 + 1) * 256 ≤ m * 256 := Nat.mul_le_mul_right 256 hi
    unfold qrrWitnessBits; nlinarith⟩

def qBitIdx (m r : ℕ) (k : Fin (m + 2)) (b : Fin 262) : Fin (qrrWitnessBits m r) :=
  ⟨m * r + m * 256 + k.1 * 262 + b.1, by
    have hk := k.2; have hb := b.2
    have h1 : (k.1 + 1) * 262 ≤ (m + 2) * 262 := Nat.mul_le_mul_right 262 hk
    unfold qrrWitnessBits; nlinarith⟩

def xBitWire (m r : ℕ) (i : Fin m) (b : Fin r) : ℕ := 2 + (xBitIdx m r i b).1
def cBitWire (m r : ℕ) (i : Fin m) (b : Fin 256) : ℕ := 2 + (cBitIdx m r i b).1
def qBitWire (m r : ℕ) (k : Fin (m + 2)) (b : Fin 262) : ℕ := 2 + (qBitIdx m r k b).1

lemma xBitWire_lt (m r nG : ℕ) (i : Fin m) (b : Fin r) :
    xBitWire m r i b < 2 + qrrWitnessBits m r + nG := by
  have := (xBitIdx m r i b).2; unfold xBitWire; omega

lemma cBitWire_lt (m r nG : ℕ) (i : Fin m) (b : Fin 256) :
    cBitWire m r i b < 2 + qrrWitnessBits m r + nG := by
  have := (cBitIdx m r i b).2; unfold cBitWire; omega

lemma qBitWire_lt (m r nG : ℕ) (k : Fin (m + 2)) (b : Fin 262) :
    qBitWire m r k b < 2 + qrrWitnessBits m r + nG := by
  have := (qBitIdx m r k b).2; unfold qBitWire; omega

def decodeX (m r : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (i : Fin m) : ℕ :=
  bitVecVal (fun b => w (xBitIdx m r i b))

def decodeC (m r : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (i : Fin m) : ℕ :=
  bitVecVal (fun b => w (cBitIdx m r i b))

def decodeQ (m r : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (k : Fin (m + 2)) : ℕ :=
  bitVecVal (fun b => w (qBitIdx m r k b))

lemma decodeX_lt (m r : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (i : Fin m) :
    decodeX m r w i < 2 ^ r := bitVecVal_lt _

lemma decodeC_lt (m r : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (i : Fin m) :
    decodeC m r w i < 2 ^ 256 := bitVecVal_lt _

lemma decodeQ_lt (m r : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (k : Fin (m + 2)) :
    decodeQ m r w k < 2 ^ 262 := bitVecVal_lt _

/-- Pack edge bit-vectors `(x_i, c_i, q'_k)` back into the flat `qrrWitnessBits m r` witness. -/
def packWitness (m r : ℕ)
    (xb : Fin m → Fin r → Bool)
    (cb : Fin m → Fin 256 → Bool)
    (qb : Fin (m + 2) → Fin 262 → Bool)
    (idx : Fin (qrrWitnessBits m r)) : Bool :=
  if h1 : idx.1 < m * r then
    have hr : 0 < r := by
      by_contra hr0
      have hr' : r = 0 := by omega
      subst hr'; simp at h1
    xb ⟨idx.1 / r, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩ ⟨idx.1 % r, Nat.mod_lt _ hr⟩
  else if _h2 : idx.1 < m * r + m * 256 then
    cb ⟨(idx.1 - m * r) / 256, by omega⟩ ⟨(idx.1 - m * r) % 256, by omega⟩
  else
    qb ⟨(idx.1 - (m * r + m * 256)) / 262, by
      have hid := idx.2; unfold qrrWitnessBits at hid; omega⟩
      ⟨(idx.1 - (m * r + m * 256)) % 262, by omega⟩

lemma packWitness_xBitIdx (m r : ℕ)
    (xb : Fin m → Fin r → Bool) (cb : Fin m → Fin 256 → Bool) (qb : Fin (m + 2) → Fin 262 → Bool)
    (i : Fin m) (b : Fin r) :
    packWitness m r xb cb qb (xBitIdx m r i b) = xb i b := by
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) b.2
  have hlt : i.1 * r + b.1 < m * r := by
    have hi := i.2; have hb := b.2
    have h1 : (i.1 + 1) * r ≤ m * r := Nat.mul_le_mul_right r hi
    nlinarith
  have h1 : (xBitIdx m r i b).1 < m * r := hlt
  have hdiv : (i.1 * r + b.1) / r = i.1 := by
    rw [Nat.mul_comm i.1 r, Nat.mul_add_div hr, Nat.div_eq_of_lt b.2, add_zero]
  have hmod : (i.1 * r + b.1) % r = b.1 := by
    rw [Nat.mul_comm i.1 r, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  unfold packWitness
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  exact congr (congrArg xb (Fin.ext hdiv)) (Fin.ext hmod)

lemma packWitness_cBitIdx (m r : ℕ)
    (xb : Fin m → Fin r → Bool) (cb : Fin m → Fin 256 → Bool) (qb : Fin (m + 2) → Fin 262 → Bool)
    (i : Fin m) (b : Fin 256) :
    packWitness m r xb cb qb (cBitIdx m r i b) = cb i b := by
  have hi := i.2; have hb := b.2
  have hn1 : ¬ (cBitIdx m r i b).1 < m * r := by dsimp only [cBitIdx]; omega
  have h2 : (cBitIdx m r i b).1 < m * r + m * 256 := by dsimp only [cBitIdx]; omega
  unfold packWitness
  rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h2)]
  exact congr (congrArg cb (Fin.ext (by dsimp only [cBitIdx]; omega)))
    (Fin.ext (by dsimp only [cBitIdx]; omega))

lemma packWitness_qBitIdx (m r : ℕ)
    (xb : Fin m → Fin r → Bool) (cb : Fin m → Fin 256 → Bool) (qb : Fin (m + 2) → Fin 262 → Bool)
    (k : Fin (m + 2)) (b : Fin 262) :
    packWitness m r xb cb qb (qBitIdx m r k b) = qb k b := by
  have hk := k.2; have hb := b.2
  have hn1 : ¬ (qBitIdx m r k b).1 < m * r := by dsimp only [qBitIdx]; omega
  have hn2 : ¬ (qBitIdx m r k b).1 < m * r + m * 256 := by dsimp only [qBitIdx]; omega
  unfold packWitness
  rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_right_of_eq_false (eq_false hn2)]
  exact congr (congrArg qb (Fin.ext (by dsimp only [qBitIdx]; omega)))
    (Fin.ext (by dsimp only [qBitIdx]; omega))

lemma decodeX_packWitness (m r : ℕ)
    (xb : Fin m → Fin r → Bool) (cb : Fin m → Fin 256 → Bool) (qb : Fin (m + 2) → Fin 262 → Bool)
    (i : Fin m) :
    decodeX m r (packWitness m r xb cb qb) i = bitVecVal (xb i) := by
  unfold decodeX
  exact congrArg bitVecVal (funext fun b => packWitness_xBitIdx m r xb cb qb i b)

lemma decodeC_packWitness (m r : ℕ)
    (xb : Fin m → Fin r → Bool) (cb : Fin m → Fin 256 → Bool) (qb : Fin (m + 2) → Fin 262 → Bool)
    (i : Fin m) :
    decodeC m r (packWitness m r xb cb qb) i = bitVecVal (cb i) := by
  unfold decodeC
  exact congrArg bitVecVal (funext fun b => packWitness_cBitIdx m r xb cb qb i b)

lemma decodeQ_packWitness (m r : ℕ)
    (xb : Fin m → Fin r → Bool) (cb : Fin m → Fin 256 → Bool) (qb : Fin (m + 2) → Fin 262 → Bool)
    (k : Fin (m + 2)) :
    decodeQ m r (packWitness m r xb cb qb) k = bitVecVal (qb k) := by
  unfold decodeQ
  exact congrArg bitVecVal (funext fun b => packWitness_qBitIdx m r xb cb qb k b)

lemma packWitness_eta (m r : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) :
    packWitness m r
      (fun i b => w (xBitIdx m r i b))
      (fun i b => w (cBitIdx m r i b))
      (fun k b => w (qBitIdx m r k b)) = w := by
  funext idx
  unfold packWitness
  split_ifs with h1 h2
  · have hr : 0 < r := by
      by_contra hr0; have hr' : r = 0 := by omega
      subst hr'; simp at h1
    dsimp only
    exact congrArg w (Fin.ext (by dsimp only [xBitIdx]; rw [Nat.mul_comm _ r, Nat.div_add_mod]))
  · exact congrArg w (Fin.ext (by dsimp only [cBitIdx]; omega))
  · exact congrArg w (Fin.ext (by dsimp only [qBitIdx]; omega))

/-! ### 6.2 Stage 1 (Strict Ordering) & Stage 2 (Constant Range Bounds) -/

lemma orFoldDAG_bitVecVal_pos (r : ℕ) (b : Fin r → Bool) :
    (orFoldDAG r).outputsVal b 0 = true ↔ 0 < bitVecVal b := by
  rw [orFoldDAG_spec]
  have hzero : bitVecVal b = 0 ↔ ∀ i : Fin r, b i = false := by
    unfold bitVecVal
    rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h i
      have hi := h i (Finset.mem_univ i)
      by_cases hb : b i = true
      · simp [hb] at hi
      · exact Bool.eq_false_iff.mpr hb
    · intro h i _
      simp [h i]
  constructor
  · rintro ⟨i, hi⟩
    by_contra h0
    have hz : bitVecVal b = 0 := by omega
    have hall := hzero.mp hz i
    rw [hi] at hall
    cases hall
  · intro hpos
    by_contra hno
    push Not at hno
    have hall : ∀ i : Fin r, b i = false := fun i => Bool.eq_false_iff.mpr (hno i)
    have hz := hzero.mpr hall
    omega

lemma strictOrdered_iff_chain {m r : ℕ} (hm : 0 < m) {x : Fin m → ℕ}
    (hlt : ∀ i, x i < 2 ^ r) :
    StrictOrdered r x ↔
      0 < x ⟨0, hm⟩ ∧ ∀ (i : ℕ) (hi : i + 1 < m), x ⟨i, by omega⟩ < x ⟨i + 1, hi⟩ := by
  constructor
  · intro hx
    exact ⟨(hx.1 ⟨0, hm⟩).1, fun i hi => hx.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.mk_lt_mk.mpr (by omega))⟩
  · rintro ⟨h0, hstep⟩
    have hmono : ∀ (b : ℕ) (hb : b < m) (a : ℕ) (ha : a < b), x ⟨a, by omega⟩ < x ⟨b, hb⟩ := by
      intro b
      induction b with
      | zero => intro _ a ha; omega
      | succ b ih =>
        intro hb a ha
        by_cases heq : a = b
        · subst heq; exact hstep a hb
        · exact lt_trans (ih (by omega) a (by omega)) (hstep b hb)
    refine ⟨fun i => ⟨?_, hlt i⟩, fun i j hij => hmono j.1 j.2 i.1 hij⟩
    by_cases hi0 : i.1 = 0
    · have : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [this]; exact h0
    · exact lt_trans h0 (hmono i.1 i.2 0 (by omega))

def addLtChain (m r : ℕ) : (k : ℕ) → (hk : k < m) →
    CheckedDAG (qrrWitnessBits m r) 0 → CheckedDAG (qrrWitnessBits m r) 0
  | 0, _, C => C
  | k + 1, hk, C =>
    let C1 := addLtChain m r k (by omega) C
    let C2 := C1.callSub (ltDAG r)
      (fun j => if hj : j.1 < r then xBitWire m r ⟨k, by omega⟩ ⟨j.1, hj⟩
                else xBitWire m r ⟨k + 1, hk⟩ ⟨j.1 - r, by have := j.2; omega⟩)
      (fun j => by split_ifs <;> exact xBitWire_lt m r C1.nGates _ _)
    (C2.addCheck (C2.outIdx 0) (C2.outIdx_lt 0)).withOutputs Fin.elim0 (fun o => Fin.elim0 o)

@[simp] lemma addLtChain_nGates (m r k : ℕ) (hk : k < m) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addLtChain m r k hk C).nGates = C.nGates + k * (6 * r + 1) := by
  induction k with
  | zero => simp [addLtChain]
  | succ k ih =>
    unfold addLtChain
    simp only [withOutputs_nGates, addCheck_nGates, callSub_nGates, ltDAG_nGates, ih (by omega)]
    ring

@[simp] lemma addLtChain_nChecks (m r k : ℕ) (hk : k < m) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addLtChain m r k hk C).nChecks = C.nChecks + k := by
  induction k with
  | zero => simp [addLtChain]
  | succ k ih =>
    unfold addLtChain
    simp only [withOutputs_nChecks, addCheck_nChecks, callSub_nChecks, ltDAG_nChecks, ih (by omega)]
    omega

lemma addLtChain_checksHold (m r k : ℕ) (hk : k < m)
    (C : CheckedDAG (qrrWitnessBits m r) 0) (w : Fin (qrrWitnessBits m r) → Bool) :
    (addLtChain m r k hk C).checksHold w = true ↔
      C.checksHold w = true ∧
      ∀ (i : ℕ) (hi : i + 1 ≤ k), decodeX m r w ⟨i, by omega⟩ < decodeX m r w ⟨i + 1, by omega⟩ := by
  induction k with
  | zero => simp [addLtChain]
  | succ k ih =>
    unfold addLtChain
    rw [withOutputs_checksHold, addCheck_checksHold, callSub_checksHold, ltDAG_checksHold,
      Bool.and_true, Bool.and_eq_true, ih (by omega)]
    rw [wireValN_out, callSub_outputsVal, ltDAG_spec]
    have ha : (fun i : Fin r =>
        (addLtChain m r k (by omega) C).wireValN w
          (if hj : (⟨i.1, by omega⟩ : Fin (r + r)).1 < r then xBitWire m r ⟨k, by omega⟩ ⟨i.1, hj⟩
           else xBitWire m r ⟨k + 1, hk⟩ ⟨i.1 - r, by omega⟩)) =
        fun i : Fin r => w (xBitIdx m r ⟨k, by omega⟩ i) := by
      ext i
      rw [dite_eq_left_of_eq_true (eq_true i.2)]
      exact wireValN_eq_in _ w _ _ rfl
    have hb : (fun j : Fin r =>
        (addLtChain m r k (by omega) C).wireValN w
          (if hj : (⟨r + j.1, by omega⟩ : Fin (r + r)).1 < r then xBitWire m r ⟨k, by omega⟩ ⟨r + j.1, hj⟩
           else xBitWire m r ⟨k + 1, hk⟩ ⟨r + j.1 - r, by omega⟩)) =
        fun j : Fin r => w (xBitIdx m r ⟨k + 1, hk⟩ j) := by
      ext j
      have hn : ¬ (⟨r + j.1, by omega⟩ : Fin (r + r)).1 < r := by dsimp only; omega
      rw [dite_eq_right_of_eq_false (eq_false hn)]
      exact wireValN_eq_in _ w _ _ (by dsimp only [xBitWire, xBitIdx]; omega)
    rw [ha, hb, decide_eq_true_eq]
    change (C.checksHold w = true ∧ ∀ (i : ℕ) (_ : i + 1 ≤ k), _) ∧
        decodeX m r w ⟨k, by omega⟩ < decodeX m r w ⟨k + 1, hk⟩ ↔
      C.checksHold w = true ∧ ∀ (i : ℕ) (_ : i + 1 ≤ k + 1), _
    rw [and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hprev, hlast⟩ i hi
      by_cases heq : i = k
      · subst heq; exact hlast
      · exact hprev i (by omega)
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall k (le_refl _)⟩

def addStrictOrderChecks (m r : ℕ) (hm : 0 < m)
    (C : CheckedDAG (qrrWitnessBits m r) 0) : CheckedDAG (qrrWitnessBits m r) 0 :=
  let C0 := C.callSub (orFoldDAG r) (fun j => xBitWire m r ⟨0, hm⟩ j)
    (fun j => xBitWire_lt m r C.nGates _ _)
  let C1 := (C0.addCheck (C0.outIdx 0) (C0.outIdx_lt 0)).withOutputs Fin.elim0 (fun o => Fin.elim0 o)
  addLtChain m r (m - 1) (by omega) C1

@[simp] lemma addStrictOrderChecks_nGates (m r : ℕ) (hm : 0 < m)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addStrictOrderChecks m r hm C).nGates = C.nGates + (r - 1) + (m - 1) * (6 * r + 1) := by
  unfold addStrictOrderChecks
  simp only [addLtChain_nGates, withOutputs_nGates, addCheck_nGates, callSub_nGates, orFoldDAG_nGates]

@[simp] lemma addStrictOrderChecks_nChecks (m r : ℕ) (hm : 0 < m)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addStrictOrderChecks m r hm C).nChecks = C.nChecks + m := by
  unfold addStrictOrderChecks
  simp only [addLtChain_nChecks, withOutputs_nChecks, addCheck_nChecks, callSub_nChecks, orFoldDAG_nChecks]
  omega

lemma addStrictOrderChecks_checksHold (m r : ℕ) (hm : 0 < m)
    (C : CheckedDAG (qrrWitnessBits m r) 0) (w : Fin (qrrWitnessBits m r) → Bool) :
    (addStrictOrderChecks m r hm C).checksHold w = true ↔
      C.checksHold w = true ∧ StrictOrdered r (decodeX m r w) := by
  unfold addStrictOrderChecks
  rw [addLtChain_checksHold, withOutputs_checksHold, addCheck_checksHold, callSub_checksHold,
    orFoldDAG_checksHold, Bool.and_true, Bool.and_eq_true, wireValN_out, callSub_outputsVal]
  have harg : (fun j : Fin r => C.wireValN w (xBitWire m r ⟨0, hm⟩ j)) =
      fun j : Fin r => w (xBitIdx m r ⟨0, hm⟩ j) := by
    ext j; exact wireValN_eq_in _ w _ _ rfl
  rw [harg, orFoldDAG_bitVecVal_pos]
  rw [show bitVecVal (fun j => w (xBitIdx m r ⟨0, hm⟩ j)) = decodeX m r w ⟨0, hm⟩ from rfl, and_assoc]
  refine and_congr_right fun _ => ?_
  rw [strictOrdered_iff_chain hm (decodeX_lt m r w)]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩

attribute [irreducible] addLtChain addStrictOrderChecks

/-- Assert `bitVecVal wires < bound` using `constBitsDAG w bound` and `ltDAG w` (`6 * w + 1` gates, `1` check). -/
def addLtConstCheck {nIn : ℕ} (C : CheckedDAG nIn 0) (w bound : ℕ)
    (wires : Fin w → ℕ) (hwires : ∀ i, wires i < 2 + nIn + C.nGates) : CheckedDAG nIn 0 :=
  let C1 := C.callSub (constBitsDAG w bound) Fin.elim0 (fun j => Fin.elim0 j)
  let C2 := C1.callSub (ltDAG w)
    (fun i => if hi : i.1 < w then wires ⟨i.1, hi⟩ else C1.outIdx ⟨i.1 - w, by have := i.2; omega⟩)
    (fun i => by
      have := i.2; split_ifs with hi
      · exact Nat.lt_of_lt_of_le (hwires _) (by simp only [C1, callSub_nGates, constBitsDAG_nGates]; omega)
      · exact C1.outIdx_lt ⟨i.1 - w, by omega⟩)
  (C2.addCheck (C2.outIdx 0) (C2.outIdx_lt 0)).withOutputs Fin.elim0 (fun o => Fin.elim0 o)

@[simp] lemma addLtConstCheck_nGates {nIn : ℕ} (C : CheckedDAG nIn 0) (w bound : ℕ)
    (wires : Fin w → ℕ) (hwires : ∀ i, wires i < 2 + nIn + C.nGates) :
    (addLtConstCheck C w bound wires hwires).nGates = C.nGates + (6 * w + 1) := by
  unfold addLtConstCheck
  simp only [withOutputs_nGates, addCheck_nGates, callSub_nGates, constBitsDAG_nGates, ltDAG_nGates, add_zero]

@[simp] lemma addLtConstCheck_nChecks {nIn : ℕ} (C : CheckedDAG nIn 0) (w bound : ℕ)
    (wires : Fin w → ℕ) (hwires : ∀ i, wires i < 2 + nIn + C.nGates) :
    (addLtConstCheck C w bound wires hwires).nChecks = C.nChecks + 1 := by
  unfold addLtConstCheck
  simp only [withOutputs_nChecks, addCheck_nChecks, callSub_nChecks, constBitsDAG_nChecks, ltDAG_nChecks, add_zero]

lemma addLtConstCheck_checksHold {nIn : ℕ} (C : CheckedDAG nIn 0) (w bound : ℕ)
    (hb : bound < 2 ^ w) (wires : Fin w → ℕ) (hwires : ∀ i, wires i < 2 + nIn + C.nGates)
    (x : Fin nIn → Bool) :
    (addLtConstCheck C w bound wires hwires).checksHold x = true ↔
      C.checksHold x = true ∧ bitVecVal (fun i => C.wireValN x (wires i)) < bound := by
  unfold addLtConstCheck
  set C1 := C.callSub (constBitsDAG w bound) Fin.elim0 (fun j => Fin.elim0 j)
  rw [withOutputs_checksHold, addCheck_checksHold, callSub_checksHold, ltDAG_checksHold,
    Bool.and_true, callSub_checksHold, constBitsDAG_checksHold, Bool.and_true, Bool.and_eq_true,
    wireValN_out, callSub_outputsVal, ltDAG_spec]
  have ha : (fun i : Fin w => C1.wireValN x
      (if hi : (⟨i.1, by omega⟩ : Fin (w + w)).1 < w then wires ⟨(⟨i.1, by omega⟩ : Fin (w + w)).1, hi⟩
       else C1.outIdx ⟨(⟨i.1, by omega⟩ : Fin (w + w)).1 - w, by omega⟩)) =
      fun i : Fin w => C.wireValN x (wires i) := by
    ext i
    have hi : (⟨i.1, by omega⟩ : Fin (w + w)).1 < w := i.2
    rw [dite_eq_left_of_eq_true (eq_true hi)]
    exact callSub_wireValN_of (hwires _)
  have hbound : bitVecVal (fun j : Fin w => C1.wireValN x
      (if hi : (⟨w + j.1, by omega⟩ : Fin (w + w)).1 < w then wires ⟨(⟨w + j.1, by omega⟩ : Fin (w + w)).1, hi⟩
       else C1.outIdx ⟨(⟨w + j.1, by omega⟩ : Fin (w + w)).1 - w, by omega⟩)) = bound := by
    have hvec : (fun j : Fin w => C1.wireValN x
        (if hi : (⟨w + j.1, by omega⟩ : Fin (w + w)).1 < w then wires ⟨(⟨w + j.1, by omega⟩ : Fin (w + w)).1, hi⟩
         else C1.outIdx ⟨(⟨w + j.1, by omega⟩ : Fin (w + w)).1 - w, by omega⟩)) =
        (constBitsDAG w bound).outputsVal Fin.elim0 := by
      ext j
      have hn : ¬ (⟨w + j.1, by omega⟩ : Fin (w + w)).1 < w := by dsimp only; omega
      rw [dite_eq_right_of_eq_false (eq_false hn), wireValN_out, callSub_outputsVal,
        constBitsDAG_outputsVal_any]
      exact congrArg ((constBitsDAG w bound).outputsVal Fin.elim0) (Fin.ext (by dsimp only; omega))
    rw [hvec, constBitsDAG_outputsVal, Nat.mod_eq_of_lt hb]
  rw [ha, hbound, decide_eq_true_eq]

def addCRangeChecks (m r : ℕ) : (k : ℕ) → (hk : k ≤ m) →
    CheckedDAG (qrrWitnessBits m r) 0 → CheckedDAG (qrrWitnessBits m r) 0
  | 0, _, C => C
  | k + 1, hk, C =>
    let C1 := addCRangeChecks m r k (by omega) C
    addLtConstCheck C1 256 p_secp (fun b => cBitWire m r ⟨k, hk⟩ b)
      (fun b => cBitWire_lt m r C1.nGates _ _)

@[simp] lemma addCRangeChecks_nGates (m r k : ℕ) (hk : k ≤ m)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addCRangeChecks m r k hk C).nGates = C.nGates + k * 1537 := by
  induction k with
  | zero => simp [addCRangeChecks]
  | succ k ih =>
    unfold addCRangeChecks
    simp only [addLtConstCheck_nGates, ih (by omega)]
    omega

@[simp] lemma addCRangeChecks_nChecks (m r k : ℕ) (hk : k ≤ m)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addCRangeChecks m r k hk C).nChecks = C.nChecks + k := by
  induction k with
  | zero => simp [addCRangeChecks]
  | succ k ih =>
    unfold addCRangeChecks
    simp only [addLtConstCheck_nChecks, ih (by omega)]
    omega

lemma addCRangeChecks_checksHold (m r k : ℕ) (hk : k ≤ m)
    (C : CheckedDAG (qrrWitnessBits m r) 0) (w : Fin (qrrWitnessBits m r) → Bool) :
    (addCRangeChecks m r k hk C).checksHold w = true ↔
      C.checksHold w = true ∧ ∀ (i : Fin m), i.1 < k → decodeC m r w i < p_secp := by
  induction k with
  | zero => simp [addCRangeChecks]
  | succ k ih =>
    unfold addCRangeChecks
    rw [addLtConstCheck_checksHold _ _ _ p_secp_lt_2p256, ih (by omega)]
    have hwire : bitVecVal (fun b => (addCRangeChecks m r k (by omega) C).wireValN w (cBitWire m r ⟨k, hk⟩ b)) =
        decodeC m r w ⟨k, hk⟩ := by
      unfold decodeC
      exact congrArg bitVecVal (funext fun b => wireValN_eq_in _ w _ _ rfl)
    rw [hwire, and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hprev, hlast⟩ i hi
      by_cases heq : i.1 = k
      · have hi' : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hi']; exact hlast
      · exact hprev i (by omega)
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall ⟨k, hk⟩ (Nat.lt_succ_self k)⟩

def addQRangeChecks (m r B : ℕ) : (k : ℕ) → (hk : k ≤ m + 2) →
    CheckedDAG (qrrWitnessBits m r) 0 → CheckedDAG (qrrWitnessBits m r) 0
  | 0, _, C => C
  | k + 1, hk, C =>
    let C1 := addQRangeChecks m r B k (by omega) C
    addLtConstCheck C1 262 (2 * B * p_secp) (fun b => qBitWire m r ⟨k, hk⟩ b)
      (fun b => qBitWire_lt m r C1.nGates _ _)

@[simp] lemma addQRangeChecks_nGates (m r B k : ℕ) (hk : k ≤ m + 2)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addQRangeChecks m r B k hk C).nGates = C.nGates + k * 1573 := by
  induction k with
  | zero => simp [addQRangeChecks]
  | succ k ih =>
    unfold addQRangeChecks
    simp only [addLtConstCheck_nGates, ih (by omega)]
    omega

@[simp] lemma addQRangeChecks_nChecks (m r B k : ℕ) (hk : k ≤ m + 2)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addQRangeChecks m r B k hk C).nChecks = C.nChecks + k := by
  induction k with
  | zero => simp [addQRangeChecks]
  | succ k ih =>
    unfold addQRangeChecks
    simp only [addLtConstCheck_nChecks, ih (by omega)]
    omega

lemma addQRangeChecks_checksHold (m r B k : ℕ) (hk : k ≤ m + 2) (hB : B ≤ 24)
    (C : CheckedDAG (qrrWitnessBits m r) 0) (w : Fin (qrrWitnessBits m r) → Bool) :
    (addQRangeChecks m r B k hk C).checksHold w = true ↔
      C.checksHold w = true ∧ ∀ (j : Fin (m + 2)), j.1 < k → decodeQ m r w j < 2 * B * p_secp := by
  have h2Bp_lt : 2 * B * p_secp < 2 ^ 262 := by
    have h48 : 48 * p_secp < 2 ^ 262 := by exact_mod_cast bound_48p_lt_2p262
    have hle : 2 * B * p_secp ≤ 48 * p_secp := by nlinarith
    exact lt_of_le_of_lt hle h48
  induction k with
  | zero => simp [addQRangeChecks]
  | succ k ih =>
    unfold addQRangeChecks
    have ih' := ih (by omega)
    have hstep := addLtConstCheck_checksHold
      (addQRangeChecks m r B k (by omega) C) 262 (2 * B * p_secp) h2Bp_lt
      (fun b => qBitWire m r ⟨k, hk⟩ b) (fun b => qBitWire_lt m r _ _ _) w
    have hwire : bitVecVal (fun b => (addQRangeChecks m r B k (by omega) C).wireValN w (qBitWire m r ⟨k, hk⟩ b)) =
        decodeQ m r w ⟨k, hk⟩ := by
      unfold decodeQ
      exact congrArg bitVecVal (funext fun b => wireValN_eq_in _ w _ _ rfl)
    rw [hwire] at hstep
    refine hstep.trans ⟨?_, ?_⟩
    · rintro ⟨hrec, hlast⟩
      have ⟨hc, hprev⟩ := ih'.mp hrec
      refine ⟨hc, fun j hj => ?_⟩
      by_cases heq : j.1 = k
      · have hj' : j = ⟨k, hk⟩ := Fin.ext heq
        rw [hj']; exact hlast
      · exact hprev j (by omega)
    · rintro ⟨hc, hall⟩
      exact ⟨ih'.mpr ⟨hc, fun j hj => hall j (by omega)⟩, hall ⟨k, hk⟩ (Nat.lt_succ_self k)⟩

def addRangeChecks (m r B : ℕ) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    CheckedDAG (qrrWitnessBits m r) 0 :=
  addQRangeChecks m r B (m + 2) le_rfl (addCRangeChecks m r m le_rfl C)

@[simp] lemma addRangeChecks_nGates (m r B : ℕ) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addRangeChecks m r B C).nGates = C.nGates + m * 1537 + (m + 2) * 1573 := by
  unfold addRangeChecks
  simp only [addQRangeChecks_nGates, addCRangeChecks_nGates]

@[simp] lemma addRangeChecks_nChecks (m r B : ℕ) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addRangeChecks m r B C).nChecks = C.nChecks + m + (m + 2) := by
  unfold addRangeChecks
  simp only [addQRangeChecks_nChecks, addCRangeChecks_nChecks]

lemma addRangeChecks_checksHold (m r B : ℕ) (hB : B ≤ 24)
    (C : CheckedDAG (qrrWitnessBits m r) 0) (w : Fin (qrrWitnessBits m r) → Bool) :
    (addRangeChecks m r B C).checksHold w = true ↔
      C.checksHold w = true ∧
      (∀ i : Fin m, decodeC m r w i < p_secp) ∧
      (∀ k : Fin (m + 2), decodeQ m r w k < 2 * B * p_secp) := by
  unfold addRangeChecks
  rw [addQRangeChecks_checksHold m r B (m + 2) le_rfl hB, addCRangeChecks_checksHold, and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hc, hq⟩
    exact ⟨fun i => hc i i.2, fun k => hq k k.2⟩
  · rintro ⟨hc, hq⟩
    exact ⟨fun i _ => hc i, fun k _ => hq k⟩

attribute [irreducible] addLtConstCheck addCRangeChecks addQRangeChecks addRangeChecks

/-! ### 6.3 Stage 3: Per-Modulus RNS Loader & Multi-Modulus Fold -/

private lemma le_256_64x4 : 256 ≤ 64 * (2 + 2) := by omega
private lemma le_262_64x5 : 262 ≤ 64 * (3 + 2) := by omega

private lemma callSub_withOutputs_nGates_le {nIn nOut k m nOut' : ℕ}
    (C : CheckedDAG nIn nOut) (sub : CheckedDAG k m) (args : Fin k → ℕ)
    (hargs : ∀ i, args i < 2 + nIn + C.nGates) (outs : Fin nOut' → ℕ)
    (houts : ∀ o, outs o < 2 + nIn + (C.callSub sub args hargs).nGates) :
    C.nGates ≤ ((C.callSub sub args hargs).withOutputs outs houts).nGates := by
  rw [withOutputs_nGates, callSub_nGates]
  exact Nat.le_add_right _ _

private def loadXOne (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) : RnsCompState (qrrWitnessBits m r) :=
  if h63 : r ≤ 63 then
    have hr64 : r ≤ 64 := by omega
    let dagSub := st.dag.callSub (zeroPad64DAG r hr64)
      (fun b => xBitWire m r idx b) (fun b => xBitWire_lt m r st.dag.nGates _ _)
    { dag := dagSub.withOutputs Fin.elim0 (fun o => Fin.elim0 o)
      nRegs := st.nRegs + 1
      reg := fun regIdx i => if regIdx = st.nRegs then dagSub.outIdx i else st.reg regIdx i
      reg_lt := fun regIdx i => by
        split_ifs
        · exact dagSub.outIdx_lt i
        · exact Nat.lt_of_lt_of_le (st.reg_lt regIdx i)
            (Nat.add_le_add_left (callSub_withOutputs_nGates_le _ _ _ _ _ _) _) }
  else
    let dagSub := st.dag.callSub (reduceBits_pm64_DAG 0 r δ (by cases hr <;> omega))
      (fun b => xBitWire m r idx b) (fun b => xBitWire_lt m r st.dag.nGates _ _)
    { dag := dagSub.withOutputs Fin.elim0 (fun o => Fin.elim0 o)
      nRegs := st.nRegs + 1
      reg := fun regIdx i => if regIdx = st.nRegs then dagSub.outIdx i else st.reg regIdx i
      reg_lt := fun regIdx i => by
        split_ifs
        · exact dagSub.outIdx_lt i
        · exact Nat.lt_of_lt_of_le (st.reg_lt regIdx i)
            (Nat.add_le_add_left (callSub_withOutputs_nGates_le _ _ _ _ _ _) _) }

private lemma loadXOne_nGates (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadXOne m r δ hr idx st).dag.nGates = st.dag.nGates + (if r ≤ 63 then 0 else 5772) := by
  unfold loadXOne
  by_cases h63 : r ≤ 63
  · rw [dite_eq_left_of_eq_true (eq_true h63), ite_eq_left h63]
    dsimp only; rw [withOutputs_nGates, callSub_nGates, zeroPad64DAG_nGates]
  · rw [dite_eq_right_of_eq_false (eq_false h63), ite_eq_right h63]
    dsimp only; rw [withOutputs_nGates, callSub_nGates, reduceBits_pm64_DAG_nGates]

private lemma loadXOne_nChecks (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadXOne m r δ hr idx st).dag.nChecks = st.dag.nChecks := by
  unfold loadXOne
  by_cases h63 : r ≤ 63
  · rw [dite_eq_left_of_eq_true (eq_true h63)]
    dsimp only; rw [withOutputs_nChecks, callSub_nChecks, zeroPad64DAG_nChecks, add_zero]
  · rw [dite_eq_right_of_eq_false (eq_false h63)]
    dsimp only; rw [withOutputs_nChecks, callSub_nChecks, reduceBits_pm64_DAG_nChecks, add_zero]

private lemma loadXOne_nRegs (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadXOne m r δ hr idx st).nRegs = st.nRegs + 1 := by
  unfold loadXOne
  by_cases h63 : r ≤ 63
  · rw [dite_eq_left_of_eq_true (eq_true h63)]
  · rw [dite_eq_right_of_eq_false (eq_false h63)]

private lemma loadXOne_checksHold (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    (loadXOne m r δ hr idx st).dag.checksHold w = st.dag.checksHold w := by
  unfold loadXOne
  by_cases h63 : r ≤ 63
  · rw [dite_eq_left_of_eq_true (eq_true h63)]
    dsimp only; rw [withOutputs_checksHold, callSub_checksHold, zeroPad64DAG_checksHold, Bool.and_true]
  · rw [dite_eq_right_of_eq_false (eq_false h63)]
    dsimp only; rw [withOutputs_checksHold, callSub_checksHold, reduceBits_pm64_DAG_checksHold, Bool.and_true]

private lemma loadXOne_reg_val (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (hδ : 0 < δ ∧ δ < 1024)
    (idx : Fin m) (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool)
    (regIdx : ℕ) :
    bitVecVal (fun i => (loadXOne m r δ hr idx st).dag.wireValN w
        ((loadXOne m r δ hr idx st).reg regIdx i)) =
      if regIdx = st.nRegs then decodeX m r w idx % (2 ^ 64 - δ)
      else bitVecVal (fun i => st.dag.wireValN w (st.reg regIdx i)) := by
  have h1024 : 1024 < 2 ^ 64 := by norm_num
  by_cases hreg : regIdx = st.nRegs
  · subst hreg; rw [ite_eq_left rfl]
    unfold loadXOne
    by_cases h63 : r ≤ 63
    · have hr64 : r ≤ 64 := by omega
      rw [dite_eq_left_of_eq_true (eq_true h63)]; dsimp only
      have hvec : (fun i : Fin 64 =>
          ((st.dag.callSub (zeroPad64DAG r hr64) (fun b => xBitWire m r idx b)
            (fun b => xBitWire_lt m r st.dag.nGates idx b)).withOutputs Fin.elim0 (fun o => Fin.elim0 o)).wireValN w
            (if st.nRegs = st.nRegs then (st.dag.callSub (zeroPad64DAG r hr64)
              (fun b => xBitWire m r idx b) (fun b => xBitWire_lt m r st.dag.nGates idx b)).outIdx i
             else st.reg st.nRegs i)) =
          (zeroPad64DAG r hr64).outputsVal (fun b => w (xBitIdx m r idx b)) := by
        ext i; simp only [↓reduceIte, withOutputs_wireValN, wireValN_out, callSub_outputsVal]
        exact congrArg (fun v => (zeroPad64DAG r hr64).outputsVal v i)
          (funext fun b => wireValN_eq_in _ w _ _ rfl)
      rw [hvec, zeroPad64DAG_spec hr64]
      have hlt_63 : decodeX m r w idx < 2 ^ 63 :=
        lt_of_lt_of_le (decodeX_lt m r w idx) (Nat.pow_le_pow_right (by norm_num) h63)
      have h63_lt : 2 ^ 63 < 2 ^ 64 - δ := by
        have hpow : (2 ^ 63 : ℕ) + 1024 < 2 ^ 64 := by norm_num
        omega
      exact (Nat.mod_eq_of_lt (lt_trans hlt_63 h63_lt)).symm
    · have hw : r ≤ 64 * (0 + 2) := by cases hr <;> omega
      rw [dite_eq_right_of_eq_false (eq_false h63)]; dsimp only
      have hvec : (fun i : Fin 64 =>
          ((st.dag.callSub (reduceBits_pm64_DAG 0 r δ hw) (fun b => xBitWire m r idx b)
            (fun b => xBitWire_lt m r st.dag.nGates idx b)).withOutputs Fin.elim0 (fun o => Fin.elim0 o)).wireValN w
            (if st.nRegs = st.nRegs then (st.dag.callSub (reduceBits_pm64_DAG 0 r δ hw)
              (fun b => xBitWire m r idx b) (fun b => xBitWire_lt m r st.dag.nGates idx b)).outIdx i
             else st.reg st.nRegs i)) =
          (reduceBits_pm64_DAG 0 r δ hw).outputsVal (fun b => w (xBitIdx m r idx b)) := by
        ext i; simp only [↓reduceIte, withOutputs_wireValN, wireValN_out, callSub_outputsVal]
        exact congrArg (fun v => (reduceBits_pm64_DAG 0 r δ hw).outputsVal v i)
          (funext fun b => wireValN_eq_in _ w _ _ rfl)
      rw [hvec, reduceBits_pm64_DAG_spec hw hδ]; rfl
  · rw [ite_eq_right hreg]
    refine congrArg bitVecVal (funext fun i => ?_)
    unfold loadXOne
    by_cases h63 : r ≤ 63
    · rw [dite_eq_left_of_eq_true (eq_true h63)]; dsimp only
      simp only [hreg, ↓reduceIte, withOutputs_wireValN]
      exact callSub_wireValN_of (st.reg_lt regIdx i)
    · rw [dite_eq_right_of_eq_false (eq_false h63)]; dsimp only
      simp only [hreg, ↓reduceIte, withOutputs_wireValN]
      exact callSub_wireValN_of (st.reg_lt regIdx i)

attribute [irreducible] loadXOne

def loadXRegs (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) :
    (k : ℕ) → (hk : k ≤ m) → RnsCompState (qrrWitnessBits m r) → RnsCompState (qrrWitnessBits m r)
  | 0, _, st => st
  | k + 1, hk, st => loadXOne m r δ hr ⟨k, hk⟩ (loadXRegs m r δ hr k (by omega) st)

@[simp] lemma loadXRegs_nGates (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (k : ℕ) (hk : k ≤ m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadXRegs m r δ hr k hk st).dag.nGates =
      st.dag.nGates + k * (if r ≤ 63 then 0 else 5772) := by
  induction k with
  | zero => simp [loadXRegs]
  | succ k ih =>
    unfold loadXRegs
    rw [loadXOne_nGates, ih (by omega)]
    ring

@[simp] lemma loadXRegs_nChecks (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (k : ℕ) (hk : k ≤ m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadXRegs m r δ hr k hk st).dag.nChecks = st.dag.nChecks := by
  induction k with
  | zero => simp [loadXRegs]
  | succ k ih =>
    unfold loadXRegs
    rw [loadXOne_nChecks, ih (by omega)]

@[simp] lemma loadXRegs_nRegs (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (k : ℕ) (hk : k ≤ m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadXRegs m r δ hr k hk st).nRegs = st.nRegs + k := by
  induction k with
  | zero => simp [loadXRegs]
  | succ k ih =>
    unfold loadXRegs
    rw [loadXOne_nRegs, ih (by omega)]
    omega

@[simp] lemma loadXRegs_checksHold (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (k : ℕ) (hk : k ≤ m)
    (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    (loadXRegs m r δ hr k hk st).dag.checksHold w = st.dag.checksHold w := by
  induction k with
  | zero => simp [loadXRegs]
  | succ k ih =>
    unfold loadXRegs
    rw [loadXOne_checksHold, ih (by omega)]

lemma loadXRegs_reg_lt_and_val (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (hδ : 0 < δ ∧ δ < 1024)
    (k : ℕ) (hk : k ≤ m) (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    ∀ regIdx,
      bitVecVal (fun i => (loadXRegs m r δ hr k hk st).dag.wireValN w
        ((loadXRegs m r δ hr k hk st).reg regIdx i)) =
      if hi : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k then
        decodeX m r w ⟨regIdx - st.nRegs, by omega⟩ % (2 ^ 64 - δ)
      else bitVecVal (fun i => st.dag.wireValN w (st.reg regIdx i)) := by
  induction k with
  | zero =>
    intro regIdx
    have hnot : ¬ (st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + 0) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]; rfl
  | succ k ih =>
    intro regIdx
    unfold loadXRegs
    rw [loadXOne_reg_val m r δ hr hδ ⟨k, hk⟩ _ w regIdx, ih (by omega) regIdx, loadXRegs_nRegs]
    by_cases h1 : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + (k + 1)
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      by_cases heq : regIdx = st.nRegs + k
      · rw [ite_eq_left heq]
        exact congrArg (fun x => decodeX m r w x % (2 ^ 64 - δ)) (Fin.ext (by dsimp only; omega))
      · rw [ite_eq_right heq]
        have hprev : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k := by omega
        rw [dite_eq_left_of_eq_true (eq_true hprev)]
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hne : regIdx ≠ st.nRegs + k := by omega
      have hprev : ¬ (st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k) := by omega
      rw [ite_eq_right hne, dite_eq_right_of_eq_false (eq_false hprev)]

private def loadCOne (m r δ : ℕ) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) : RnsCompState (qrrWitnessBits m r) :=
  let dagSub := st.dag.callSub (reduceBits_pm64_DAG 2 256 δ le_256_64x4)
    (fun b => cBitWire m r idx b) (fun b => cBitWire_lt m r st.dag.nGates _ _)
  { dag := dagSub.withOutputs Fin.elim0 (fun o => Fin.elim0 o)
    nRegs := st.nRegs + 1
    reg := fun regIdx i => if regIdx = st.nRegs then dagSub.outIdx i else st.reg regIdx i
    reg_lt := fun regIdx i => by
      split_ifs
      · exact dagSub.outIdx_lt i
      · exact Nat.lt_of_lt_of_le (st.reg_lt regIdx i)
          (Nat.add_le_add_left (callSub_withOutputs_nGates_le _ _ _ _ _ _) _) }

private lemma loadCOne_nGates (m r δ : ℕ) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadCOne m r δ idx st).dag.nGates = st.dag.nGates + 17316 := by
  unfold loadCOne; dsimp only
  rw [withOutputs_nGates, callSub_nGates, reduceBits_pm64_DAG_nGates]

private lemma loadCOne_nChecks (m r δ : ℕ) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadCOne m r δ idx st).dag.nChecks = st.dag.nChecks := by
  unfold loadCOne; dsimp only
  rw [withOutputs_nChecks, callSub_nChecks, reduceBits_pm64_DAG_nChecks, add_zero]

private lemma loadCOne_nRegs (m r δ : ℕ) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadCOne m r δ idx st).nRegs = st.nRegs + 1 := rfl

private lemma loadCOne_checksHold (m r δ : ℕ) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    (loadCOne m r δ idx st).dag.checksHold w = st.dag.checksHold w := by
  unfold loadCOne; dsimp only
  rw [withOutputs_checksHold, callSub_checksHold, reduceBits_pm64_DAG_checksHold, Bool.and_true]

private lemma loadCOne_reg_val (m r δ : ℕ) (hδ : 0 < δ ∧ δ < 1024) (idx : Fin m)
    (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) (regIdx : ℕ) :
    bitVecVal (fun i => (loadCOne m r δ idx st).dag.wireValN w
        ((loadCOne m r δ idx st).reg regIdx i)) =
      if regIdx = st.nRegs then decodeC m r w idx % (2 ^ 64 - δ)
      else bitVecVal (fun i => st.dag.wireValN w (st.reg regIdx i)) := by
  by_cases hreg : regIdx = st.nRegs
  · subst hreg; rw [ite_eq_left rfl]
    unfold loadCOne; dsimp only
    have hvec : (fun i : Fin 64 =>
        ((st.dag.callSub (reduceBits_pm64_DAG 2 256 δ le_256_64x4) (fun b => cBitWire m r idx b)
          (fun b => cBitWire_lt m r st.dag.nGates idx b)).withOutputs Fin.elim0 (fun o => Fin.elim0 o)).wireValN w
          (if st.nRegs = st.nRegs then (st.dag.callSub (reduceBits_pm64_DAG 2 256 δ le_256_64x4)
            (fun b => cBitWire m r idx b) (fun b => cBitWire_lt m r st.dag.nGates idx b)).outIdx i
           else st.reg st.nRegs i)) =
        (reduceBits_pm64_DAG 2 256 δ le_256_64x4).outputsVal (fun b => w (cBitIdx m r idx b)) := by
      ext i; simp only [↓reduceIte, withOutputs_wireValN, wireValN_out, callSub_outputsVal]
      exact congrArg (fun v => (reduceBits_pm64_DAG 2 256 δ le_256_64x4).outputsVal v i)
        (funext fun b => wireValN_eq_in _ w _ _ rfl)
    rw [hvec, reduceBits_pm64_DAG_spec le_256_64x4 hδ]; rfl
  · rw [ite_eq_right hreg]
    refine congrArg bitVecVal (funext fun i => ?_)
    unfold loadCOne; dsimp only; simp only [hreg, ↓reduceIte, withOutputs_wireValN]
    exact callSub_wireValN_of (st.reg_lt regIdx i)

attribute [irreducible] loadCOne

def loadCRegs (m r δ : ℕ) :
    (k : ℕ) → (hk : k ≤ m) → RnsCompState (qrrWitnessBits m r) → RnsCompState (qrrWitnessBits m r)
  | 0, _, st => st
  | k + 1, hk, st => loadCOne m r δ ⟨k, hk⟩ (loadCRegs m r δ k (by omega) st)

@[simp] lemma loadCRegs_nGates (m r δ k : ℕ) (hk : k ≤ m) (st : RnsCompState (qrrWitnessBits m r)) :
    (loadCRegs m r δ k hk st).dag.nGates = st.dag.nGates + k * 17316 := by
  induction k with
  | zero => simp [loadCRegs]
  | succ k ih =>
    unfold loadCRegs; rw [loadCOne_nGates, ih (by omega)]; ring

@[simp] lemma loadCRegs_nChecks (m r δ k : ℕ) (hk : k ≤ m) (st : RnsCompState (qrrWitnessBits m r)) :
    (loadCRegs m r δ k hk st).dag.nChecks = st.dag.nChecks := by
  induction k with
  | zero => simp [loadCRegs]
  | succ k ih =>
    unfold loadCRegs; rw [loadCOne_nChecks, ih (by omega)]

@[simp] lemma loadCRegs_nRegs (m r δ k : ℕ) (hk : k ≤ m) (st : RnsCompState (qrrWitnessBits m r)) :
    (loadCRegs m r δ k hk st).nRegs = st.nRegs + k := by
  induction k with
  | zero => simp [loadCRegs]
  | succ k ih =>
    unfold loadCRegs; rw [loadCOne_nRegs, ih (by omega)]; omega

@[simp] lemma loadCRegs_checksHold (m r δ k : ℕ) (hk : k ≤ m)
    (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    (loadCRegs m r δ k hk st).dag.checksHold w = st.dag.checksHold w := by
  induction k with
  | zero => simp [loadCRegs]
  | succ k ih =>
    unfold loadCRegs; rw [loadCOne_checksHold, ih (by omega)]

lemma loadCRegs_reg_lt_and_val (m r δ : ℕ) (hδ : 0 < δ ∧ δ < 1024)
    (k : ℕ) (hk : k ≤ m) (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    ∀ regIdx,
      bitVecVal (fun i => (loadCRegs m r δ k hk st).dag.wireValN w
        ((loadCRegs m r δ k hk st).reg regIdx i)) =
      if hi : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k then
        decodeC m r w ⟨regIdx - st.nRegs, by omega⟩ % (2 ^ 64 - δ)
      else bitVecVal (fun i => st.dag.wireValN w (st.reg regIdx i)) := by
  induction k with
  | zero =>
    intro regIdx
    have hnot : ¬ (st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + 0) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]; rfl
  | succ k ih =>
    intro regIdx
    unfold loadCRegs
    rw [loadCOne_reg_val m r δ hδ ⟨k, hk⟩ _ w regIdx, ih (by omega) regIdx, loadCRegs_nRegs]
    by_cases h1 : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + (k + 1)
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      by_cases heq : regIdx = st.nRegs + k
      · rw [ite_eq_left heq]
        exact congrArg (fun x => decodeC m r w x % (2 ^ 64 - δ)) (Fin.ext (by dsimp only; omega))
      · rw [ite_eq_right heq]
        have hprev : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k := by omega
        rw [dite_eq_left_of_eq_true (eq_true hprev)]
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hne : regIdx ≠ st.nRegs + k := by omega
      have hprev : ¬ (st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k) := by omega
      rw [ite_eq_right hne, dite_eq_right_of_eq_false (eq_false hprev)]

private def loadQOne (m r δ : ℕ) (idx : Fin (m + 2))
    (st : RnsCompState (qrrWitnessBits m r)) : RnsCompState (qrrWitnessBits m r) :=
  let dagSub := st.dag.callSub (reduceBits_pm64_DAG 3 262 δ le_262_64x5)
    (fun b => qBitWire m r idx b) (fun b => qBitWire_lt m r st.dag.nGates _ _)
  { dag := dagSub.withOutputs Fin.elim0 (fun o => Fin.elim0 o)
    nRegs := st.nRegs + 1
    reg := fun regIdx i => if regIdx = st.nRegs then dagSub.outIdx i else st.reg regIdx i
    reg_lt := fun regIdx i => by
      split_ifs
      · exact dagSub.outIdx_lt i
      · exact Nat.lt_of_lt_of_le (st.reg_lt regIdx i)
          (Nat.add_le_add_left (callSub_withOutputs_nGates_le _ _ _ _ _ _) _) }

private lemma loadQOne_nGates (m r δ : ℕ) (idx : Fin (m + 2))
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadQOne m r δ idx st).dag.nGates = st.dag.nGates + 23088 := by
  unfold loadQOne; dsimp only
  rw [withOutputs_nGates, callSub_nGates, reduceBits_pm64_DAG_nGates]

private lemma loadQOne_nChecks (m r δ : ℕ) (idx : Fin (m + 2))
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadQOne m r δ idx st).dag.nChecks = st.dag.nChecks := by
  unfold loadQOne; dsimp only
  rw [withOutputs_nChecks, callSub_nChecks, reduceBits_pm64_DAG_nChecks, add_zero]

private lemma loadQOne_nRegs (m r δ : ℕ) (idx : Fin (m + 2))
    (st : RnsCompState (qrrWitnessBits m r)) :
    (loadQOne m r δ idx st).nRegs = st.nRegs + 1 := rfl

private lemma loadQOne_checksHold (m r δ : ℕ) (idx : Fin (m + 2))
    (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    (loadQOne m r δ idx st).dag.checksHold w = st.dag.checksHold w := by
  unfold loadQOne; dsimp only
  rw [withOutputs_checksHold, callSub_checksHold, reduceBits_pm64_DAG_checksHold, Bool.and_true]

private lemma loadQOne_reg_val (m r δ : ℕ) (hδ : 0 < δ ∧ δ < 1024) (idx : Fin (m + 2))
    (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) (regIdx : ℕ) :
    bitVecVal (fun i => (loadQOne m r δ idx st).dag.wireValN w
        ((loadQOne m r δ idx st).reg regIdx i)) =
      if regIdx = st.nRegs then decodeQ m r w idx % (2 ^ 64 - δ)
      else bitVecVal (fun i => st.dag.wireValN w (st.reg regIdx i)) := by
  by_cases hreg : regIdx = st.nRegs
  · subst hreg; rw [ite_eq_left rfl]
    unfold loadQOne; dsimp only
    have hvec : (fun i : Fin 64 =>
        ((st.dag.callSub (reduceBits_pm64_DAG 3 262 δ le_262_64x5) (fun b => qBitWire m r idx b)
          (fun b => qBitWire_lt m r st.dag.nGates idx b)).withOutputs Fin.elim0 (fun o => Fin.elim0 o)).wireValN w
          (if st.nRegs = st.nRegs then (st.dag.callSub (reduceBits_pm64_DAG 3 262 δ le_262_64x5)
            (fun b => qBitWire m r idx b) (fun b => qBitWire_lt m r st.dag.nGates idx b)).outIdx i
           else st.reg st.nRegs i)) =
        (reduceBits_pm64_DAG 3 262 δ le_262_64x5).outputsVal (fun b => w (qBitIdx m r idx b)) := by
      ext i; simp only [↓reduceIte, withOutputs_wireValN, wireValN_out, callSub_outputsVal]
      exact congrArg (fun v => (reduceBits_pm64_DAG 3 262 δ le_262_64x5).outputsVal v i)
        (funext fun b => wireValN_eq_in _ w _ _ rfl)
    rw [hvec, reduceBits_pm64_DAG_spec le_262_64x5 hδ]; rfl
  · rw [ite_eq_right hreg]
    refine congrArg bitVecVal (funext fun i => ?_)
    unfold loadQOne; dsimp only; simp only [hreg, ↓reduceIte, withOutputs_wireValN]
    exact callSub_wireValN_of (st.reg_lt regIdx i)

attribute [irreducible] loadQOne

def loadQRegs (m r δ : ℕ) :
    (k : ℕ) → (hk : k ≤ m + 2) → RnsCompState (qrrWitnessBits m r) → RnsCompState (qrrWitnessBits m r)
  | 0, _, st => st
  | k + 1, hk, st => loadQOne m r δ ⟨k, hk⟩ (loadQRegs m r δ k (by omega) st)

@[simp] lemma loadQRegs_nGates (m r δ k : ℕ) (hk : k ≤ m + 2) (st : RnsCompState (qrrWitnessBits m r)) :
    (loadQRegs m r δ k hk st).dag.nGates = st.dag.nGates + k * 23088 := by
  induction k with
  | zero => simp [loadQRegs]
  | succ k ih =>
    unfold loadQRegs; rw [loadQOne_nGates, ih (by omega)]; ring

@[simp] lemma loadQRegs_nChecks (m r δ k : ℕ) (hk : k ≤ m + 2) (st : RnsCompState (qrrWitnessBits m r)) :
    (loadQRegs m r δ k hk st).dag.nChecks = st.dag.nChecks := by
  induction k with
  | zero => simp [loadQRegs]
  | succ k ih =>
    unfold loadQRegs; rw [loadQOne_nChecks, ih (by omega)]

@[simp] lemma loadQRegs_nRegs (m r δ k : ℕ) (hk : k ≤ m + 2) (st : RnsCompState (qrrWitnessBits m r)) :
    (loadQRegs m r δ k hk st).nRegs = st.nRegs + k := by
  induction k with
  | zero => simp [loadQRegs]
  | succ k ih =>
    unfold loadQRegs; rw [loadQOne_nRegs, ih (by omega)]; omega

@[simp] lemma loadQRegs_checksHold (m r δ k : ℕ) (hk : k ≤ m + 2)
    (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    (loadQRegs m r δ k hk st).dag.checksHold w = st.dag.checksHold w := by
  induction k with
  | zero => simp [loadQRegs]
  | succ k ih =>
    unfold loadQRegs; rw [loadQOne_checksHold, ih (by omega)]

lemma loadQRegs_reg_lt_and_val (m r δ : ℕ) (hδ : 0 < δ ∧ δ < 1024)
    (k : ℕ) (hk : k ≤ m + 2) (st : RnsCompState (qrrWitnessBits m r)) (w : Fin (qrrWitnessBits m r) → Bool) :
    ∀ regIdx,
      bitVecVal (fun i => (loadQRegs m r δ k hk st).dag.wireValN w
        ((loadQRegs m r δ k hk st).reg regIdx i)) =
      if hi : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k then
        decodeQ m r w ⟨regIdx - st.nRegs, by omega⟩ % (2 ^ 64 - δ)
      else bitVecVal (fun i => st.dag.wireValN w (st.reg regIdx i)) := by
  induction k with
  | zero =>
    intro regIdx
    have hnot : ¬ (st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + 0) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]; rfl
  | succ k ih =>
    intro regIdx
    unfold loadQRegs
    rw [loadQOne_reg_val m r δ hδ ⟨k, hk⟩ _ w regIdx, ih (by omega) regIdx, loadQRegs_nRegs]
    by_cases h1 : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + (k + 1)
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      by_cases heq : regIdx = st.nRegs + k
      · rw [ite_eq_left heq]
        exact congrArg (fun x => decodeQ m r w x % (2 ^ 64 - δ)) (Fin.ext (by dsimp only; omega))
      · rw [ite_eq_right heq]
        have hprev : st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k := by omega
        rw [dite_eq_left_of_eq_true (eq_true hprev)]
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hne : regIdx ≠ st.nRegs + k := by omega
      have hprev : ¬ (st.nRegs ≤ regIdx ∧ regIdx < st.nRegs + k) := by omega
      rw [ite_eq_right hne, dite_eq_right_of_eq_false (eq_false hprev)]

def initRnsEnv (m r M : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (regIdx : ℕ) : ZMod M :=
  if h1 : regIdx < m then
    ((decodeX m r w ⟨regIdx, h1⟩ % M : ℕ) : ZMod M)
  else if h2 : regIdx < 2 * m then
    ((decodeC m r w ⟨regIdx - m, by omega⟩ % M : ℕ) : ZMod M)
  else if h3 : regIdx < 3 * m + 2 then
    ((decodeQ m r w ⟨regIdx - 2 * m, by omega⟩ % M : ℕ) : ZMod M)
  else 0

def loadModulusState (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (C : CheckedDAG (qrrWitnessBits m r) 0) : RnsCompState (qrrWitnessBits m r) :=
  let st0 : RnsCompState (qrrWitnessBits m r) :=
    { dag := C, nRegs := 0, reg := fun _ _ => 0, reg_lt := fun _ _ => by omega }
  let stX := loadXRegs m r δ hr m le_rfl st0
  let stC := loadCRegs m r δ m le_rfl stX
  loadQRegs m r δ (m + 2) le_rfl stC

@[simp] lemma loadModulusState_nGates (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (loadModulusState m r δ hr C).dag.nGates =
      C.nGates + m * (if r ≤ 63 then 0 else 5772) + m * 17316 + (m + 2) * 23088 := by
  unfold loadModulusState
  simp only [loadQRegs_nGates, loadCRegs_nGates, loadXRegs_nGates]

@[simp] lemma loadModulusState_nChecks (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (loadModulusState m r δ hr C).dag.nChecks = C.nChecks := by
  unfold loadModulusState
  simp only [loadQRegs_nChecks, loadCRegs_nChecks, loadXRegs_nChecks]

@[simp] lemma loadModulusState_nRegs (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (loadModulusState m r δ hr C).nRegs = 3 * m + 2 := by
  unfold loadModulusState
  simp only [loadQRegs_nRegs, loadCRegs_nRegs, loadXRegs_nRegs]
  ring

@[simp] lemma loadModulusState_checksHold (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (C : CheckedDAG (qrrWitnessBits m r) 0) (w : Fin (qrrWitnessBits m r) → Bool) :
    (loadModulusState m r δ hr C).dag.checksHold w = C.checksHold w := by
  unfold loadModulusState
  simp only [loadQRegs_checksHold, loadCRegs_checksHold, loadXRegs_checksHold]

lemma loadModulusState_reg_spec (m r δ : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (hδ : 0 < δ ∧ δ < 1024)
    (C : CheckedDAG (qrrWitnessBits m r) 0) (w : Fin (qrrWitnessBits m r) → Bool) :
    (∀ regIdx, bitVecVal (fun i => (loadModulusState m r δ hr C).dag.wireValN w
        ((loadModulusState m r δ hr C).reg regIdx i)) < 2 ^ 64 - δ) ∧
    (∀ regIdx, ((bitVecVal (fun i => (loadModulusState m r δ hr C).dag.wireValN w
        ((loadModulusState m r δ hr C).reg regIdx i)) : ℕ) : ZMod (2 ^ 64 - δ)) =
      initRnsEnv m r (2 ^ 64 - δ) w regIdx) := by
  have h1024 : 1024 < 2 ^ 64 := by norm_num
  have hM_pos : 0 < 2 ^ 64 - δ := by omega
  have hval : ∀ regIdx,
      bitVecVal (fun i => (loadModulusState m r δ hr C).dag.wireValN w
        ((loadModulusState m r δ hr C).reg regIdx i)) =
      if h1 : regIdx < m then decodeX m r w ⟨regIdx, h1⟩ % (2 ^ 64 - δ)
      else if h2 : regIdx < 2 * m then decodeC m r w ⟨regIdx - m, by omega⟩ % (2 ^ 64 - δ)
      else if h3 : regIdx < 3 * m + 2 then decodeQ m r w ⟨regIdx - 2 * m, by omega⟩ % (2 ^ 64 - δ)
      else 0 := by
    intro regIdx
    unfold loadModulusState
    rw [loadQRegs_reg_lt_and_val m r δ hδ, loadCRegs_reg_lt_and_val m r δ hδ,
      loadXRegs_reg_lt_and_val m r δ hr hδ]
    simp only [loadCRegs_nRegs, loadXRegs_nRegs, Nat.zero_add]
    have h0 : bitVecVal (fun _ : Fin 64 => C.wireValN w 0) = 0 := by
      have hfalse : (fun _ : Fin 64 => C.wireValN w 0) = fun _ => false := by
        ext _; exact wireValN_const0 C w
      rw [hfalse]; unfold bitVecVal; simp
    by_cases h1 : regIdx < m
    · have hnq : ¬ (m + m ≤ regIdx ∧ regIdx < m + m + (m + 2)) := by omega
      have hnc : ¬ (m ≤ regIdx ∧ regIdx < m + m) := by omega
      have hx : 0 ≤ regIdx ∧ regIdx < m := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnq),
        dite_eq_right_of_eq_false (eq_false hnc),
        dite_eq_left_of_eq_true (eq_true hx),
        dite_eq_left_of_eq_true (eq_true h1)]
      exact congrArg (fun x => decodeX m r w x % (2 ^ 64 - δ)) (Fin.ext (by dsimp only; omega))
    · by_cases h2 : regIdx < 2 * m
      · have hnq : ¬ (m + m ≤ regIdx ∧ regIdx < m + m + (m + 2)) := by omega
        have hc : m ≤ regIdx ∧ regIdx < m + m := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnq),
          dite_eq_left_of_eq_true (eq_true hc),
          dite_eq_right_of_eq_false (eq_false h1),
          dite_eq_left_of_eq_true (eq_true h2)]
      · by_cases h3 : regIdx < 3 * m + 2
        · have hq : m + m ≤ regIdx ∧ regIdx < m + m + (m + 2) := by omega
          rw [dite_eq_left_of_eq_true (eq_true hq),
            dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2),
            dite_eq_left_of_eq_true (eq_true h3)]
          exact congrArg (fun q => decodeQ m r w q % (2 ^ 64 - δ)) (Fin.ext (by dsimp only; omega))
        · have hnq : ¬ (m + m ≤ regIdx ∧ regIdx < m + m + (m + 2)) := by omega
          have hnc : ¬ (m ≤ regIdx ∧ regIdx < m + m) := by omega
          have hnx : ¬ (0 ≤ regIdx ∧ regIdx < m) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hnq),
            dite_eq_right_of_eq_false (eq_false hnc),
            dite_eq_right_of_eq_false (eq_false hnx),
            dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2),
            dite_eq_right_of_eq_false (eq_false h3)]
          exact h0
  refine ⟨fun regIdx => ?_, fun regIdx => ?_⟩
  · rw [hval regIdx]
    by_cases h1 : regIdx < m
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact Nat.mod_lt _ hM_pos
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : regIdx < 2 * m
      · rw [dite_eq_left_of_eq_true (eq_true h2)]; exact Nat.mod_lt _ hM_pos
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        by_cases h3 : regIdx < 3 * m + 2
        · rw [dite_eq_left_of_eq_true (eq_true h3)]; exact Nat.mod_lt _ hM_pos
        · rw [dite_eq_right_of_eq_false (eq_false h3)]; exact hM_pos
  · rw [hval regIdx]; unfold initRnsEnv
    by_cases h1 : regIdx < m
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1)]
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : regIdx < 2 * m
      · rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2)]
      · rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h2)]
        by_cases h3 : regIdx < 3 * m + 2
        · rw [dite_eq_left_of_eq_true (eq_true h3), dite_eq_left_of_eq_true (eq_true h3)]
        · rw [dite_eq_right_of_eq_false (eq_false h3), dite_eq_right_of_eq_false (eq_false h3)]
          exact Nat.cast_zero

attribute [irreducible] loadXRegs loadCRegs loadQRegs loadModulusState

def addOneModulusChecks (m r : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (j : Fin 9)
    (C : CheckedDAG (qrrWitnessBits m r) 0) : CheckedDAG (qrrWitnessBits m r) 0 :=
  (compileRnsProg (secpRnsDeltas j)
    (loadModulusState m r (secpRnsDeltas j) hr C)
    (prog (secpRnsModuli j))).dag

lemma addOneModulusChecks_nGates (m r : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (j : Fin 9) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addOneModulusChecks m r hr prog j C).nGates =
      C.nGates + (m * (if r ≤ 63 then 0 else 5772) + m * 17316 + (m + 2) * 23088) +
        rnsProgGates (prog (secpRnsModuli j)) := by
  unfold addOneModulusChecks
  rw [compileRnsProg_nGates, loadModulusState_nGates]
  ring

lemma addOneModulusChecks_nChecks (m r : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (j : Fin 9) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addOneModulusChecks m r hr prog j C).nChecks =
      C.nChecks + rnsProgChecks (prog (secpRnsModuli j)) := by
  unfold addOneModulusChecks
  rw [compileRnsProg_nChecks, loadModulusState_nChecks]

lemma addOneModulusChecks_checksHold (m r : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (j : Fin 9) (C : CheckedDAG (qrrWitnessBits m r) 0)
    (w : Fin (qrrWitnessBits m r) → Bool) :
    (addOneModulusChecks m r hr prog j C).checksHold w = true ↔
      C.checksHold w = true ∧
      (evalRnsEnv (secpRnsModuli j) (3 * m + 2) (initRnsEnv m r (secpRnsModuli j) w)
        (prog (secpRnsModuli j))).1 := by
  unfold addOneModulusChecks
  have hδ := secpRnsDeltas_bounds j
  have hM : secpRnsModuli j = 2 ^ 64 - secpRnsDeltas j := secpRnsModuli_eq_sub_delta j
  have hst := loadModulusState_reg_spec m r (secpRnsDeltas j) hr hδ C w
  have hcomp := (compileRnsProg_spec hδ
    (loadModulusState m r (secpRnsDeltas j) hr C) (prog (secpRnsModuli j)) w hst.1).1
  rw [hcomp, loadModulusState_checksHold, loadModulusState_nRegs]
  have henv : (fun r' => (bitVecVal (fun i =>
      (loadModulusState m r (secpRnsDeltas j) hr C).dag.wireValN w
        ((loadModulusState m r (secpRnsDeltas j) hr C).reg r' i)) : ZMod (2 ^ 64 - secpRnsDeltas j))) =
      initRnsEnv m r (2 ^ 64 - secpRnsDeltas j) w := funext hst.2
  rw [henv, ← hM]

def addAllModuliChecks (m r : ℕ) (hr : r ≤ 63 ∨ r ≤ 128) (prog : ℕ → List RnsInstr) :
    (k : ℕ) → (hk : k ≤ 9) → CheckedDAG (qrrWitnessBits m r) 0 → CheckedDAG (qrrWitnessBits m r) 0
  | 0, _, C => C
  | k + 1, hk, C =>
    addOneModulusChecks m r hr prog ⟨k, hk⟩ (addAllModuliChecks m r hr prog k (by omega) C)

lemma addAllModuliChecks_nGates (m r : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (progGates : ℕ)
    (hpg : ∀ j : Fin 9, rnsProgGates (prog (secpRnsModuli j)) = progGates)
    (k : ℕ) (hk : k ≤ 9) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addAllModuliChecks m r hr prog k hk C).nGates =
      C.nGates + k * ((m * (if r ≤ 63 then 0 else 5772) + m * 17316 + (m + 2) * 23088) + progGates) := by
  induction k with
  | zero => simp [addAllModuliChecks]
  | succ k ih =>
    unfold addAllModuliChecks
    rw [addOneModulusChecks_nGates, ih (by omega), hpg ⟨k, hk⟩]
    ring

lemma addAllModuliChecks_nChecks (m r : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (progChecks : ℕ)
    (hpc : ∀ j : Fin 9, rnsProgChecks (prog (secpRnsModuli j)) = progChecks)
    (k : ℕ) (hk : k ≤ 9) (C : CheckedDAG (qrrWitnessBits m r) 0) :
    (addAllModuliChecks m r hr prog k hk C).nChecks = C.nChecks + k * progChecks := by
  induction k with
  | zero => simp [addAllModuliChecks]
  | succ k ih =>
    unfold addAllModuliChecks
    rw [addOneModulusChecks_nChecks, ih (by omega), hpc ⟨k, hk⟩]
    ring

lemma addAllModuliChecks_checksHold (m r : ℕ) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (k : ℕ) (hk : k ≤ 9)
    (C : CheckedDAG (qrrWitnessBits m r) 0) (w : Fin (qrrWitnessBits m r) → Bool) :
    (addAllModuliChecks m r hr prog k hk C).checksHold w = true ↔
      C.checksHold w = true ∧
      ∀ (j : Fin 9), j.1 < k →
        (evalRnsEnv (secpRnsModuli j) (3 * m + 2) (initRnsEnv m r (secpRnsModuli j) w)
          (prog (secpRnsModuli j))).1 := by
  induction k with
  | zero => simp [addAllModuliChecks]
  | succ k ih =>
    unfold addAllModuliChecks
    rw [addOneModulusChecks_checksHold, ih (by omega), and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hprev, hlast⟩ j hj
      by_cases heq : j.1 = k
      · have hj' : j = ⟨k, hk⟩ := Fin.ext heq
        rw [hj']; exact hlast
      · exact hprev j (by omega)
    · intro hall
      exact ⟨fun j hj => hall j (by omega), hall ⟨k, hk⟩ (Nat.lt_succ_self k)⟩

def mkQRRCheckDAG (m r B : ℕ) (hm : 0 < m) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) : CheckedDAG (qrrWitnessBits m r) 0 :=
  addAllModuliChecks m r hr prog 9 le_rfl
    (addRangeChecks m r B
      (addStrictOrderChecks m r hm (emptyDAG (qrrWitnessBits m r))))

lemma mkQRRCheckDAG_nGates (m r B : ℕ) (hm : 0 < m) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (progGates : ℕ)
    (hpg : ∀ j : Fin 9, rnsProgGates (prog (secpRnsModuli j)) = progGates) :
    (mkQRRCheckDAG m r B hm hr prog).nGates =
      (r - 1) + (m - 1) * (6 * r + 1) + m * 1537 + (m + 2) * 1573 +
        9 * (m * (if r ≤ 63 then 0 else 5772) + m * 17316 + (m + 2) * 23088 + progGates) := by
  unfold mkQRRCheckDAG
  rw [addAllModuliChecks_nGates _ _ _ _ progGates hpg]
  simp only [addRangeChecks_nGates, addStrictOrderChecks_nGates, emptyDAG_nGates]
  ring

lemma mkQRRCheckDAG_nChecks (m r B : ℕ) (hm : 0 < m) (hr : r ≤ 63 ∨ r ≤ 128)
    (prog : ℕ → List RnsInstr) (progChecks : ℕ)
    (hpc : ∀ j : Fin 9, rnsProgChecks (prog (secpRnsModuli j)) = progChecks) :
    (mkQRRCheckDAG m r B hm hr prog).nChecks = m + m + (m + 2) + 9 * progChecks := by
  unfold mkQRRCheckDAG
  rw [addAllModuliChecks_nChecks _ _ _ _ progChecks hpc]
  simp only [addRangeChecks_nChecks, addStrictOrderChecks_nChecks, emptyDAG_nChecks]
  omega

lemma mkQRRCheckDAG_checksHold (m r B : ℕ) (hm : 0 < m) (hr : r ≤ 63 ∨ r ≤ 128)
    (hB : B ≤ 24) (prog : ℕ → List RnsInstr) (w : Fin (qrrWitnessBits m r) → Bool) :
    (mkQRRCheckDAG m r B hm hr prog).checksHold w = true ↔
      StrictOrdered r (decodeX m r w) ∧
      (∀ i : Fin m, decodeC m r w i < p_secp) ∧
      (∀ k : Fin (m + 2), decodeQ m r w k < 2 * B * p_secp) ∧
      (∀ j : Fin 9,
        (evalRnsEnv (secpRnsModuli j) (3 * m + 2) (initRnsEnv m r (secpRnsModuli j) w)
          (prog (secpRnsModuli j))).1) := by
  unfold mkQRRCheckDAG
  rw [addAllModuliChecks_checksHold, addRangeChecks_checksHold m r B hB,
    addStrictOrderChecks_checksHold, eq_true (emptyDAG_checksHold _ w), true_and, and_assoc, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h j => h j j.2, fun h j _ => h j⟩

attribute [irreducible] addOneModulusChecks addAllModuliChecks mkQRRCheckDAG

/-! ### 6.4 Constructive `#P` Partition-Function Bridge -/

theorem checkedDAG_Z_eq_mkQRRBitExposedBTN_Z
    (m r B : ℕ) (_hB : B ≤ 24)
    (L_eval : (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (C : CheckedDAG (qrrWitnessBits m r) 0)
    (hspec : ∀ w : Fin (qrrWitnessBits m r) → Bool,
      C.checksHold w = true ↔
        StrictOrdered r (decodeX m r w) ∧
        (∀ i : Fin m, decodeC m r w i < p_secp) ∧
        (∀ k : Fin (m + 2), decodeQ m r w k < 2 * B * p_secp) ∧
        (∀ (j : Fin 9) (k : Fin (m + 2)),
          ((L_eval (fun i => ((decodeX m r w i % secpRnsModuli j : ℕ) : ℤ))
                   (fun i => ((decodeC m r w i % secpRnsModuli j : ℕ) : ℤ)) k : ℤ) : ZMod (secpRnsModuli j)) =
          ((((decodeQ m r w k % secpRnsModuli j : ℕ) : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int :
            ZMod (secpRnsModuli j)))) :
    C.toDegree3BTN.Z = (mkQRRBitExposedBTN m r B L_eval).Z := by
  rw [toDegree3BTN_Z, BipartiteBTN.Z_eq_card_valid]
  have hcon_equiv : ∀ (j : Fin 9) (k : Fin (m + 2)) (xv : Fin m → ℕ) (cv : Fin m → ℕ) (qv : ℕ),
      ((secpRnsModuli j : ℤ) ∣
        L_eval (fun i => ((xv i % secpRnsModuli j : ℕ) : ℤ))
               (fun i => ((cv i % secpRnsModuli j : ℕ) : ℤ)) k -
          (((qv % secpRnsModuli j : ℕ) : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int) ↔
      ((L_eval (fun i => ((xv i % secpRnsModuli j : ℕ) : ℤ))
               (fun i => ((cv i % secpRnsModuli j : ℕ) : ℤ)) k : ℤ) : ZMod (secpRnsModuli j)) =
      ((((qv % secpRnsModuli j : ℕ) : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int : ZMod (secpRnsModuli j)) := by
    intro j k xv cv qv
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, sub_eq_zero]
  have hx_lt_min : ∀ (w : Fin (qrrWitnessBits m r) → Bool) (i : Fin m) (j : Fin 9),
      decodeX m r w i % secpRnsModuli j < 2 ^ min r 64 := by
    intro w i j
    by_cases h64 : r ≤ 64
    · rw [min_eq_left h64]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (decodeX_lt m r w i)
    · rw [min_eq_right (by omega)]
      exact lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
  have hc_lt64 : ∀ (n : ℕ) (j : Fin 9), n % secpRnsModuli j < 2 ^ 64 := fun n j =>
    lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨w, hw⟩ =>
        let h := (hspec w).mp hw
        ⟨fun e => match e with
          | .inl (.inl (i, b)) => w (xBitIdx m r i b)
          | .inl (.inr (.inl (i, j, b))) => ofNatBits (min r 64) (decodeX m r w i % secpRnsModuli j) b
          | .inl (.inr (.inr (.inl (i, j, b)))) => ofNatBits 64 (decodeC m r w i % secpRnsModuli j) b
          | .inl (.inr (.inr (.inr (k, j, b)))) => ofNatBits 64 (decodeQ m r w k % secpRnsModuli j) b
          | .inr (.inl (i, b)) => w (cBitIdx m r i b)
          | .inr (.inr (k, b)) => w (qBitIdx m r k b),
         ⟨fun u => match u with
          | .inl i => ⟨decodeX_lt m r w i, fun j => bitVecVal_ofNatBits (hx_lt_min w i j)⟩
          | .inr (.inl i) => ⟨h.2.1 i, fun j => bitVecVal_ofNatBits (hc_lt64 _ j)⟩
          | .inr (.inr k) => ⟨h.2.2.1 k, fun j => bitVecVal_ofNatBits (hc_lt64 _ j)⟩,
          fun v => match v with
          | .inl () => h.1
          | .inr (.inl i) => h.2.1 i
          | .inr (.inr (.inl k)) => h.2.2.1 k
          | .inr (.inr (.inr j)) => fun k => by
            dsimp only [mkQRRBitExposedBTN]
            have hx_eq : (fun i => ((bitVecVal (fun b => ofNatBits (min r 64)
                (decodeX m r w i % secpRnsModuli j) b) : ℕ) : ℤ)) =
                fun i => ((decodeX m r w i % secpRnsModuli j : ℕ) : ℤ) := by
              funext i; exact congrArg (fun n : ℕ => (n : ℤ)) (bitVecVal_ofNatBits (hx_lt_min w i j))
            have hc_eq : (fun i => ((bitVecVal (fun b => ofNatBits 64
                (decodeC m r w i % secpRnsModuli j) b) : ℕ) : ℤ)) =
                fun i => ((decodeC m r w i % secpRnsModuli j : ℕ) : ℤ) := by
              funext i; exact congrArg (fun n : ℕ => (n : ℤ)) (bitVecVal_ofNatBits (hc_lt64 _ j))
            have hq_eq : bitVecVal (fun b => ofNatBits 64 (decodeQ m r w k % secpRnsModuli j) b) =
                decodeQ m r w k % secpRnsModuli j := bitVecVal_ofNatBits (hc_lt64 _ j)
            rw [hx_eq, hc_eq, hq_eq, hcon_equiv]
            exact h.2.2.2 j k⟩⟩
      invFun := fun ⟨τ, hvar, hcon⟩ =>
        let w := packWitness m r
          (fun i b => τ (.inl (.inl (i, b))))
          (fun i b => τ (.inr (.inl (i, b))))
          (fun k b => τ (.inr (.inr (k, b))))
        ⟨w, (hspec w).mpr ⟨by
            have hord : StrictOrdered r (fun i => bitVecVal (fun b => τ (.inl (.inl (i, b))))) := hcon (.inl ())
            have heq : decodeX m r w = fun i => bitVecVal (fun b => τ (.inl (.inl (i, b)))) :=
              funext fun i => decodeX_packWitness m r _ _ _ i
            rw [heq]; exact hord,
          fun i => by
            rw [decodeC_packWitness]; exact (hvar (.inr (.inl i))).1,
          fun k => by
            rw [decodeQ_packWitness]; exact (hvar (.inr (.inr k))).1,
          fun j k => by
            rw [← hcon_equiv]
            have hx_res : ∀ i, decodeX m r w i % secpRnsModuli j =
                bitVecVal (fun b => τ (.inl (.inr (.inl (i, j, b))))) := fun i => by
              rw [decodeX_packWitness]; exact ((hvar (.inl i)).2 j).symm
            have hc_res : ∀ i, decodeC m r w i % secpRnsModuli j =
                bitVecVal (fun b => τ (.inl (.inr (.inr (.inl (i, j, b)))))) := fun i => by
              rw [decodeC_packWitness]; exact ((hvar (.inr (.inl i))).2 j).symm
            have hq_res : decodeQ m r w k % secpRnsModuli j =
                bitVecVal (fun b => τ (.inl (.inr (.inr (.inr (k, j, b)))))) := by
              rw [decodeQ_packWitness]; exact ((hvar (.inr (.inr k))).2 j).symm
            simp_rw [hx_res, hc_res, hq_res]
            exact hcon (.inr (.inr (.inr j))) k⟩⟩
      left_inv := fun ⟨w, _⟩ => by
        apply Subtype.ext; exact packWitness_eta m r w
      right_inv := fun ⟨τ, hvar, _⟩ => by
        refine Subtype.ext (funext fun e => ?_)
        have hx_res : ∀ i j, bitVecVal (fun b => τ (.inl (.inl (i, b)))) % secpRnsModuli j =
            bitVecVal (fun b => τ (.inl (.inr (.inl (i, j, b))))) :=
          fun i j => ((hvar (.inl i)).2 j).symm
        have hc_res : ∀ i j, bitVecVal (fun b => τ (.inr (.inl (i, b)))) % secpRnsModuli j =
            bitVecVal (fun b => τ (.inl (.inr (.inr (.inl (i, j, b)))))) :=
          fun i j => ((hvar (.inr (.inl i))).2 j).symm
        have hq_res : ∀ k j, bitVecVal (fun b => τ (.inr (.inr (k, b)))) % secpRnsModuli j =
            bitVecVal (fun b => τ (.inl (.inr (.inr (.inr (k, j, b)))))) :=
          fun k j => ((hvar (.inr (.inr k))).2 j).symm
        rcases e with (⟨i, b⟩ | ⟨i, j, b⟩ | ⟨i, j, b⟩ | ⟨k, j, b⟩) | ⟨i, b⟩ | ⟨k, b⟩
        · dsimp only; exact packWitness_xBitIdx m r _ _ _ i b
        · dsimp only; rw [decodeX_packWitness, hx_res i j, ofNatBits_bitVecVal]
        · dsimp only; rw [decodeC_packWitness, hc_res i j, ofNatBits_bitVecVal]
        · dsimp only; rw [decodeQ_packWitness, hq_res k j, ofNatBits_bitVecVal]
        · dsimp only; exact packWitness_cBitIdx m r _ _ _ i b
        · dsimp only; exact packWitness_qBitIdx m r _ _ _ k b }

/-! ### 6.5 Modular Straight-Line RNS Programs for `m = 3, 5, 7` -/

/-- Check `(q'_k - B*p) * p = L_k` for a list of `(qReg, lReg)` pairs (`31,436` gates & `1` check per pair). -/
def qCheckListProg (pReg bpReg : ℕ) : ℕ → List (ℕ × ℕ) → List RnsInstr
  | _, [] => []
  | base, (qReg, lReg) :: rest =>
    [.sub qReg bpReg, .mul base pReg, .checkEq (base + 1) lReg] ++
      qCheckListProg pReg bpReg (base + 2) rest

lemma qCheckListProg_nGates (pReg bpReg base : ℕ) (pairs : List (ℕ × ℕ)) :
    rnsProgGates (qCheckListProg pReg bpReg base pairs) = 31436 * pairs.length := by
  induction pairs generalizing base with
  | nil => simp [qCheckListProg]
  | cons hd rest ih =>
    rcases hd with ⟨qReg, lReg⟩
    unfold qCheckListProg
    rw [rnsProgGates_append, ih (base + 2)]
    simp only [rnsProgGates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      RnsInstr.nGates, List.length_cons]
    ring

lemma qCheckListProg_nChecks (pReg bpReg base : ℕ) (pairs : List (ℕ × ℕ)) :
    rnsProgChecks (qCheckListProg pReg bpReg base pairs) = pairs.length := by
  induction pairs generalizing base with
  | nil => simp [qCheckListProg]
  | cons hd rest ih =>
    rcases hd with ⟨qReg, lReg⟩
    unfold qCheckListProg
    rw [rnsProgChecks_append, ih (base + 2)]
    simp only [rnsProgChecks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      RnsInstr.nChecks, List.length_cons]
    ring

private lemma qCheckListProg_eval_congr (M pReg bpReg base curBase : ℕ)
    (hle : base ≤ curBase) (hp : pReg < base) (hbp : bpReg < base)
    (pairs : List (ℕ × ℕ)) (hpairs : ∀ pr ∈ pairs, pr.1 < base ∧ pr.2 < base)
    (env1 env2 : ℕ → ZMod M) (henv : ∀ r < base, env1 r = env2 r) :
    (evalRnsEnv M curBase env1 (qCheckListProg pReg bpReg curBase pairs)).1 ↔
      (evalRnsEnv M curBase env2 (qCheckListProg pReg bpReg curBase pairs)).1 := by
  induction pairs generalizing curBase env1 env2 with
  | nil => simp [qCheckListProg, evalRnsEnv]
  | cons hd rest ih =>
    rcases hd with ⟨qReg, lReg⟩
    have hq_lt : qReg < base := (hpairs (qReg, lReg) (List.mem_cons_self ..)).1
    have hl_lt : lReg < base := (hpairs (qReg, lReg) (List.mem_cons_self ..)).2
    have hrest : ∀ pr ∈ rest, pr.1 < base ∧ pr.2 < base :=
      fun pr hpr => hpairs pr (List.mem_cons_of_mem _ hpr)
    unfold qCheckListProg
    rw [evalRnsEnv_append, evalRnsEnv_append]
    have hhd1 : (evalRnsEnv M curBase env1 [.sub qReg bpReg, .mul curBase pReg, .checkEq (curBase + 1) lReg]).1 ↔
        (env1 qReg - env1 bpReg) * env1 pReg = env1 lReg := by
      simp only [evalRnsEnv, ↓reduceIte,
        show pReg ≠ curBase by omega, show lReg ≠ curBase + 1 by omega,
        show lReg ≠ curBase by omega, and_true]
    have hhd2 : (evalRnsEnv M curBase env2 [.sub qReg bpReg, .mul curBase pReg, .checkEq (curBase + 1) lReg]).1 ↔
        (env2 qReg - env2 bpReg) * env2 pReg = env2 lReg := by
      simp only [evalRnsEnv, ↓reduceIte,
        show pReg ≠ curBase by omega, show lReg ≠ curBase + 1 by omega,
        show lReg ≠ curBase by omega, and_true]
    have hhd_eq : (evalRnsEnv M curBase env1 [.sub qReg bpReg, .mul curBase pReg, .checkEq (curBase + 1) lReg]).1 ↔
        (evalRnsEnv M curBase env2 [.sub qReg bpReg, .mul curBase pReg, .checkEq (curBase + 1) lReg]).1 := by
      rw [hhd1, hhd2, henv qReg hq_lt, henv bpReg hbp, henv pReg hp, henv lReg hl_lt]
    have hcur1 : (evalRnsEnv M curBase env1 [.sub qReg bpReg, .mul curBase pReg, .checkEq (curBase + 1) lReg]).2.1 =
        curBase + 2 := by
      rw [evalRnsEnv_nRegs]; simp [rnsProgRegs, RnsInstr.nRegs]
    have hcur2 : (evalRnsEnv M curBase env2 [.sub qReg bpReg, .mul curBase pReg, .checkEq (curBase + 1) lReg]).2.1 =
        curBase + 2 := by
      rw [evalRnsEnv_nRegs]; simp [rnsProgRegs, RnsInstr.nRegs]
    rw [hhd_eq, hcur1, hcur2]
    refine and_congr_right fun _ => ih (curBase + 2) (by omega) hrest _ _ fun r hr => ?_
    rw [evalRnsEnv_lt_unchanged M _ curBase env1 r (by omega),
        evalRnsEnv_lt_unchanged M _ curBase env2 r (by omega)]
    exact henv r hr

lemma qCheckListProg_eval (M pReg bpReg base : ℕ)
    (hp : pReg < base) (hbp : bpReg < base)
    (pairs : List (ℕ × ℕ)) (hpairs : ∀ pr ∈ pairs, pr.1 < base ∧ pr.2 < base)
    (env : ℕ → ZMod M) :
    (evalRnsEnv M base env (qCheckListProg pReg bpReg base pairs)).1 ↔
      ∀ pr ∈ pairs, (env pr.1 - env bpReg) * env pReg = env pr.2 := by
  induction pairs generalizing base env with
  | nil => simp [qCheckListProg, evalRnsEnv]
  | cons hd rest ih =>
    rcases hd with ⟨qReg, lReg⟩
    have hq_lt : qReg < base := (hpairs (qReg, lReg) (List.mem_cons_self ..)).1
    have hl_lt : lReg < base := (hpairs (qReg, lReg) (List.mem_cons_self ..)).2
    have hrest : ∀ pr ∈ rest, pr.1 < base ∧ pr.2 < base :=
      fun pr hpr => hpairs pr (List.mem_cons_of_mem _ hpr)
    unfold qCheckListProg
    rw [evalRnsEnv_append]
    have hhd : (evalRnsEnv M base env [.sub qReg bpReg, .mul base pReg, .checkEq (base + 1) lReg]).1 ↔
        (env qReg - env bpReg) * env pReg = env lReg := by
      simp only [evalRnsEnv, ↓reduceIte,
        show pReg ≠ base by omega, show lReg ≠ base + 1 by omega,
        show lReg ≠ base by omega, and_true]
    have hbase' : (evalRnsEnv M base env [.sub qReg bpReg, .mul base pReg, .checkEq (base + 1) lReg]).2.1 =
        base + 2 := by
      rw [evalRnsEnv_nRegs]; simp [rnsProgRegs, RnsInstr.nRegs]
    have hcongr := qCheckListProg_eval_congr M pReg bpReg base (base + 2) (by omega) hp hbp rest hrest
      (evalRnsEnv M base env [.sub qReg bpReg, .mul base pReg, .checkEq (base + 1) lReg]).2.2 env
      (fun r hr => evalRnsEnv_lt_unchanged M _ base env r (by omega))
    rw [hbase', hcongr]
    have ih' := ih (base + 2) (by omega) (by omega) (fun pr hpr => by
      have hpr' := hrest pr hpr; omega) env
    rw [ih', hhd, List.forall_mem_cons]

/-! #### Factored Program for `m = 3` (`17` multiplications, `5` checks) -/

private def rns3_const (tp : TargetPowers p_secp) (M : ℕ) : List RnsInstr :=
  [ .const (intModNat tp.xR M)
  , .const (intModNat tp.yR M)
  , .const (intModNat tp.xR2 M)
  , .const (intModNat p_secp_int M)
  , .const (intModNat (12 * p_secp_int) M) ]

private def rns3_esym : List RnsInstr :=
  [ .add 0 1, .mul 0 1, .add 16 2, .mul 16 2, .add 17 19, .mul 17 2 ]

private def rns3_muls : List RnsInstr :=
  [ .mul 3 3, .mul 4 4, .mul 5 5, .mul 4 3, .add 25 25
  , .mul 11 4, .mul 12 5, .mul 11 18, .mul 11 20, .mul 11 21 ]

private def rns3_resA : List RnsInstr :=
  [ .add 4 4, .add 3 3
  , .add 3 27, .sub 38 28, .add 39 13
  , .sub 36 24, .add 41 18, .add 42 11 ]

private def rns3_resB : List RnsInstr :=
  [ .add 23 37, .sub 44 20, .sub 45 29
  , .add 26 21, .add 47 30
  , .sub 22 35, .sub 49 31 ]

def rnsProg3 (tp : TargetPowers p_secp) (M : ℕ) : List RnsInstr :=
  rns3_const tp M ++ rns3_esym ++ rns3_muls ++ mul7Instrs 24 32 ++ rns3_resA ++ rns3_resB ++
    qCheckListProg 14 15 51 [(6, 40), (7, 43), (8, 46), (9, 48), (10, 50)]

private lemma rns3_const_nGates (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgGates (rns3_const tp M) = 0 := rfl

private lemma rns3_const_nChecks (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgChecks (rns3_const tp M) = 0 := rfl

private lemma rns3_const_nRegs (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgRegs (rns3_const tp M) = 5 := rfl

lemma rnsProg3_nGates (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgGates (rnsProg3 tp M) = 542508 := by
  unfold rnsProg3
  simp only [rnsProgGates_append, rns3_const_nGates, mul7Instrs_nGates, qCheckListProg_nGates,
    List.length_cons, List.length_nil]
  unfold rns3_esym rns3_muls rns3_resA rns3_resB
  simp only [rnsProgGates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RnsInstr.nGates]
  norm_num

lemma rnsProg3_nChecks (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgChecks (rnsProg3 tp M) = 5 := by
  unfold rnsProg3
  simp only [rnsProgChecks_append, rns3_const_nChecks, mul7Instrs_nChecks, qCheckListProg_nChecks,
    List.length_cons, List.length_nil]
  unfold rns3_esym rns3_muls rns3_resA rns3_resB
  simp only [rnsProgChecks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RnsInstr.nChecks]
  norm_num

private lemma rns3_const_eval (tp : TargetPowers p_secp) {M : ℕ} (hM : 0 < M) (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 11 env (rns3_const tp M)
    res.1 = True ∧ res.2.1 = 16 ∧ (∀ r < 11, res.2.2 r = env r) ∧
      res.2.2 11 = (tp.xR : ZMod M) ∧ res.2.2 12 = (tp.yR : ZMod M) ∧
      res.2.2 13 = (tp.xR2 : ZMod M) ∧ res.2.2 14 = (p_secp_int : ZMod M) ∧
      res.2.2 15 = ((12 : ℤ) * p_secp_int : ZMod M) := by
  have h1 : ((intModNat tp.xR M % M : ℕ) : ZMod M) = (tp.xR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h2 : ((intModNat tp.yR M % M : ℕ) : ZMod M) = (tp.yR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h3 : ((intModNat tp.xR2 M % M : ℕ) : ZMod M) = (tp.xR2 : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h4 : ((intModNat p_secp_int M % M : ℕ) : ZMod M) = (p_secp_int : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h5 : ((intModNat (12 * p_secp_int) M % M : ℕ) : ZMod M) = ((12 : ℤ) * p_secp_int : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]; push_cast; rfl
  refine ⟨rfl, by rw [evalRnsEnv_nRegs, rns3_const_nRegs], fun r hr => evalRnsEnv_lt_unchanged M _ 11 env r hr,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide only [rns3_const, evalRnsEnv, ↓reduceIte, h1, h2, h3, h4, h5]

private lemma rns3_esym_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 16 env rns3_esym
    res.1 = True ∧ res.2.1 = 22 ∧ (∀ r < 16, res.2.2 r = env r) ∧
      res.2.2 18 = (env 0 + env 1) + env 2 ∧
      res.2.2 20 = env 0 * env 1 + (env 0 + env 1) * env 2 ∧
      res.2.2 21 = env 0 * env 1 * env 2 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 16 env r hr,
    ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns3_esym, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns3_muls_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 22 env rns3_muls
    res.1 = True ∧ res.2.1 = 32 ∧ (∀ r < 22, res.2.2 r = env r) ∧
      res.2.2 22 = env 3 * env 3 ∧ res.2.2 23 = env 4 * env 4 ∧
      res.2.2 24 = env 5 * env 5 ∧ res.2.2 26 = 2 * (env 4 * env 3) ∧
      res.2.2 27 = env 11 * env 4 ∧ res.2.2 28 = env 12 * env 5 ∧
      res.2.2 29 = env 11 * env 18 ∧ res.2.2 30 = env 11 * env 20 ∧
      res.2.2 31 = env 11 * env 21 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 22 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns3_muls, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns3_resA_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 36 env rns3_resA
    res.1 = True ∧ res.2.1 = 44 ∧ (∀ r < 36, res.2.2 r = env r) ∧
      res.2.2 36 = 2 * env 4 ∧ res.2.2 37 = 2 * env 3 ∧
      res.2.2 40 = env 3 + env 27 - env 28 + env 13 ∧
      res.2.2 43 = 2 * env 4 - env 24 + env 18 + env 11 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 36 env r hr,
    ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns3_resA, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns3_resB_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 44 env rns3_resB
    res.1 = True ∧ res.2.1 = 51 ∧ (∀ r < 44, res.2.2 r = env r) ∧
      res.2.2 46 = env 23 + env 37 - env 20 - env 29 ∧
      res.2.2 48 = env 26 + env 21 + env 30 ∧
      res.2.2 50 = env 22 - env 35 - env 31 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 44 env r hr,
    ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns3_resB, evalRnsEnv, ↓reduceIte]; try ring)

lemma rnsProg3_eval (tp : TargetPowers p_secp) {M : ℕ} (hM : 0 < M)
    (x c : Fin 3 → ℤ) (q' : Fin 5 → ℤ) (env : ℕ → ZMod M)
    (hx : ∀ i : Fin 3, env i.1 = (x i : ZMod M))
    (hc : ∀ i : Fin 3, env (3 + i.1) = (c i : ZMod M))
    (hq : ∀ k : Fin 5, env (6 + k.1) = (q' k : ZMod M)) :
    (evalRnsEnv M 11 env (rnsProg3 tp M)).1 ↔
      ∀ k : Fin 5,
        ((q' k - (12 : ℤ) * p_secp_int) * p_secp_int : ZMod M) = (L3 x c tp k : ZMod M) := by
  unfold rnsProg3
  simp only [List.append_assoc]
  rw [evalRnsEnv_append]
  have hc0 := rns3_const_eval tp hM env
  rw [hc0.1, true_and, hc0.2.1]
  set env1 := (evalRnsEnv M 11 env (rns3_const tp M)).2.2
  have he := rns3_esym_eval env1
  rw [evalRnsEnv_append, he.1, true_and, he.2.1]
  set env2 := (evalRnsEnv M 16 env1 rns3_esym).2.2
  have hm := rns3_muls_eval env2
  rw [evalRnsEnv_append, hm.1, true_and, hm.2.1]
  set env3 := (evalRnsEnv M 22 env2 rns3_muls).2.2
  have h7 := mul7Instrs_eval M env3 24 32 (by omega)
  rw [evalRnsEnv_append, h7.1, true_and, h7.2.1]
  set env4 := (evalRnsEnv M 32 env3 (mul7Instrs 24 32)).2.2
  have hra := rns3_resA_eval env4
  rw [evalRnsEnv_append, hra.1, true_and, hra.2.1]
  set env5 := (evalRnsEnv M 36 env4 rns3_resA).2.2
  have hrb := rns3_resB_eval env5
  rw [evalRnsEnv_append, hrb.1, true_and, hrb.2.1]
  set env6 := (evalRnsEnv M 44 env5 rns3_resB).2.2
  have hq0 := qCheckListProg_eval M 14 15 51 (by omega) (by omega)
    [(6, 40), (7, 43), (8, 46), (9, 48), (10, 50)]
    (by intro pr hpr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr; rcases hpr with rfl | rfl | rfl | rfl | rfl <;> omega)
    env6
  rw [hq0]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  have keep1 : ∀ r < 11, env1 r = env r := hc0.2.2.1
  have keep2 : ∀ r < 16, env2 r = env1 r := he.2.2.1
  have keep3 : ∀ r < 22, env3 r = env2 r := hm.2.2.1
  have keep4 : ∀ r < 32, env4 r = env3 r := h7.2.2.1
  have keep5 : ∀ r < 36, env5 r = env4 r := hra.2.2.1
  have keep6 : ∀ r < 44, env6 r = env5 r := hrb.2.2.1
  have hx_0 : env 0 = (x 0 : ZMod M) := hx 0
  have hx_1 : env 1 = (x 1 : ZMod M) := hx 1
  have hx_2 : env 2 = (x 2 : ZMod M) := hx 2
  have hc_0 : env 3 = (c 0 : ZMod M) := hc 0
  have hc_1 : env 4 = (c 1 : ZMod M) := hc 1
  have hc_2 : env 5 = (c 2 : ZMod M) := hc 2
  have hc0_xR : env1 11 = (tp.xR : ZMod M) := hc0.2.2.2.1
  have hc0_yR : env1 12 = (tp.yR : ZMod M) := hc0.2.2.2.2.1
  have hc0_xR2 : env1 13 = (tp.xR2 : ZMod M) := hc0.2.2.2.2.2.1
  have hc0_p : env1 14 = (p_secp_int : ZMod M) := hc0.2.2.2.2.2.2.1
  have hc0_bp : env1 15 = ((12 : ℤ) * p_secp_int : ZMod M) := hc0.2.2.2.2.2.2.2
  have p_in1 : ∀ r < 11, env1 r = env r := keep1
  have p_in2_0 : ∀ r < 11, env2 r = env r := fun r hr => (keep2 r (by omega)).trans (keep1 r hr)
  have p_in4 : ∀ r < 16, env4 r = env1 r := fun r hr =>
    (keep4 r (by omega)).trans ((keep3 r (by omega)).trans (keep2 r hr))
  have p_in6 : ∀ r < 16, env6 r = env1 r := fun r hr =>
    (keep6 r (by omega)).trans ((keep5 r (by omega)).trans (p_in4 r hr))
  have p_in6_0 : ∀ r < 11, env6 r = env r := fun r hr =>
    (p_in6 r (by omega)).trans (p_in1 r hr)
  have he1 : env4 18 = (x 0 + x 1 + x 2 : ZMod M) := by
    rw [keep4 _ (by omega), keep3 _ (by omega)]; dsimp only [env2]
    rw [he.2.2.2.1, keep1 _ (by omega), keep1 _ (by omega), keep1 _ (by omega),
      hx_0, hx_1, hx_2]
  have he2 : env4 20 = (x 0 * x 1 + (x 0 + x 1) * x 2 : ZMod M) := by
    rw [keep4 _ (by omega), keep3 _ (by omega)]; dsimp only [env2]
    rw [he.2.2.2.2.1, keep1 _ (by omega), keep1 _ (by omega), keep1 _ (by omega),
      hx_0, hx_1, hx_2]
  have he3 : env4 21 = (x 0 * x 1 * x 2 : ZMod M) := by
    rw [keep4 _ (by omega), keep3 _ (by omega)]; dsimp only [env2]
    rw [he.2.2.2.2.2, keep1 _ (by omega), keep1 _ (by omega), keep1 _ (by omega),
      hx_0, hx_1, hx_2]
  have hc00 : env4 22 = (c 0 * c 0 : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.1, p_in2_0 3 (by omega), hc_0]
  have hc11 : env4 23 = (c 1 * c 1 : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.2.1, p_in2_0 4 (by omega), hc_1]
  have hc22 : env4 24 = (c 2 * c 2 : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.2.2.1, p_in2_0 5 (by omega), hc_2]
  have hc210 : env4 26 = (2 * (c 1 * c 0) : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.2.2.2.1, p_in2_0 4 (by omega), p_in2_0 3 (by omega), hc_1, hc_0]
  have hxRc1 : env4 27 = (tp.xR * c 1 : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.2.2.2.2.1, keep2 _ (by omega), hc0_xR, p_in2_0 4 (by omega), hc_1]
  have hyRc2 : env4 28 = (tp.yR * c 2 : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.2.2.2.2.2.1, keep2 _ (by omega), hc0_yR, p_in2_0 5 (by omega), hc_2]
  have hxRe1 : env4 29 = (tp.xR * (x 0 + x 1 + x 2) : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.2.2.2.2.2.2.1, keep2 _ (by omega), hc0_xR, ← keep3 _ (by omega), ← keep4 _ (by omega), he1]
  have hxRe2 : env4 30 = (tp.xR * (x 0 * x 1 + (x 0 + x 1) * x 2) : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.2.2.2.2.2.2.2.1, keep2 _ (by omega), hc0_xR, ← keep3 _ (by omega), ← keep4 _ (by omega), he2]
  have hxRe3 : env4 31 = (tp.xR * (x 0 * x 1 * x 2) : ZMod M) := by
    rw [keep4 _ (by omega)]; dsimp only [env3]
    rw [hm.2.2.2.2.2.2.2.2.2.2.2, keep2 _ (by omega), hc0_xR, ← keep3 _ (by omega), ← keep4 _ (by omega), he3]
  have h7c22 : env4 35 = (7 * (c 2 * c 2) : ZMod M) := by
    dsimp only [env4]
    rw [h7.2.2.2, ← keep4 24 (by omega), hc22]
  have p_4_5 : ∀ r < 36, env5 r = env4 r := keep5
  have h36 : env5 36 = (2 * c 1 : ZMod M) := by
    dsimp only [env5]
    rw [hra.2.2.2.1, p_in4 4 (by omega), keep1 4 (by omega), hc_1]
  have h37 : env5 37 = (2 * c 0 : ZMod M) := by
    dsimp only [env5]
    rw [hra.2.2.2.2.1, p_in4 3 (by omega), keep1 3 (by omega), hc_0]
  have hL0 : env6 40 = (L3 x c tp 0 : ZMod M) := by
    rw [← evalL3_rns_eq]; simp only [evalL3_rns, Matrix.cons_val_zero]
    rw [keep6 _ (by omega)]; dsimp only [env5]
    rw [hra.2.2.2.2.2.1, p_in4 3 (by omega), keep1 3 (by omega), hc_0,
      hxRc1, hyRc2, p_in4 13 (by omega), hc0_xR2]; push_cast; ring
  have hL1 : env6 43 = (L3 x c tp 1 : ZMod M) := by
    rw [← evalL3_rns_eq]; simp only [evalL3_rns, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [keep6 _ (by omega)]; dsimp only [env5]
    rw [hra.2.2.2.2.2.2, p_in4 4 (by omega), keep1 4 (by omega), hc_1,
      hc22, he1, p_in4 11 (by omega), hc0_xR]; push_cast; ring
  have hL2 : env6 46 = (L3 x c tp 2 : ZMod M) := by
    rw [← evalL3_rns_eq]; simp only [evalL3_rns, Matrix.cons_val]
    dsimp only [env6]
    rw [hrb.2.2.2.1, p_4_5 _ (by omega), hc11, h37, p_4_5 _ (by omega), he2, p_4_5 _ (by omega), hxRe1]
    push_cast; ring
  have hL3 : env6 48 = (L3 x c tp 3 : ZMod M) := by
    rw [← evalL3_rns_eq]; simp only [evalL3_rns, Matrix.cons_val]
    dsimp only [env6]
    rw [hrb.2.2.2.2.1, p_4_5 _ (by omega), hc210, p_4_5 _ (by omega), he3, p_4_5 _ (by omega), hxRe2]
    push_cast; ring
  have hL4 : env6 50 = (L3 x c tp 4 : ZMod M) := by
    rw [← evalL3_rns_eq]; simp only [evalL3_rns, Matrix.cons_val]
    dsimp only [env6]
    rw [hrb.2.2.2.2.2, p_4_5 _ (by omega), hc00, p_4_5 _ (by omega), h7c22, p_4_5 _ (by omega), hxRe3]
    push_cast; ring
  have hq_0 : env6 6 = (q' 0 : ZMod M) := (p_in6_0 6 (by omega)).trans (hq 0)
  have hq_1 : env6 7 = (q' 1 : ZMod M) := (p_in6_0 7 (by omega)).trans (hq 1)
  have hq_2 : env6 8 = (q' 2 : ZMod M) := (p_in6_0 8 (by omega)).trans (hq 2)
  have hq_3 : env6 9 = (q' 3 : ZMod M) := (p_in6_0 9 (by omega)).trans (hq 3)
  have hq_4 : env6 10 = (q' 4 : ZMod M) := (p_in6_0 10 (by omega)).trans (hq 4)
  have hp_r : env6 14 = (p_secp_int : ZMod M) := (p_in6 14 (by omega)).trans hc0_p
  have hbp_r : env6 15 = ((12 : ℤ) * p_secp_int : ZMod M) := (p_in6 15 (by omega)).trans hc0_bp
  rw [hq_0, hq_1, hq_2, hq_3, hq_4, hp_r, hbp_r, hL0, hL1, hL2, hL3, hL4]
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, _⟩ k
    fin_cases k <;> assumption
  · intro hall
    exact ⟨hall 0, hall 1, hall 2, hall 3, hall 4, fun _ => trivial⟩

/-! #### Factored Program for `m = 5` (`35` multiplications, `7` checks) -/

private def rns5_const (tp : TargetPowers p_secp) (M : ℕ) : List RnsInstr :=
  [ .const (intModNat tp.xR M)
  , .const (intModNat tp.yR M)
  , .const (intModNat tp.xR2 M)
  , .const (intModNat tp.xRyR M)
  , .const (intModNat tp.xR3 M)
  , .const (intModNat p_secp_int M)
  , .const (intModNat (24 * p_secp_int) M) ]

private def rns5_esymA : List RnsInstr :=
  [ .add 0 1, .mul 0 1, .add 2 3, .mul 2 3, .add 24 26
  , .mul 24 26, .add 25 27, .add 30 29, .mul 25 26, .mul 24 27
  , .add 32 33, .mul 25 27 ]

private def rns5_esymB : List RnsInstr :=
  [ .add 28 4, .mul 28 4, .add 31 37, .mul 31 4, .add 34 39
  , .mul 34 4, .add 35 41, .mul 35 4 ]

private def rns5_cmulsA : List RnsInstr :=
  [ .mul 5 5, .mul 6 6, .mul 7 7, .mul 8 8, .mul 9 9
  , .mul 6 5, .mul 8 5, .mul 8 6, .mul 9 7 ]

private def rns5_cmulsB : List RnsInstr :=
  [ .mul 17 6, .mul 18 7, .mul 19 8, .mul 20 9
  , .mul 17 36, .mul 17 38, .mul 17 40, .mul 17 42, .mul 17 43 ]

private def rns5_twos : List RnsInstr :=
  [ .add 8 8, .add 6 6, .add 5 5, .add 52 52, .add 51 51, .add 50 50, .add 49 49 ]

private def rns5_resA : List RnsInstr :=
  [ .add 5 53, .sub 82 54, .add 83 55, .sub 84 56, .add 85 21
  , .sub 75 48, .add 87 36, .add 88 17
  , .add 47 76, .sub 90 78, .sub 91 38, .sub 92 57 ]

private def rns5_resB : List RnsInstr :=
  [ .add 79 77, .sub 94 46, .add 95 40, .add 96 58
  , .add 45 80, .sub 98 65, .sub 99 42, .sub 100 59 ]

private def rns5_resC : List RnsInstr :=
  [ .add 81 43, .add 102 60, .sub 103 74
  , .sub 44 69, .sub 105 61 ]

def rnsProg5 (tp : TargetPowers p_secp) (M : ℕ) : List RnsInstr :=
  rns5_const tp M ++ rns5_esymA ++ rns5_esymB ++ rns5_cmulsA ++ rns5_cmulsB ++
    mul7Instrs 48 62 ++ mul7Instrs 46 66 ++ mul14Instrs 52 70 ++
    rns5_twos ++ rns5_resA ++ rns5_resB ++ rns5_resC ++
    qCheckListProg 22 23 107 [(10, 86), (11, 89), (12, 93), (13, 97), (14, 101), (15, 104), (16, 106)]

private lemma rns5_const_nGates (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgGates (rns5_const tp M) = 0 := rfl

private lemma rns5_const_nChecks (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgChecks (rns5_const tp M) = 0 := rfl

private lemma rns5_const_nRegs (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgRegs (rns5_const tp M) = 7 := rfl

lemma rnsProg5_nGates (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgGates (rnsProg5 tp M) = 1120334 := by
  unfold rnsProg5
  simp only [rnsProgGates_append, rns5_const_nGates, mul7Instrs_nGates, mul14Instrs_nGates,
    qCheckListProg_nGates, List.length_cons, List.length_nil]
  unfold rns5_esymA rns5_esymB rns5_cmulsA rns5_cmulsB
    rns5_twos rns5_resA rns5_resB rns5_resC
  simp only [rnsProgGates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RnsInstr.nGates]
  norm_num

lemma rnsProg5_nChecks (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgChecks (rnsProg5 tp M) = 7 := by
  unfold rnsProg5
  simp only [rnsProgChecks_append, rns5_const_nChecks, mul7Instrs_nChecks, mul14Instrs_nChecks,
    qCheckListProg_nChecks, List.length_cons, List.length_nil]
  unfold rns5_esymA rns5_esymB rns5_cmulsA rns5_cmulsB
    rns5_twos rns5_resA rns5_resB rns5_resC
  simp only [rnsProgChecks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RnsInstr.nChecks]
  norm_num

private lemma rns5_const_eval (tp : TargetPowers p_secp) {M : ℕ} (hM : 0 < M) (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 17 env (rns5_const tp M)
    res.1 = True ∧ res.2.1 = 24 ∧ (∀ r < 17, res.2.2 r = env r) ∧
      res.2.2 17 = (tp.xR : ZMod M) ∧ res.2.2 18 = (tp.yR : ZMod M) ∧
      res.2.2 19 = (tp.xR2 : ZMod M) ∧ res.2.2 20 = (tp.xRyR : ZMod M) ∧
      res.2.2 21 = (tp.xR3 : ZMod M) ∧ res.2.2 22 = (p_secp_int : ZMod M) ∧
      res.2.2 23 = ((24 : ℤ) * p_secp_int : ZMod M) := by
  have h1 : ((intModNat tp.xR M % M : ℕ) : ZMod M) = (tp.xR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h2 : ((intModNat tp.yR M % M : ℕ) : ZMod M) = (tp.yR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h3 : ((intModNat tp.xR2 M % M : ℕ) : ZMod M) = (tp.xR2 : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h4 : ((intModNat tp.xRyR M % M : ℕ) : ZMod M) = (tp.xRyR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h5 : ((intModNat tp.xR3 M % M : ℕ) : ZMod M) = (tp.xR3 : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h6 : ((intModNat p_secp_int M % M : ℕ) : ZMod M) = (p_secp_int : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h7 : ((intModNat (24 * p_secp_int) M % M : ℕ) : ZMod M) = ((24 : ℤ) * p_secp_int : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]; push_cast; rfl
  refine ⟨rfl, by rw [evalRnsEnv_nRegs, rns5_const_nRegs], fun r hr => evalRnsEnv_lt_unchanged M _ 17 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide only [rns5_const, evalRnsEnv, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7]

private lemma rns5_esymA_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 24 env rns5_esymA
    res.1 = True ∧ res.2.1 = 36 ∧ (∀ r < 24, res.2.2 r = env r) ∧
      res.2.2 28 = (env 0 + env 1) + (env 2 + env 3) ∧
      res.2.2 31 = env 0 * env 1 + (env 0 + env 1) * (env 2 + env 3) + env 2 * env 3 ∧
      res.2.2 34 = env 0 * env 1 * (env 2 + env 3) + (env 0 + env 1) * (env 2 * env 3) ∧
      res.2.2 35 = env 0 * env 1 * (env 2 * env 3) := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 24 env r hr,
    ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns5_esymA, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns5_esymB_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 36 env rns5_esymB
    res.1 = True ∧ res.2.1 = 44 ∧ (∀ r < 36, res.2.2 r = env r) ∧
      res.2.2 36 = env 28 + env 4 ∧
      res.2.2 38 = env 31 + env 28 * env 4 ∧
      res.2.2 40 = env 34 + env 31 * env 4 ∧
      res.2.2 42 = env 35 + env 34 * env 4 ∧
      res.2.2 43 = env 35 * env 4 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 36 env r hr,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns5_esymB, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns5_cmulsA_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 44 env rns5_cmulsA
    res.1 = True ∧ res.2.1 = 53 ∧ (∀ r < 44, res.2.2 r = env r) ∧
      res.2.2 44 = env 5 * env 5 ∧ res.2.2 45 = env 6 * env 6 ∧
      res.2.2 46 = env 7 * env 7 ∧ res.2.2 47 = env 8 * env 8 ∧
      res.2.2 48 = env 9 * env 9 ∧ res.2.2 49 = env 6 * env 5 ∧
      res.2.2 50 = env 8 * env 5 ∧ res.2.2 51 = env 8 * env 6 ∧
      res.2.2 52 = env 9 * env 7 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 44 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns5_cmulsA, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns5_cmulsB_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 53 env rns5_cmulsB
    res.1 = True ∧ res.2.1 = 62 ∧ (∀ r < 53, res.2.2 r = env r) ∧
      res.2.2 53 = env 17 * env 6 ∧ res.2.2 54 = env 18 * env 7 ∧
      res.2.2 55 = env 19 * env 8 ∧ res.2.2 56 = env 20 * env 9 ∧
      res.2.2 57 = env 17 * env 36 ∧ res.2.2 58 = env 17 * env 38 ∧
      res.2.2 59 = env 17 * env 40 ∧ res.2.2 60 = env 17 * env 42 ∧
      res.2.2 61 = env 17 * env 43 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 53 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns5_cmulsB, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns5_twos_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 75 env rns5_twos
    res.1 = True ∧ res.2.1 = 82 ∧ (∀ r < 75, res.2.2 r = env r) ∧
      res.2.2 75 = 2 * env 8 ∧ res.2.2 76 = 2 * env 6 ∧
      res.2.2 77 = 2 * env 5 ∧ res.2.2 78 = 2 * env 52 ∧
      res.2.2 79 = 2 * env 51 ∧ res.2.2 80 = 2 * env 50 ∧
      res.2.2 81 = 2 * env 49 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 75 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns5_twos, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns5_resA_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 82 env rns5_resA
    res.1 = True ∧ res.2.1 = 94 ∧ (∀ r < 82, res.2.2 r = env r) ∧
      res.2.2 86 = env 5 + env 53 - env 54 + env 55 - env 56 + env 21 ∧
      res.2.2 89 = env 75 - env 48 + env 36 + env 17 ∧
      res.2.2 93 = env 47 + env 76 - env 78 - env 38 - env 57 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 82 env r hr,
    ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns5_resA, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns5_resB_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 94 env rns5_resB
    res.1 = True ∧ res.2.1 = 102 ∧ (∀ r < 94, res.2.2 r = env r) ∧
      res.2.2 97 = env 79 + env 77 - env 46 + env 40 + env 58 ∧
      res.2.2 101 = env 45 + env 80 - env 65 - env 42 - env 59 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 94 env r hr,
    ?_, ?_⟩ <;>
    (simp +decide only [rns5_resB, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns5_resC_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 102 env rns5_resC
    res.1 = True ∧ res.2.1 = 107 ∧ (∀ r < 102, res.2.2 r = env r) ∧
      res.2.2 104 = env 81 + env 43 + env 60 - env 74 ∧
      res.2.2 106 = env 44 - env 69 - env 61 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 102 env r hr,
    ?_, ?_⟩ <;>
    (simp +decide only [rns5_resC, evalRnsEnv, ↓reduceIte]; try ring)

lemma rnsProg5_eval (tp : TargetPowers p_secp) {M : ℕ} (hM : 0 < M)
    (x c : Fin 5 → ℤ) (q' : Fin 7 → ℤ) (env : ℕ → ZMod M)
    (hx : ∀ i : Fin 5, env i.1 = (x i : ZMod M))
    (hc : ∀ i : Fin 5, env (5 + i.1) = (c i : ZMod M))
    (hq : ∀ k : Fin 7, env (10 + k.1) = (q' k : ZMod M)) :
    (evalRnsEnv M 17 env (rnsProg5 tp M)).1 ↔
      ∀ k : Fin 7,
        ((q' k - (24 : ℤ) * p_secp_int) * p_secp_int : ZMod M) = (L5 x c tp k : ZMod M) := by
  unfold rnsProg5
  simp only [List.append_assoc]
  rw [evalRnsEnv_append]
  have hc0 := rns5_const_eval tp hM env
  rw [hc0.1, true_and, hc0.2.1]
  set env1 := (evalRnsEnv M 17 env (rns5_const tp M)).2.2
  have heA := rns5_esymA_eval env1
  rw [evalRnsEnv_append, heA.1, true_and, heA.2.1]
  set env2 := (evalRnsEnv M 24 env1 rns5_esymA).2.2
  have heB := rns5_esymB_eval env2
  rw [evalRnsEnv_append, heB.1, true_and, heB.2.1]
  set env3 := (evalRnsEnv M 36 env2 rns5_esymB).2.2
  have hmA := rns5_cmulsA_eval env3
  rw [evalRnsEnv_append, hmA.1, true_and, hmA.2.1]
  set env4 := (evalRnsEnv M 44 env3 rns5_cmulsA).2.2
  have hmB := rns5_cmulsB_eval env4
  rw [evalRnsEnv_append, hmB.1, true_and, hmB.2.1]
  set env5 := (evalRnsEnv M 53 env4 rns5_cmulsB).2.2
  have h7a := mul7Instrs_eval M env5 48 62 (by omega)
  rw [evalRnsEnv_append, h7a.1, true_and, h7a.2.1]
  set env6 := (evalRnsEnv M 62 env5 (mul7Instrs 48 62)).2.2
  have h7b := mul7Instrs_eval M env6 46 66 (by omega)
  rw [evalRnsEnv_append, h7b.1, true_and, h7b.2.1]
  set env7 := (evalRnsEnv M 66 env6 (mul7Instrs 46 66)).2.2
  have h14 := mul14Instrs_eval M env7 52 70 (by omega)
  rw [evalRnsEnv_append, h14.1, true_and, h14.2.1]
  set env8 := (evalRnsEnv M 70 env7 (mul14Instrs 52 70)).2.2
  have htw := rns5_twos_eval env8
  rw [evalRnsEnv_append, htw.1, true_and, htw.2.1]
  set env9 := (evalRnsEnv M 75 env8 rns5_twos).2.2
  have hrA := rns5_resA_eval env9
  rw [evalRnsEnv_append, hrA.1, true_and, hrA.2.1]
  set env10 := (evalRnsEnv M 82 env9 rns5_resA).2.2
  have hrB := rns5_resB_eval env10
  rw [evalRnsEnv_append, hrB.1, true_and, hrB.2.1]
  set env11 := (evalRnsEnv M 94 env10 rns5_resB).2.2
  have hrC := rns5_resC_eval env11
  rw [evalRnsEnv_append, hrC.1, true_and, hrC.2.1]
  set env12 := (evalRnsEnv M 102 env11 rns5_resC).2.2
  have hq0 := qCheckListProg_eval M 22 23 107 (by omega) (by omega)
    [(10, 86), (11, 89), (12, 93), (13, 97), (14, 101), (15, 104), (16, 106)]
    (by intro pr hpr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    env12
  rw [hq0]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  have k1 : ∀ r < 17, env1 r = env r := hc0.2.2.1
  have k2 : ∀ r < 24, env2 r = env1 r := heA.2.2.1
  have k3 : ∀ r < 36, env3 r = env2 r := heB.2.2.1
  have k4 : ∀ r < 44, env4 r = env3 r := hmA.2.2.1
  have k5 : ∀ r < 53, env5 r = env4 r := hmB.2.2.1
  have k6 : ∀ r < 62, env6 r = env5 r := h7a.2.2.1
  have k7 : ∀ r < 66, env7 r = env6 r := h7b.2.2.1
  have k8 : ∀ r < 70, env8 r = env7 r := h14.2.2.1
  have k9 : ∀ r < 75, env9 r = env8 r := htw.2.2.1
  have k10 : ∀ r < 82, env10 r = env9 r := hrA.2.2.1
  have k11 : ∀ r < 94, env11 r = env10 r := hrB.2.2.1
  have k12 : ∀ r < 102, env12 r = env11 r := hrC.2.2.1
  have hx_0 : env 0 = (x 0 : ZMod M) := hx 0
  have hx_1 : env 1 = (x 1 : ZMod M) := hx 1
  have hx_2 : env 2 = (x 2 : ZMod M) := hx 2
  have hx_3 : env 3 = (x 3 : ZMod M) := hx 3
  have hx_4 : env 4 = (x 4 : ZMod M) := hx 4
  have hc_0 : env 5 = (c 0 : ZMod M) := hc 0
  have hc_1 : env 6 = (c 1 : ZMod M) := hc 1
  have hc_2 : env 7 = (c 2 : ZMod M) := hc 2
  have hc_3 : env 8 = (c 3 : ZMod M) := hc 3
  have hc_4 : env 9 = (c 4 : ZMod M) := hc 4
  have hc0_xR : env1 17 = (tp.xR : ZMod M) := hc0.2.2.2.1
  have hc0_yR : env1 18 = (tp.yR : ZMod M) := hc0.2.2.2.2.1
  have hc0_xR2 : env1 19 = (tp.xR2 : ZMod M) := hc0.2.2.2.2.2.1
  have hc0_xRyR : env1 20 = (tp.xRyR : ZMod M) := hc0.2.2.2.2.2.2.1
  have hc0_xR3 : env1 21 = (tp.xR3 : ZMod M) := hc0.2.2.2.2.2.2.2.1
  have hc0_p : env1 22 = (p_secp_int : ZMod M) := hc0.2.2.2.2.2.2.2.2.1
  have hc0_bp : env1 23 = ((24 : ℤ) * p_secp_int : ZMod M) := hc0.2.2.2.2.2.2.2.2.2
  have p_in_2_0 : ∀ r < 17, env2 r = env r := fun r hr => (k2 r (by omega)).trans (k1 r hr)
  have p_in_3_1 : ∀ r < 24, env3 r = env1 r := fun r hr => (k3 r (by omega)).trans (k2 r hr)
  have p_in_3_0 : ∀ r < 17, env3 r = env r := fun r hr => (p_in_3_1 r (by omega)).trans (k1 r hr)
  have p_in_4_1 : ∀ r < 24, env4 r = env1 r := fun r hr => (k4 r (by omega)).trans (p_in_3_1 r hr)
  have p_in_4_0 : ∀ r < 17, env4 r = env r := fun r hr => (p_in_4_1 r (by omega)).trans (k1 r hr)
  have p_in_8_1 : ∀ r < 24, env8 r = env1 r := fun r hr =>
    (k8 r (by omega)).trans ((k7 r (by omega)).trans ((k6 r (by omega)).trans ((k5 r (by omega)).trans ((k4 r (by omega)).trans (p_in_3_1 r hr)))))
  have p_in_8_3 : ∀ r < 44, env8 r = env3 r := fun r hr =>
    (k8 r (by omega)).trans ((k7 r (by omega)).trans ((k6 r (by omega)).trans ((k5 r (by omega)).trans (k4 r hr))))
  have p_in_8_4 : ∀ r < 53, env8 r = env4 r := fun r hr =>
    (k8 r (by omega)).trans ((k7 r (by omega)).trans ((k6 r (by omega)).trans (k5 r hr)))
  have p_in_8_5 : ∀ r < 62, env8 r = env5 r := fun r hr =>
    (k8 r (by omega)).trans ((k7 r (by omega)).trans (k6 r hr))
  have p_in_12_1 : ∀ r < 24, env12 r = env1 r := fun r hr =>
    (k12 r (by omega)).trans ((k11 r (by omega)).trans ((k10 r (by omega)).trans ((k9 r (by omega)).trans (p_in_8_1 r hr))))
  have p_in_12_0 : ∀ r < 17, env12 r = env r := fun r hr => (p_in_12_1 r (by omega)).trans (k1 r hr)
  -- `e1..e5` in `env3` (hence `env8`):
  have ha1 : env2 28 = ((x 0 + x 1) + (x 2 + x 3) : ZMod M) := by
    dsimp only [env2]; rw [heA.2.2.2.1, k1 0 (by omega), k1 1 (by omega), k1 2 (by omega), k1 3 (by omega), hx_0, hx_1, hx_2, hx_3]
  have ha2 : env2 31 = (x 0 * x 1 + (x 0 + x 1) * (x 2 + x 3) + x 2 * x 3 : ZMod M) := by
    dsimp only [env2]; rw [heA.2.2.2.2.1, k1 0 (by omega), k1 1 (by omega), k1 2 (by omega), k1 3 (by omega), hx_0, hx_1, hx_2, hx_3]
  have ha3 : env2 34 = (x 0 * x 1 * (x 2 + x 3) + (x 0 + x 1) * (x 2 * x 3) : ZMod M) := by
    dsimp only [env2]; rw [heA.2.2.2.2.2.1, k1 0 (by omega), k1 1 (by omega), k1 2 (by omega), k1 3 (by omega), hx_0, hx_1, hx_2, hx_3]
  have ha4 : env2 35 = (x 0 * x 1 * (x 2 * x 3) : ZMod M) := by
    dsimp only [env2]; rw [heA.2.2.2.2.2.2, k1 0 (by omega), k1 1 (by omega), k1 2 (by omega), k1 3 (by omega), hx_0, hx_1, hx_2, hx_3]
  have he1 : env3 36 = ((x 0 + x 1 + (x 2 + x 3) : ℤ) + x 4 : ZMod M) := by
    dsimp only [env3]; rw [heB.2.2.2.1, ha1, p_in_2_0 4 (by omega), hx_4]; push_cast; ring
  have he2 : env3 38 = ((x 0 * x 1 + (x 0 + x 1) * (x 2 + x 3) + x 2 * x 3) +
      ((x 0 + x 1) + (x 2 + x 3)) * x 4 : ZMod M) := by
    dsimp only [env3]; rw [heB.2.2.2.2.1, ha2, ha1, p_in_2_0 4 (by omega), hx_4]
  have he3 : env3 40 = ((x 0 * x 1 * (x 2 + x 3) + (x 0 + x 1) * (x 2 * x 3)) +
      (x 0 * x 1 + (x 0 + x 1) * (x 2 + x 3) + x 2 * x 3) * x 4 : ZMod M) := by
    dsimp only [env3]; rw [heB.2.2.2.2.2.1, ha3, ha2, p_in_2_0 4 (by omega), hx_4]
  have he4 : env3 42 = (x 0 * x 1 * (x 2 * x 3) +
      (x 0 * x 1 * (x 2 + x 3) + (x 0 + x 1) * (x 2 * x 3)) * x 4 : ZMod M) := by
    dsimp only [env3]; rw [heB.2.2.2.2.2.2.1, ha4, ha3, p_in_2_0 4 (by omega), hx_4]
  have he5 : env3 43 = (x 0 * x 1 * (x 2 * x 3) * x 4 : ZMod M) := by
    dsimp only [env3]; rw [heB.2.2.2.2.2.2.2, ha4, p_in_2_0 4 (by omega), hx_4]
  -- `c` muls in `env4`:
  have hc00 : env4 44 = (c 0 * c 0 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.1, p_in_3_0 5 (by omega), hc_0]
  have hc11 : env4 45 = (c 1 * c 1 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.2.1, p_in_3_0 6 (by omega), hc_1]
  have hc22 : env4 46 = (c 2 * c 2 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.2.2.1, p_in_3_0 7 (by omega), hc_2]
  have hc33 : env4 47 = (c 3 * c 3 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.2.2.2.1, p_in_3_0 8 (by omega), hc_3]
  have hc44 : env4 48 = (c 4 * c 4 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.2.2.2.2.1, p_in_3_0 9 (by omega), hc_4]
  have hc10 : env4 49 = (c 1 * c 0 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.2.2.2.2.2.1, p_in_3_0 6 (by omega), p_in_3_0 5 (by omega), hc_1, hc_0]
  have hc30 : env4 50 = (c 3 * c 0 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.2.2.2.2.2.2.1, p_in_3_0 8 (by omega), p_in_3_0 5 (by omega), hc_3, hc_0]
  have hc31 : env4 51 = (c 3 * c 1 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.2.2.2.2.2.2.2.1, p_in_3_0 8 (by omega), p_in_3_0 6 (by omega), hc_3, hc_1]
  have hc42 : env4 52 = (c 4 * c 2 : ZMod M) := by dsimp only [env4]; rw [hmA.2.2.2.2.2.2.2.2.2.2.2, p_in_3_0 9 (by omega), p_in_3_0 7 (by omega), hc_4, hc_2]
  -- `t` muls in `env5` (preserve `env4` on `17..43`):
  have ht53 : env5 53 = (tp.xR * c 1 : ZMod M) := by dsimp only [env5]; rw [hmB.2.2.2.1, p_in_4_1 17 (by omega), hc0_xR, p_in_4_0 6 (by omega), hc_1]
  have ht54 : env5 54 = (tp.yR * c 2 : ZMod M) := by dsimp only [env5]; rw [hmB.2.2.2.2.1, p_in_4_1 18 (by omega), hc0_yR, p_in_4_0 7 (by omega), hc_2]
  have ht55 : env5 55 = (tp.xR2 * c 3 : ZMod M) := by dsimp only [env5]; rw [hmB.2.2.2.2.2.1, p_in_4_1 19 (by omega), hc0_xR2, p_in_4_0 8 (by omega), hc_3]
  have ht56 : env5 56 = (tp.xRyR * c 4 : ZMod M) := by dsimp only [env5]; rw [hmB.2.2.2.2.2.2.1, p_in_4_1 20 (by omega), hc0_xRyR, p_in_4_0 9 (by omega), hc_4]
  have ht57 : env5 57 = (tp.xR : ZMod M) * env3 36 := by dsimp only [env5]; rw [hmB.2.2.2.2.2.2.2.1, p_in_4_1 17 (by omega), hc0_xR, k4 36 (by omega)]
  have ht58 : env5 58 = (tp.xR : ZMod M) * env3 38 := by dsimp only [env5]; rw [hmB.2.2.2.2.2.2.2.2.1, p_in_4_1 17 (by omega), hc0_xR, k4 38 (by omega)]
  have ht59 : env5 59 = (tp.xR : ZMod M) * env3 40 := by dsimp only [env5]; rw [hmB.2.2.2.2.2.2.2.2.2.1, p_in_4_1 17 (by omega), hc0_xR, k4 40 (by omega)]
  have ht60 : env5 60 = (tp.xR : ZMod M) * env3 42 := by dsimp only [env5]; rw [hmB.2.2.2.2.2.2.2.2.2.2.1, p_in_4_1 17 (by omega), hc0_xR, k4 42 (by omega)]
  have ht61 : env5 61 = (tp.xR : ZMod M) * env3 43 := by dsimp only [env5]; rw [hmB.2.2.2.2.2.2.2.2.2.2.2, p_in_4_1 17 (by omega), hc0_xR, k4 43 (by omega)]
  -- `mul7`/`mul14` into `env8`:
  have hm65 : env8 65 = 7 * env4 48 := by rw [k8 _ (by omega), k7 _ (by omega)]; dsimp only [env6]; rw [h7a.2.2.2, k5 _ (by omega)]
  have hm69 : env8 69 = 7 * env4 46 := by rw [k8 _ (by omega)]; dsimp only [env7]; rw [h7b.2.2.2, k6 _ (by omega), k5 _ (by omega)]
  have hm74 : env8 74 = 14 * env4 52 := by dsimp only [env8]; rw [h14.2.2.2, k7 _ (by omega), k6 _ (by omega), k5 _ (by omega)]
  have p_in_9_8 : ∀ r < 75, env9 r = env8 r := k9
  have p_in_10_8 : ∀ r < 75, env10 r = env8 r := fun r hr => (k10 r (by omega)).trans (k9 r hr)
  have p_in_11_8 : ∀ r < 75, env11 r = env8 r := fun r hr => (k11 r (by omega)).trans (p_in_10_8 r hr)
  have p_in_12_8 : ∀ r < 75, env12 r = env8 r := fun r hr => (k12 r (by omega)).trans (p_in_11_8 r hr)
  -- `twos` in `env9` (all reads `< 53`, hence in `env8` -> `env4`!):
  have htw75 : env9 75 = (2 * c 3 : ZMod M) := by dsimp only [env9]; rw [htw.2.2.2.1, p_in_8_1 8 (by omega), k1 8 (by omega), hc_3]
  have htw76 : env9 76 = (2 * c 1 : ZMod M) := by dsimp only [env9]; rw [htw.2.2.2.2.1, p_in_8_1 6 (by omega), k1 6 (by omega), hc_1]
  have htw77 : env9 77 = (2 * c 0 : ZMod M) := by dsimp only [env9]; rw [htw.2.2.2.2.2.1, p_in_8_1 5 (by omega), k1 5 (by omega), hc_0]
  have htw78 : env9 78 = 2 * env4 52 := by dsimp only [env9]; rw [htw.2.2.2.2.2.2.1, p_in_8_4 _ (by omega)]
  have htw79 : env9 79 = 2 * env4 51 := by dsimp only [env9]; rw [htw.2.2.2.2.2.2.2.1, p_in_8_4 _ (by omega)]
  have htw80 : env9 80 = 2 * env4 50 := by dsimp only [env9]; rw [htw.2.2.2.2.2.2.2.2.1, p_in_8_4 _ (by omega)]
  have htw81 : env9 81 = 2 * env4 49 := by dsimp only [env9]; rw [htw.2.2.2.2.2.2.2.2.2, p_in_8_4 _ (by omega)]
  have p_in_12_9 : ∀ r < 82, env12 r = env9 r := fun r hr =>
    (k12 r (by omega)).trans ((k11 r (by omega)).trans (k10 r hr))
  -- Residuals `L_0..L_6` matched cleanly against `evalL5_rns`:
  have hL0 : env12 86 = (L5 x c tp 0 : ZMod M) := by
    rw [← evalL5_rns_eq]; simp only [evalL5_rns, Matrix.cons_val_zero]
    rw [k12 _ (by omega), k11 _ (by omega)]; dsimp only [env10]
    rw [hrA.2.2.2.1, p_in_9_8 5 (by omega), p_in_9_8 53 (by omega),
      p_in_9_8 54 (by omega), p_in_9_8 55 (by omega), p_in_9_8 56 (by omega), p_in_9_8 21 (by omega),
      p_in_8_1 5 (by omega), k1 5 (by omega), hc_0,
      p_in_8_5 53 (by omega), p_in_8_5 54 (by omega), p_in_8_5 55 (by omega), p_in_8_5 56 (by omega),
      p_in_8_1 21 (by omega), hc0_xR3, ht53, ht54, ht55, ht56]; push_cast; ring
  have hL1 : env12 89 = (L5 x c tp 1 : ZMod M) := by
    rw [← evalL5_rns_eq]; simp only [evalL5_rns, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [k12 _ (by omega), k11 _ (by omega)]; dsimp only [env10]
    rw [hrA.2.2.2.2.1, htw75, p_in_9_8 48 (by omega),
      p_in_9_8 36 (by omega), p_in_9_8 17 (by omega), p_in_8_4 48 (by omega), hc44,
      p_in_8_3 36 (by omega), he1, p_in_8_1 17 (by omega), hc0_xR]; push_cast; ring
  have hL2 : env12 93 = (L5 x c tp 2 : ZMod M) := by
    rw [← evalL5_rns_eq]; simp only [evalL5_rns, Matrix.cons_val]
    rw [k12 _ (by omega), k11 _ (by omega)]; dsimp only [env10]
    rw [hrA.2.2.2.2.2, p_in_9_8 47 (by omega), htw76, htw78,
      p_in_9_8 38 (by omega), p_in_9_8 57 (by omega), p_in_8_4 47 (by omega), hc33, hc42,
      p_in_8_5 57 (by omega), ht57, p_in_8_3 38 (by omega), he1, he2]; push_cast; ring
  have hL3 : env12 97 = (L5 x c tp 3 : ZMod M) := by
    rw [← evalL5_rns_eq]; simp only [evalL5_rns, Matrix.cons_val]
    rw [k12 _ (by omega)]; dsimp only [env11]
    rw [hrB.2.2.2.1, k10 79 (by omega), k10 77 (by omega),
      p_in_10_8 46 (by omega), p_in_10_8 40 (by omega), p_in_10_8 58 (by omega), htw79, htw77,
      p_in_8_4 46 (by omega), hc22, hc31, p_in_8_5 58 (by omega), ht58, p_in_8_3 40 (by omega), he2, he3]
    push_cast; ring
  have hL4 : env12 101 = (L5 x c tp 4 : ZMod M) := by
    rw [← evalL5_rns_eq]; simp only [evalL5_rns, Matrix.cons_val]
    rw [k12 _ (by omega)]; dsimp only [env11]
    rw [hrB.2.2.2.2, p_in_10_8 45 (by omega), k10 80 (by omega),
      p_in_10_8 65 (by omega), p_in_10_8 42 (by omega), p_in_10_8 59 (by omega), htw80, hm65,
      p_in_8_4 45 (by omega), hc11, hc44, hc30, p_in_8_5 59 (by omega), ht59, p_in_8_3 42 (by omega), he3, he4]
    push_cast; ring
  have hL5 : env12 104 = (L5 x c tp 5 : ZMod M) := by
    rw [← evalL5_rns_eq]; simp only [evalL5_rns, Matrix.cons_val]
    dsimp only [env12]
    rw [hrC.2.2.2.1, k11 81 (by omega), k10 81 (by omega),
      p_in_11_8 43 (by omega), p_in_11_8 60 (by omega), p_in_11_8 74 (by omega),
      htw81, hm74, hc42, hc10, p_in_8_5 60 (by omega), ht60,
      p_in_8_3 43 (by omega), he4, he5]; push_cast; ring
  have hL6 : env12 106 = (L5 x c tp 6 : ZMod M) := by
    rw [← evalL5_rns_eq]; simp only [evalL5_rns, Matrix.cons_val]
    dsimp only [env12]
    rw [hrC.2.2.2.2, p_in_11_8 44 (by omega), p_in_11_8 69 (by omega), p_in_11_8 61 (by omega),
      hm69, p_in_8_4 44 (by omega), hc00, hc22, p_in_8_5 61 (by omega), ht61, he5]; push_cast; ring
  have hq_0 : env12 10 = (q' 0 : ZMod M) := (p_in_12_0 10 (by omega)).trans (hq 0)
  have hq_1 : env12 11 = (q' 1 : ZMod M) := (p_in_12_0 11 (by omega)).trans (hq 1)
  have hq_2 : env12 12 = (q' 2 : ZMod M) := (p_in_12_0 12 (by omega)).trans (hq 2)
  have hq_3 : env12 13 = (q' 3 : ZMod M) := (p_in_12_0 13 (by omega)).trans (hq 3)
  have hq_4 : env12 14 = (q' 4 : ZMod M) := (p_in_12_0 14 (by omega)).trans (hq 4)
  have hq_5 : env12 15 = (q' 5 : ZMod M) := (p_in_12_0 15 (by omega)).trans (hq 5)
  have hq_6 : env12 16 = (q' 6 : ZMod M) := (p_in_12_0 16 (by omega)).trans (hq 6)
  have hp_r : env12 22 = (p_secp_int : ZMod M) := (p_in_12_1 22 (by omega)).trans hc0_p
  have hbp_r : env12 23 = ((24 : ℤ) * p_secp_int : ZMod M) := (p_in_12_1 23 (by omega)).trans hc0_bp
  rw [hq_0, hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hp_r, hbp_r, hL0, hL1, hL2, hL3, hL4, hL5, hL6]
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, _⟩ k
    fin_cases k <;> assumption
  · intro hall
    exact ⟨hall 0, hall 1, hall 2, hall 3, hall 4, hall 5, hall 6, fun _ => trivial⟩

/-! #### Factored Program for `m = 7` (`59` multiplications, `9` checks) -/

private def rns7_const (tp : TargetPowers p_secp) (M : ℕ) : List RnsInstr :=
  [ .const (intModNat tp.xR M)
  , .const (intModNat tp.yR M)
  , .const (intModNat tp.xR2 M)
  , .const (intModNat tp.xRyR M)
  , .const (intModNat tp.xR3 M)
  , .const (intModNat tp.xR2yR M)
  , .const (intModNat tp.xR4 M)
  , .const (intModNat p_secp_int M)
  , .const (intModNat (23 * p_secp_int) M) ]

private def rns7_esymL : List RnsInstr :=
  [ .add 0 1, .mul 0 1, .add 32 2, .mul 32 2, .add 33 35
  , .mul 33 2, .add 3 4, .mul 3 4, .add 5 6, .mul 5 6 ]

private def rns7_esymR : List RnsInstr :=
  [ .add 38 40, .mul 38 40, .add 39 41, .add 44 43
  , .mul 39 40, .mul 38 41, .add 46 47, .mul 39 41 ]

private def rns7_esymM1 : List RnsInstr :=
  [ .mul 34 42, .mul 34 45, .mul 36 42, .mul 34 48, .mul 36 45, .mul 37 42
  , .mul 34 49, .mul 36 48, .mul 37 45, .mul 36 49, .mul 37 48, .mul 37 49 ]

private def rns7_esymM2 : List RnsInstr :=
  [ .add 34 42
  , .add 45 50, .add 63 36
  , .add 48 51, .add 65 52, .add 66 37
  , .add 49 53, .add 68 54, .add 69 55
  , .add 56 57, .add 71 58
  , .add 59 60 ]

private def rns7_cM1 : List RnsInstr :=
  [ .mul 7 7, .mul 8 8, .mul 9 9, .mul 10 10, .mul 11 11, .mul 12 12, .mul 13 13, .mul 8 7 ]

private def rns7_cM2 : List RnsInstr :=
  [ .mul 10 7, .mul 12 7, .mul 10 8, .mul 12 8, .mul 12 10, .mul 11 9, .mul 13 9, .mul 13 11 ]

private def rns7_tM1 : List RnsInstr :=
  [ .mul 23 8, .mul 24 9, .mul 25 10, .mul 26 11, .mul 27 12, .mul 28 13 ]

private def rns7_tM2 : List RnsInstr :=
  [ .mul 23 62, .mul 23 64, .mul 23 67, .mul 23 70, .mul 23 72, .mul 23 73, .mul 23 61 ]

private def rns7_twosA : List RnsInstr :=
  [ .add 12 12, .add 10 10, .add 8 8, .add 7 7, .add 89 89, .add 86 86, .add 88 88 ]

private def rns7_twosB : List RnsInstr :=
  [ .add 85 85, .add 87 87, .add 84 84, .add 83 83, .add 82 82, .add 81 81 ]

private def rns7_resR7 : List RnsInstr :=
  [ .add 7 90, .sub 143 91, .add 144 92, .sub 145 93, .add 146 94, .sub 147 95, .add 148 29
  , .sub 130 80, .add 150 62, .add 151 23 ]

private def rns7_res65 : List RnsInstr :=
  [ .add 79 131, .sub 153 134, .sub 154 64, .sub 155 96
  , .add 135 132, .sub 157 78, .sub 158 136, .add 159 67, .add 160 97 ]

private def rns7_res43 : List RnsInstr :=
  [ .add 77 137, .add 162 133, .sub 163 138, .sub 164 106, .sub 165 70, .sub 166 98
  , .add 139 140, .sub 168 76, .sub 169 119, .add 170 72, .add 171 99 ]

private def rns7_res210 : List RnsInstr :=
  [ .add 75 141, .sub 173 110, .sub 174 124, .sub 175 73, .sub 176 100
  , .sub 142 129, .add 178 61, .add 179 101
  , .sub 74 114, .sub 181 102 ]

def rnsProg7 (tp : TargetPowers p_secp) (M : ℕ) : List RnsInstr :=
  rns7_const tp M ++ rns7_esymL ++ rns7_esymR ++ rns7_esymM1 ++ rns7_esymM2 ++
    rns7_cM1 ++ rns7_cM2 ++ rns7_tM1 ++ rns7_tM2 ++
    mul7Instrs 80 103 ++ mul7Instrs 78 107 ++ mul7Instrs 76 111 ++
    mul14Instrs 89 115 ++ mul14Instrs 88 120 ++ mul14Instrs 87 125 ++
    rns7_twosA ++ rns7_twosB ++ rns7_resR7 ++ rns7_res65 ++ rns7_res43 ++ rns7_res210 ++
    qCheckListProg 30 31 183 [(14, 149), (15, 152), (16, 156), (17, 161), (18, 167),
      (19, 172), (20, 177), (21, 180), (22, 182)]

private lemma rns7_const_nGates (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgGates (rns7_const tp M) = 0 := rfl

private lemma rns7_const_nChecks (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgChecks (rns7_const tp M) = 0 := rfl

private lemma rns7_const_nRegs (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgRegs (rns7_const tp M) = 9 := rfl

lemma rnsProg7_nGates (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgGates (rnsProg7 tp M) = 1893050 := by
  unfold rnsProg7
  simp only [rnsProgGates_append, rns7_const_nGates, mul7Instrs_nGates, mul14Instrs_nGates,
    qCheckListProg_nGates, List.length_cons, List.length_nil]
  unfold rns7_esymL rns7_esymR rns7_esymM1 rns7_esymM2
    rns7_cM1 rns7_cM2 rns7_tM1 rns7_tM2
    rns7_twosA rns7_twosB rns7_resR7 rns7_res65 rns7_res43 rns7_res210
  simp only [rnsProgGates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RnsInstr.nGates]
  norm_num

lemma rnsProg7_nChecks (tp : TargetPowers p_secp) (M : ℕ) :
    rnsProgChecks (rnsProg7 tp M) = 9 := by
  unfold rnsProg7
  simp only [rnsProgChecks_append, rns7_const_nChecks, mul7Instrs_nChecks, mul14Instrs_nChecks,
    qCheckListProg_nChecks, List.length_cons, List.length_nil]
  unfold rns7_esymL rns7_esymR rns7_esymM1 rns7_esymM2
    rns7_cM1 rns7_cM2 rns7_tM1 rns7_tM2
    rns7_twosA rns7_twosB rns7_resR7 rns7_res65 rns7_res43 rns7_res210
  simp only [rnsProgChecks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RnsInstr.nChecks]
  norm_num

private lemma rns7_const_eval (tp : TargetPowers p_secp) {M : ℕ} (hM : 0 < M) (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 23 env (rns7_const tp M)
    res.1 = True ∧ res.2.1 = 32 ∧ (∀ r < 23, res.2.2 r = env r) ∧
      res.2.2 23 = (tp.xR : ZMod M) ∧ res.2.2 24 = (tp.yR : ZMod M) ∧
      res.2.2 25 = (tp.xR2 : ZMod M) ∧ res.2.2 26 = (tp.xRyR : ZMod M) ∧
      res.2.2 27 = (tp.xR3 : ZMod M) ∧ res.2.2 28 = (tp.xR2yR : ZMod M) ∧
      res.2.2 29 = (tp.xR4 : ZMod M) ∧ res.2.2 30 = (p_secp_int : ZMod M) ∧
      res.2.2 31 = ((23 : ℤ) * p_secp_int : ZMod M) := by
  have h1 : ((intModNat tp.xR M % M : ℕ) : ZMod M) = (tp.xR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h2 : ((intModNat tp.yR M % M : ℕ) : ZMod M) = (tp.yR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h3 : ((intModNat tp.xR2 M % M : ℕ) : ZMod M) = (tp.xR2 : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h4 : ((intModNat tp.xRyR M % M : ℕ) : ZMod M) = (tp.xRyR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h5 : ((intModNat tp.xR3 M % M : ℕ) : ZMod M) = (tp.xR3 : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h6 : ((intModNat tp.xR2yR M % M : ℕ) : ZMod M) = (tp.xR2yR : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h7 : ((intModNat tp.xR4 M % M : ℕ) : ZMod M) = (tp.xR4 : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h8 : ((intModNat p_secp_int M % M : ℕ) : ZMod M) = (p_secp_int : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]
  have h9 : ((intModNat (23 * p_secp_int) M % M : ℕ) : ZMod M) = ((23 : ℤ) * p_secp_int : ZMod M) := by
    rw [Nat.mod_eq_of_lt (intModNat_lt hM), intModNat_zmod hM]; push_cast; rfl
  refine ⟨rfl, by rw [evalRnsEnv_nRegs, rns7_const_nRegs], fun r hr => evalRnsEnv_lt_unchanged M _ 23 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide only [rns7_const, evalRnsEnv, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private lemma rns7_esymL_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 32 env rns7_esymL
    res.1 = True ∧ res.2.1 = 42 ∧ (∀ r < 32, res.2.2 r = env r) ∧
      res.2.2 34 = (env 0 + env 1) + env 2 ∧
      res.2.2 36 = env 0 * env 1 + (env 0 + env 1) * env 2 ∧
      res.2.2 37 = env 0 * env 1 * env 2 ∧
      res.2.2 38 = env 3 + env 4 ∧ res.2.2 39 = env 3 * env 4 ∧
      res.2.2 40 = env 5 + env 6 ∧ res.2.2 41 = env 5 * env 6 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 32 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_esymL, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_esymR_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 42 env rns7_esymR
    res.1 = True ∧ res.2.1 = 50 ∧ (∀ r < 42, res.2.2 r = env r) ∧
      res.2.2 42 = env 38 + env 40 ∧
      res.2.2 45 = env 39 + env 38 * env 40 + env 41 ∧
      res.2.2 48 = env 39 * env 40 + env 38 * env 41 ∧
      res.2.2 49 = env 39 * env 41 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 42 env r hr,
    ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_esymR, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_esymM1_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 50 env rns7_esymM1
    res.1 = True ∧ res.2.1 = 62 ∧ (∀ r < 50, res.2.2 r = env r) ∧
      res.2.2 50 = env 34 * env 42 ∧ res.2.2 51 = env 34 * env 45 ∧
      res.2.2 52 = env 36 * env 42 ∧ res.2.2 53 = env 34 * env 48 ∧
      res.2.2 54 = env 36 * env 45 ∧ res.2.2 55 = env 37 * env 42 ∧
      res.2.2 56 = env 34 * env 49 ∧ res.2.2 57 = env 36 * env 48 ∧
      res.2.2 58 = env 37 * env 45 ∧ res.2.2 59 = env 36 * env 49 ∧
      res.2.2 60 = env 37 * env 48 ∧ res.2.2 61 = env 37 * env 49 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 50 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_esymM1, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_esymM2_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 62 env rns7_esymM2
    res.1 = True ∧ res.2.1 = 74 ∧ (∀ r < 62, res.2.2 r = env r) ∧
      res.2.2 62 = env 34 + env 42 ∧
      res.2.2 64 = env 45 + env 50 + env 36 ∧
      res.2.2 67 = env 48 + env 51 + env 52 + env 37 ∧
      res.2.2 70 = env 49 + env 53 + env 54 + env 55 ∧
      res.2.2 72 = env 56 + env 57 + env 58 ∧
      res.2.2 73 = env 59 + env 60 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 62 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_esymM2, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_cM1_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 74 env rns7_cM1
    res.1 = True ∧ res.2.1 = 82 ∧ (∀ r < 74, res.2.2 r = env r) ∧
      res.2.2 74 = env 7 * env 7 ∧ res.2.2 75 = env 8 * env 8 ∧
      res.2.2 76 = env 9 * env 9 ∧ res.2.2 77 = env 10 * env 10 ∧
      res.2.2 78 = env 11 * env 11 ∧ res.2.2 79 = env 12 * env 12 ∧
      res.2.2 80 = env 13 * env 13 ∧ res.2.2 81 = env 8 * env 7 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 74 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_cM1, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_cM2_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 82 env rns7_cM2
    res.1 = True ∧ res.2.1 = 90 ∧ (∀ r < 82, res.2.2 r = env r) ∧
      res.2.2 82 = env 10 * env 7 ∧ res.2.2 83 = env 12 * env 7 ∧
      res.2.2 84 = env 10 * env 8 ∧ res.2.2 85 = env 12 * env 8 ∧
      res.2.2 86 = env 12 * env 10 ∧ res.2.2 87 = env 11 * env 9 ∧
      res.2.2 88 = env 13 * env 9 ∧ res.2.2 89 = env 13 * env 11 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 82 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_cM2, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_tM1_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 90 env rns7_tM1
    res.1 = True ∧ res.2.1 = 96 ∧ (∀ r < 90, res.2.2 r = env r) ∧
      res.2.2 90 = env 23 * env 8 ∧ res.2.2 91 = env 24 * env 9 ∧
      res.2.2 92 = env 25 * env 10 ∧ res.2.2 93 = env 26 * env 11 ∧
      res.2.2 94 = env 27 * env 12 ∧ res.2.2 95 = env 28 * env 13 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 90 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_tM1, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_tM2_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 96 env rns7_tM2
    res.1 = True ∧ res.2.1 = 103 ∧ (∀ r < 96, res.2.2 r = env r) ∧
      res.2.2 96 = env 23 * env 62 ∧ res.2.2 97 = env 23 * env 64 ∧
      res.2.2 98 = env 23 * env 67 ∧ res.2.2 99 = env 23 * env 70 ∧
      res.2.2 100 = env 23 * env 72 ∧ res.2.2 101 = env 23 * env 73 ∧
      res.2.2 102 = env 23 * env 61 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 96 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_tM2, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_twosA_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 130 env rns7_twosA
    res.1 = True ∧ res.2.1 = 137 ∧ (∀ r < 130, res.2.2 r = env r) ∧
      res.2.2 130 = 2 * env 12 ∧ res.2.2 131 = 2 * env 10 ∧
      res.2.2 132 = 2 * env 8 ∧ res.2.2 133 = 2 * env 7 ∧
      res.2.2 134 = 2 * env 89 ∧ res.2.2 135 = 2 * env 86 ∧
      res.2.2 136 = 2 * env 88 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 130 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_twosA, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_twosB_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 137 env rns7_twosB
    res.1 = True ∧ res.2.1 = 143 ∧ (∀ r < 137, res.2.2 r = env r) ∧
      res.2.2 137 = 2 * env 85 ∧ res.2.2 138 = 2 * env 87 ∧
      res.2.2 139 = 2 * env 84 ∧ res.2.2 140 = 2 * env 83 ∧
      res.2.2 141 = 2 * env 82 ∧ res.2.2 142 = 2 * env 81 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 137 env r hr,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_twosB, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_resR7_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 143 env rns7_resR7
    res.1 = True ∧ res.2.1 = 153 ∧ (∀ r < 143, res.2.2 r = env r) ∧
      res.2.2 149 = env 7 + env 90 - env 91 + env 92 - env 93 + env 94 - env 95 + env 29 ∧
      res.2.2 152 = env 130 - env 80 + env 62 + env 23 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 143 env r hr,
    ?_, ?_⟩ <;>
    (simp +decide only [rns7_resR7, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_res65_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 153 env rns7_res65
    res.1 = True ∧ res.2.1 = 162 ∧ (∀ r < 153, res.2.2 r = env r) ∧
      res.2.2 156 = env 79 + env 131 - env 134 - env 64 - env 96 ∧
      res.2.2 161 = env 135 + env 132 - env 78 - env 136 + env 67 + env 97 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 153 env r hr,
    ?_, ?_⟩ <;>
    (simp +decide only [rns7_res65, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_res43_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 162 env rns7_res43
    res.1 = True ∧ res.2.1 = 173 ∧ (∀ r < 162, res.2.2 r = env r) ∧
      res.2.2 167 = env 77 + env 137 + env 133 - env 138 - env 106 - env 70 - env 98 ∧
      res.2.2 172 = env 139 + env 140 - env 76 - env 119 + env 72 + env 99 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 162 env r hr,
    ?_, ?_⟩ <;>
    (simp +decide only [rns7_res43, evalRnsEnv, ↓reduceIte]; try ring)

private lemma rns7_res210_eval {M : ℕ} (env : ℕ → ZMod M) :
    let res := evalRnsEnv M 173 env rns7_res210
    res.1 = True ∧ res.2.1 = 183 ∧ (∀ r < 173, res.2.2 r = env r) ∧
      res.2.2 177 = env 75 + env 141 - env 110 - env 124 - env 73 - env 100 ∧
      res.2.2 180 = env 142 - env 129 + env 61 + env 101 ∧
      res.2.2 182 = env 74 - env 114 - env 102 := by
  refine ⟨rfl, by rw [evalRnsEnv_nRegs]; decide, fun r hr => evalRnsEnv_lt_unchanged M _ 173 env r hr,
    ?_, ?_, ?_⟩ <;>
    (simp +decide only [rns7_res210, evalRnsEnv, ↓reduceIte]; try ring)

lemma rnsProg7_eval (tp : TargetPowers p_secp) {M : ℕ} (hM : 0 < M)
    (x c : Fin 7 → ℤ) (q' : Fin 9 → ℤ) (env : ℕ → ZMod M)
    (hx : ∀ i : Fin 7, env i.1 = (x i : ZMod M))
    (hc : ∀ i : Fin 7, env (7 + i.1) = (c i : ZMod M))
    (hq : ∀ k : Fin 9, env (14 + k.1) = (q' k : ZMod M)) :
    (evalRnsEnv M 23 env (rnsProg7 tp M)).1 ↔
      ∀ k : Fin 9,
        ((q' k - (23 : ℤ) * p_secp_int) * p_secp_int : ZMod M) = (L7 x c tp k : ZMod M) := by
  unfold rnsProg7
  simp only [List.append_assoc]
  rw [evalRnsEnv_append]
  have hc0 := rns7_const_eval tp hM env
  rw [hc0.1, true_and, hc0.2.1]
  set env1 := (evalRnsEnv M 23 env (rns7_const tp M)).2.2
  have heL := rns7_esymL_eval env1
  rw [evalRnsEnv_append, heL.1, true_and, heL.2.1]
  set env2 := (evalRnsEnv M 32 env1 rns7_esymL).2.2
  have heR := rns7_esymR_eval env2
  rw [evalRnsEnv_append, heR.1, true_and, heR.2.1]
  set env3 := (evalRnsEnv M 42 env2 rns7_esymR).2.2
  have heM1 := rns7_esymM1_eval env3
  rw [evalRnsEnv_append, heM1.1, true_and, heM1.2.1]
  set env4 := (evalRnsEnv M 50 env3 rns7_esymM1).2.2
  have heM2 := rns7_esymM2_eval env4
  rw [evalRnsEnv_append, heM2.1, true_and, heM2.2.1]
  set env5 := (evalRnsEnv M 62 env4 rns7_esymM2).2.2
  have hc1 := rns7_cM1_eval env5
  rw [evalRnsEnv_append, hc1.1, true_and, hc1.2.1]
  set env6 := (evalRnsEnv M 74 env5 rns7_cM1).2.2
  have hc2 := rns7_cM2_eval env6
  rw [evalRnsEnv_append, hc2.1, true_and, hc2.2.1]
  set env7 := (evalRnsEnv M 82 env6 rns7_cM2).2.2
  have ht1 := rns7_tM1_eval env7
  rw [evalRnsEnv_append, ht1.1, true_and, ht1.2.1]
  set env8 := (evalRnsEnv M 90 env7 rns7_tM1).2.2
  have ht2 := rns7_tM2_eval env8
  rw [evalRnsEnv_append, ht2.1, true_and, ht2.2.1]
  set env9 := (evalRnsEnv M 96 env8 rns7_tM2).2.2
  have h7a := mul7Instrs_eval M env9 80 103 (by omega)
  rw [evalRnsEnv_append, h7a.1, true_and, h7a.2.1]
  set env10 := (evalRnsEnv M 103 env9 (mul7Instrs 80 103)).2.2
  have h7b := mul7Instrs_eval M env10 78 107 (by omega)
  rw [evalRnsEnv_append, h7b.1, true_and, h7b.2.1]
  set env11 := (evalRnsEnv M 107 env10 (mul7Instrs 78 107)).2.2
  have h7c := mul7Instrs_eval M env11 76 111 (by omega)
  rw [evalRnsEnv_append, h7c.1, true_and, h7c.2.1]
  set env12 := (evalRnsEnv M 111 env11 (mul7Instrs 76 111)).2.2
  have h14a := mul14Instrs_eval M env12 89 115 (by omega)
  rw [evalRnsEnv_append, h14a.1, true_and, h14a.2.1]
  set env13 := (evalRnsEnv M 115 env12 (mul14Instrs 89 115)).2.2
  have h14b := mul14Instrs_eval M env13 88 120 (by omega)
  rw [evalRnsEnv_append, h14b.1, true_and, h14b.2.1]
  set env14 := (evalRnsEnv M 120 env13 (mul14Instrs 88 120)).2.2
  have h14c := mul14Instrs_eval M env14 87 125 (by omega)
  rw [evalRnsEnv_append, h14c.1, true_and, h14c.2.1]
  set env15 := (evalRnsEnv M 125 env14 (mul14Instrs 87 125)).2.2
  have htwA := rns7_twosA_eval env15
  rw [evalRnsEnv_append, htwA.1, true_and, htwA.2.1]
  set env16 := (evalRnsEnv M 130 env15 rns7_twosA).2.2
  have htwB := rns7_twosB_eval env16
  rw [evalRnsEnv_append, htwB.1, true_and, htwB.2.1]
  set env17 := (evalRnsEnv M 137 env16 rns7_twosB).2.2
  have hr7 := rns7_resR7_eval env17
  rw [evalRnsEnv_append, hr7.1, true_and, hr7.2.1]
  set env18 := (evalRnsEnv M 143 env17 rns7_resR7).2.2
  have h65 := rns7_res65_eval env18
  rw [evalRnsEnv_append, h65.1, true_and, h65.2.1]
  set env19 := (evalRnsEnv M 153 env18 rns7_res65).2.2
  have h43 := rns7_res43_eval env19
  rw [evalRnsEnv_append, h43.1, true_and, h43.2.1]
  set env20 := (evalRnsEnv M 162 env19 rns7_res43).2.2
  have h210 := rns7_res210_eval env20
  rw [evalRnsEnv_append, h210.1, true_and, h210.2.1]
  set env21 := (evalRnsEnv M 173 env20 rns7_res210).2.2
  have hq0 := qCheckListProg_eval M 30 31 183 (by omega) (by omega)
    [(14, 149), (15, 152), (16, 156), (17, 161), (18, 167), (19, 172), (20, 177), (21, 180), (22, 182)]
    (by intro pr hpr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    env21
  rw [hq0]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  have k1 : ∀ r < 23, env1 r = env r := hc0.2.2.1
  have k2 : ∀ r < 32, env2 r = env1 r := heL.2.2.1
  have k3 : ∀ r < 42, env3 r = env2 r := heR.2.2.1
  have k4 : ∀ r < 50, env4 r = env3 r := heM1.2.2.1
  have k5 : ∀ r < 62, env5 r = env4 r := heM2.2.2.1
  have k6 : ∀ r < 74, env6 r = env5 r := hc1.2.2.1
  have k7 : ∀ r < 82, env7 r = env6 r := hc2.2.2.1
  have k8 : ∀ r < 90, env8 r = env7 r := ht1.2.2.1
  have k9 : ∀ r < 96, env9 r = env8 r := ht2.2.2.1
  have k10 : ∀ r < 103, env10 r = env9 r := h7a.2.2.1
  have k11 : ∀ r < 107, env11 r = env10 r := h7b.2.2.1
  have k12 : ∀ r < 111, env12 r = env11 r := h7c.2.2.1
  have k13 : ∀ r < 115, env13 r = env12 r := h14a.2.2.1
  have k14 : ∀ r < 120, env14 r = env13 r := h14b.2.2.1
  have k15 : ∀ r < 125, env15 r = env14 r := h14c.2.2.1
  have k16 : ∀ r < 130, env16 r = env15 r := htwA.2.2.1
  have k17 : ∀ r < 137, env17 r = env16 r := htwB.2.2.1
  have k18 : ∀ r < 143, env18 r = env17 r := hr7.2.2.1
  have k19 : ∀ r < 153, env19 r = env18 r := h65.2.2.1
  have k20 : ∀ r < 162, env20 r = env19 r := h43.2.2.1
  have k21 : ∀ r < 173, env21 r = env20 r := h210.2.2.1
  have hx_0 : env 0 = (x 0 : ZMod M) := hx 0
  have hx_1 : env 1 = (x 1 : ZMod M) := hx 1
  have hx_2 : env 2 = (x 2 : ZMod M) := hx 2
  have hx_3 : env 3 = (x 3 : ZMod M) := hx 3
  have hx_4 : env 4 = (x 4 : ZMod M) := hx 4
  have hx_5 : env 5 = (x 5 : ZMod M) := hx 5
  have hx_6 : env 6 = (x 6 : ZMod M) := hx 6
  have hc_0 : env 7 = (c 0 : ZMod M) := hc 0
  have hc_1 : env 8 = (c 1 : ZMod M) := hc 1
  have hc_2 : env 9 = (c 2 : ZMod M) := hc 2
  have hc_3 : env 10 = (c 3 : ZMod M) := hc 3
  have hc_4 : env 11 = (c 4 : ZMod M) := hc 4
  have hc_5 : env 12 = (c 5 : ZMod M) := hc 5
  have hc_6 : env 13 = (c 6 : ZMod M) := hc 6
  have hc0_xR : env1 23 = (tp.xR : ZMod M) := hc0.2.2.2.1
  have hc0_yR : env1 24 = (tp.yR : ZMod M) := hc0.2.2.2.2.1
  have hc0_xR2 : env1 25 = (tp.xR2 : ZMod M) := hc0.2.2.2.2.2.1
  have hc0_xRyR : env1 26 = (tp.xRyR : ZMod M) := hc0.2.2.2.2.2.2.1
  have hc0_xR3 : env1 27 = (tp.xR3 : ZMod M) := hc0.2.2.2.2.2.2.2.1
  have hc0_xR2yR : env1 28 = (tp.xR2yR : ZMod M) := hc0.2.2.2.2.2.2.2.2.1
  have hc0_xR4 : env1 29 = (tp.xR4 : ZMod M) := hc0.2.2.2.2.2.2.2.2.2.1
  have hc0_p : env1 30 = (p_secp_int : ZMod M) := hc0.2.2.2.2.2.2.2.2.2.2.1
  have hc0_bp : env1 31 = ((23 : ℤ) * p_secp_int : ZMod M) := hc0.2.2.2.2.2.2.2.2.2.2.2
  -- Cumulative radius-preservation maps:
  have p_in_2_0 : ∀ r < 23, env2 r = env r := fun r hr => (k2 r (by omega)).trans (k1 r hr)
  have p_in_3_1 : ∀ r < 32, env3 r = env1 r := fun r hr => (k3 r (by omega)).trans (k2 r hr)
  have p_in_5_1 : ∀ r < 32, env5 r = env1 r := fun r hr => (k5 r (by omega)).trans ((k4 r (by omega)).trans (p_in_3_1 r hr))
  have p_in_5_0 : ∀ r < 23, env5 r = env r := fun r hr => (p_in_5_1 r (by omega)).trans (k1 r hr)
  have p_in_6_0 : ∀ r < 23, env6 r = env r := fun r hr => (k6 r (by omega)).trans (p_in_5_0 r hr)
  have p_in_7_5 : ∀ r < 74, env7 r = env5 r := fun r hr => (k7 r (by omega)).trans (k6 r hr)
  have p_in_7_0 : ∀ r < 23, env7 r = env r := fun r hr => (p_in_7_5 r (by omega)).trans (p_in_5_0 r hr)
  have p_in_9_7 : ∀ r < 90, env9 r = env7 r := fun r hr => (k9 r (by omega)).trans (k8 r hr)
  have p_in_15_1 : ∀ r < 32, env15 r = env1 r := fun r hr =>
    (k15 r (by omega)).trans ((k14 r (by omega)).trans ((k13 r (by omega)).trans ((k12 r (by omega)).trans
      ((k11 r (by omega)).trans ((k10 r (by omega)).trans ((p_in_9_7 r (by omega)).trans
        ((p_in_7_5 r (by omega)).trans (p_in_5_1 r hr))))))))
  have p_in_15_0 : ∀ r < 23, env15 r = env r := fun r hr => (p_in_15_1 r (by omega)).trans (k1 r hr)
  have p_in_15_5 : ∀ r < 74, env15 r = env5 r := fun r hr =>
    (k15 r (by omega)).trans ((k14 r (by omega)).trans ((k13 r (by omega)).trans ((k12 r (by omega)).trans
      ((k11 r (by omega)).trans ((k10 r (by omega)).trans ((p_in_9_7 r (by omega)).trans (p_in_7_5 r hr)))))))
  have p_in_15_7 : ∀ r < 90, env15 r = env7 r := fun r hr =>
    (k15 r (by omega)).trans ((k14 r (by omega)).trans ((k13 r (by omega)).trans ((k12 r (by omega)).trans
      ((k11 r (by omega)).trans ((k10 r (by omega)).trans (p_in_9_7 r hr))))))
  have p_in_15_9 : ∀ r < 103, env15 r = env9 r := fun r hr =>
    (k15 r (by omega)).trans ((k14 r (by omega)).trans ((k13 r (by omega)).trans ((k12 r (by omega)).trans
      ((k11 r (by omega)).trans (k10 r hr)))))
  have p_in_17_15 : ∀ r < 130, env17 r = env15 r := fun r hr => (k17 r (by omega)).trans (k16 r hr)
  have p_in_21_17 : ∀ r < 143, env21 r = env17 r := fun r hr =>
    (k21 r (by omega)).trans ((k20 r (by omega)).trans ((k19 r (by omega)).trans (k18 r hr)))
  have p_in_21_1 : ∀ r < 32, env21 r = env1 r := fun r hr =>
    (p_in_21_17 r (by omega)).trans ((p_in_17_15 r (by omega)).trans (p_in_15_1 r hr))
  have p_in_21_0 : ∀ r < 23, env21 r = env r := fun r hr => (p_in_21_1 r (by omega)).trans (k1 r hr)
  -- Left and right elementary symmetric polynomials:
  have hl1 : env2 34 = (x 0 + x 1 + x 2 : ZMod M) := by
    dsimp only [env2]; rw [heL.2.2.2.1, k1 0 (by omega), k1 1 (by omega), k1 2 (by omega), hx_0, hx_1, hx_2]
  have hl2 : env2 36 = (x 0 * x 1 + (x 0 + x 1) * x 2 : ZMod M) := by
    dsimp only [env2]; rw [heL.2.2.2.2.1, k1 0 (by omega), k1 1 (by omega), k1 2 (by omega), hx_0, hx_1, hx_2]
  have hl3 : env2 37 = (x 0 * x 1 * x 2 : ZMod M) := by
    dsimp only [env2]; rw [heL.2.2.2.2.2.1, k1 0 (by omega), k1 1 (by omega), k1 2 (by omega), hx_0, hx_1, hx_2]
  have hs34 : env2 38 = (x 3 + x 4 : ZMod M) := by
    dsimp only [env2]; rw [heL.2.2.2.2.2.2.1, k1 3 (by omega), k1 4 (by omega), hx_3, hx_4]
  have hp34 : env2 39 = (x 3 * x 4 : ZMod M) := by
    dsimp only [env2]; rw [heL.2.2.2.2.2.2.2.1, k1 3 (by omega), k1 4 (by omega), hx_3, hx_4]
  have hs56 : env2 40 = (x 5 + x 6 : ZMod M) := by
    dsimp only [env2]; rw [heL.2.2.2.2.2.2.2.2.1, k1 5 (by omega), k1 6 (by omega), hx_5, hx_6]
  have hp56 : env2 41 = (x 5 * x 6 : ZMod M) := by
    dsimp only [env2]; rw [heL.2.2.2.2.2.2.2.2.2, k1 5 (by omega), k1 6 (by omega), hx_5, hx_6]
  have hr1 : env3 42 = (x 3 + x 4 + (x 5 + x 6) : ZMod M) := by
    dsimp only [env3]; rw [heR.2.2.2.1, hs34, hs56]
  have hr2 : env3 45 = (x 3 * x 4 + (x 3 + x 4) * (x 5 + x 6) + x 5 * x 6 : ZMod M) := by
    dsimp only [env3]; rw [heR.2.2.2.2.1, hp34, hs34, hs56, hp56]
  have hr3 : env3 48 = (x 3 * x 4 * (x 5 + x 6) + (x 3 + x 4) * (x 5 * x 6) : ZMod M) := by
    dsimp only [env3]; rw [heR.2.2.2.2.2.1, hp34, hs56, hs34, hp56]
  have hr4 : env3 49 = (x 3 * x 4 * (x 5 * x 6) : ZMod M) := by
    dsimp only [env3]; rw [heR.2.2.2.2.2.2, hp34, hp56]
  -- Merged `e1..e7` in `env5` (preserve `env4` on `34..49`):
  have he4_l : ∀ r < 42, env4 r = env2 r := fun r hr => (k4 r (by omega)).trans (k3 r hr)
  have he5_l : ∀ r < 42, env5 r = env2 r := fun r hr => (k5 r (by omega)).trans (he4_l r hr)
  have he5_r : ∀ r < 50, env5 r = env3 r := fun r hr => (k5 r (by omega)).trans (k4 r hr)
  have hm4_1 : env4 50 = env2 34 * env3 42 := by dsimp only [env4]; rw [heM1.2.2.2.1, k3 _ (by omega)]
  have hm4_2 : env4 51 = env2 34 * env3 45 := by dsimp only [env4]; rw [heM1.2.2.2.2.1, k3 _ (by omega)]
  have hm4_3 : env4 52 = env2 36 * env3 42 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_4 : env4 53 = env2 34 * env3 48 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_5 : env4 54 = env2 36 * env3 45 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_6 : env4 55 = env2 37 * env3 42 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_7 : env4 56 = env2 34 * env3 49 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_8 : env4 57 = env2 36 * env3 48 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_9 : env4 58 = env2 37 * env3 45 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_10 : env4 59 = env2 36 * env3 49 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.2.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_11 : env4 60 = env2 37 * env3 48 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, k3 _ (by omega)]
  have hm4_12 : env4 61 = env2 37 * env3 49 := by dsimp only [env4]; rw [heM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2, k3 _ (by omega)]
  have he1 : env5 62 = env2 34 + env3 42 := by dsimp only [env5]; rw [heM2.2.2.2.1, he4_l _ (by omega), k4 _ (by omega)]
  have he2 : env5 64 = env3 45 + env2 34 * env3 42 + env2 36 := by
    dsimp only [env5]; rw [heM2.2.2.2.2.1, k4 _ (by omega), hm4_1, he4_l _ (by omega)]
  have he3 : env5 67 = env3 48 + env2 34 * env3 45 + env2 36 * env3 42 + env2 37 := by
    dsimp only [env5]; rw [heM2.2.2.2.2.2.1, k4 _ (by omega), hm4_2, hm4_3, he4_l _ (by omega)]
  have he4 : env5 70 = env3 49 + env2 34 * env3 48 + env2 36 * env3 45 + env2 37 * env3 42 := by
    dsimp only [env5]; rw [heM2.2.2.2.2.2.2.1, k4 _ (by omega), hm4_4, hm4_5, hm4_6]
  have he5 : env5 72 = env2 34 * env3 49 + env2 36 * env3 48 + env2 37 * env3 45 := by
    dsimp only [env5]; rw [heM2.2.2.2.2.2.2.2.1, hm4_7, hm4_8, hm4_9]
  have he6 : env5 73 = env2 36 * env3 49 + env2 37 * env3 48 := by
    dsimp only [env5]; rw [heM2.2.2.2.2.2.2.2.2, hm4_10, hm4_11]
  have he7 : env5 61 = env2 37 * env3 49 := by rw [k5 _ (by omega), hm4_12]
  -- `c`-products in `env7` (`74..89`):
  have hc_74 : env7 74 = (c 0 * c 0 : ZMod M) := by rw [k7 _ (by omega)]; dsimp only [env6]; rw [hc1.2.2.2.1, p_in_5_0 7 (by omega), hc_0]
  have hc_75 : env7 75 = (c 1 * c 1 : ZMod M) := by rw [k7 _ (by omega)]; dsimp only [env6]; rw [hc1.2.2.2.2.1, p_in_5_0 8 (by omega), hc_1]
  have hc_76 : env7 76 = (c 2 * c 2 : ZMod M) := by rw [k7 _ (by omega)]; dsimp only [env6]; rw [hc1.2.2.2.2.2.1, p_in_5_0 9 (by omega), hc_2]
  have hc_77 : env7 77 = (c 3 * c 3 : ZMod M) := by rw [k7 _ (by omega)]; dsimp only [env6]; rw [hc1.2.2.2.2.2.2.1, p_in_5_0 10 (by omega), hc_3]
  have hc_78 : env7 78 = (c 4 * c 4 : ZMod M) := by rw [k7 _ (by omega)]; dsimp only [env6]; rw [hc1.2.2.2.2.2.2.2.1, p_in_5_0 11 (by omega), hc_4]
  have hc_79 : env7 79 = (c 5 * c 5 : ZMod M) := by rw [k7 _ (by omega)]; dsimp only [env6]; rw [hc1.2.2.2.2.2.2.2.2.1, p_in_5_0 12 (by omega), hc_5]
  have hc_80 : env7 80 = (c 6 * c 6 : ZMod M) := by rw [k7 _ (by omega)]; dsimp only [env6]; rw [hc1.2.2.2.2.2.2.2.2.2.1, p_in_5_0 13 (by omega), hc_6]
  have hc_81 : env7 81 = (c 1 * c 0 : ZMod M) := by rw [k7 _ (by omega)]; dsimp only [env6]; rw [hc1.2.2.2.2.2.2.2.2.2.2, p_in_5_0 8 (by omega), p_in_5_0 7 (by omega), hc_1, hc_0]
  have hc_82 : env7 82 = (c 3 * c 0 : ZMod M) := by dsimp only [env7]; rw [hc2.2.2.2.1, p_in_6_0 10 (by omega), p_in_6_0 7 (by omega), hc_3, hc_0]
  have hc_83 : env7 83 = (c 5 * c 0 : ZMod M) := by dsimp only [env7]; rw [hc2.2.2.2.2.1, p_in_6_0 12 (by omega), p_in_6_0 7 (by omega), hc_5, hc_0]
  have hc_84 : env7 84 = (c 3 * c 1 : ZMod M) := by dsimp only [env7]; rw [hc2.2.2.2.2.2.1, p_in_6_0 10 (by omega), p_in_6_0 8 (by omega), hc_3, hc_1]
  have hc_85 : env7 85 = (c 5 * c 1 : ZMod M) := by dsimp only [env7]; rw [hc2.2.2.2.2.2.2.1, p_in_6_0 12 (by omega), p_in_6_0 8 (by omega), hc_5, hc_1]
  have hc_86 : env7 86 = (c 5 * c 3 : ZMod M) := by dsimp only [env7]; rw [hc2.2.2.2.2.2.2.2.1, p_in_6_0 12 (by omega), p_in_6_0 10 (by omega), hc_5, hc_3]
  have hc_87 : env7 87 = (c 4 * c 2 : ZMod M) := by dsimp only [env7]; rw [hc2.2.2.2.2.2.2.2.2.1, p_in_6_0 11 (by omega), p_in_6_0 9 (by omega), hc_4, hc_2]
  have hc_88 : env7 88 = (c 6 * c 2 : ZMod M) := by dsimp only [env7]; rw [hc2.2.2.2.2.2.2.2.2.2.1, p_in_6_0 13 (by omega), p_in_6_0 9 (by omega), hc_6, hc_2]
  have hc_89 : env7 89 = (c 6 * c 4 : ZMod M) := by dsimp only [env7]; rw [hc2.2.2.2.2.2.2.2.2.2.2, p_in_6_0 13 (by omega), p_in_6_0 11 (by omega), hc_6, hc_4]
  -- `t`-products in `env9` (`90..102`):
  have p_in_7_1 : ∀ r < 32, env7 r = env1 r := fun r hr => (p_in_7_5 r (by omega)).trans (p_in_5_1 r hr)
  have p_in_8_1 : ∀ r < 32, env8 r = env1 r := fun r hr => (k8 r (by omega)).trans (p_in_7_1 r hr)
  have ht_90 : env9 90 = (tp.xR * c 1 : ZMod M) := by rw [k9 _ (by omega)]; dsimp only [env8]; rw [ht1.2.2.2.1, p_in_7_1 23 (by omega), hc0_xR, p_in_7_0 8 (by omega), hc_1]
  have ht_91 : env9 91 = (tp.yR * c 2 : ZMod M) := by rw [k9 _ (by omega)]; dsimp only [env8]; rw [ht1.2.2.2.2.1, p_in_7_1 24 (by omega), hc0_yR, p_in_7_0 9 (by omega), hc_2]
  have ht_92 : env9 92 = (tp.xR2 * c 3 : ZMod M) := by rw [k9 _ (by omega)]; dsimp only [env8]; rw [ht1.2.2.2.2.2.1, p_in_7_1 25 (by omega), hc0_xR2, p_in_7_0 10 (by omega), hc_3]
  have ht_93 : env9 93 = (tp.xRyR * c 4 : ZMod M) := by rw [k9 _ (by omega)]; dsimp only [env8]; rw [ht1.2.2.2.2.2.2.1, p_in_7_1 26 (by omega), hc0_xRyR, p_in_7_0 11 (by omega), hc_4]
  have ht_94 : env9 94 = (tp.xR3 * c 5 : ZMod M) := by rw [k9 _ (by omega)]; dsimp only [env8]; rw [ht1.2.2.2.2.2.2.2.1, p_in_7_1 27 (by omega), hc0_xR3, p_in_7_0 12 (by omega), hc_5]
  have ht_95 : env9 95 = (tp.xR2yR * c 6 : ZMod M) := by rw [k9 _ (by omega)]; dsimp only [env8]; rw [ht1.2.2.2.2.2.2.2.2, p_in_7_1 28 (by omega), hc0_xR2yR, p_in_7_0 13 (by omega), hc_6]
  have ht_96 : env9 96 = (tp.xR : ZMod M) * env5 62 := by dsimp only [env9]; rw [ht2.2.2.2.1, p_in_8_1 23 (by omega), hc0_xR, k8 _ (by omega), p_in_7_5 _ (by omega)]
  have ht_97 : env9 97 = (tp.xR : ZMod M) * env5 64 := by dsimp only [env9]; rw [ht2.2.2.2.2.1, p_in_8_1 23 (by omega), hc0_xR, k8 _ (by omega), p_in_7_5 _ (by omega)]
  have ht_98 : env9 98 = (tp.xR : ZMod M) * env5 67 := by dsimp only [env9]; rw [ht2.2.2.2.2.2.1, p_in_8_1 23 (by omega), hc0_xR, k8 _ (by omega), p_in_7_5 _ (by omega)]
  have ht_99 : env9 99 = (tp.xR : ZMod M) * env5 70 := by dsimp only [env9]; rw [ht2.2.2.2.2.2.2.1, p_in_8_1 23 (by omega), hc0_xR, k8 _ (by omega), p_in_7_5 _ (by omega)]
  have ht_100 : env9 100 = (tp.xR : ZMod M) * env5 72 := by dsimp only [env9]; rw [ht2.2.2.2.2.2.2.2.1, p_in_8_1 23 (by omega), hc0_xR, k8 _ (by omega), p_in_7_5 _ (by omega)]
  have ht_101 : env9 101 = (tp.xR : ZMod M) * env5 73 := by dsimp only [env9]; rw [ht2.2.2.2.2.2.2.2.2.1, p_in_8_1 23 (by omega), hc0_xR, k8 _ (by omega), p_in_7_5 _ (by omega)]
  have ht_102 : env9 102 = (tp.xR : ZMod M) * env5 61 := by dsimp only [env9]; rw [ht2.2.2.2.2.2.2.2.2.2, p_in_8_1 23 (by omega), hc0_xR, k8 _ (by omega), p_in_7_5 _ (by omega)]
  -- `mul7`/`mul14` in `env15`:
  have hm_106 : env15 106 = 7 * env7 80 := by rw [k15 _ (by omega), k14 _ (by omega), k13 _ (by omega), k12 _ (by omega), k11 _ (by omega)]; dsimp only [env10]; rw [h7a.2.2.2, p_in_9_7 _ (by omega)]
  have hm_110 : env15 110 = 7 * env7 78 := by rw [k15 _ (by omega), k14 _ (by omega), k13 _ (by omega), k12 _ (by omega)]; dsimp only [env11]; rw [h7b.2.2.2, k10 _ (by omega), p_in_9_7 _ (by omega)]
  have hm_114 : env15 114 = 7 * env7 76 := by rw [k15 _ (by omega), k14 _ (by omega), k13 _ (by omega)]; dsimp only [env12]; rw [h7c.2.2.2, k11 _ (by omega), k10 _ (by omega), p_in_9_7 _ (by omega)]
  have hm_119 : env15 119 = 14 * env7 89 := by rw [k15 _ (by omega), k14 _ (by omega)]; dsimp only [env13]; rw [h14a.2.2.2, k12 _ (by omega), k11 _ (by omega), k10 _ (by omega), p_in_9_7 _ (by omega)]
  have hm_124 : env15 124 = 14 * env7 88 := by rw [k15 _ (by omega)]; dsimp only [env14]; rw [h14b.2.2.2, k13 _ (by omega), k12 _ (by omega), k11 _ (by omega), k10 _ (by omega), p_in_9_7 _ (by omega)]
  have hm_129 : env15 129 = 14 * env7 87 := by dsimp only [env15]; rw [h14c.2.2.2, k14 _ (by omega), k13 _ (by omega), k12 _ (by omega), k11 _ (by omega), k10 _ (by omega), p_in_9_7 _ (by omega)]
  -- `twosA`, `twosB` in `env17`:
  have htw_130 : env17 130 = (2 * c 5 : ZMod M) := by rw [k17 _ (by omega)]; dsimp only [env16]; rw [htwA.2.2.2.1, p_in_15_0 12 (by omega), hc_5]
  have htw_131 : env17 131 = (2 * c 3 : ZMod M) := by rw [k17 _ (by omega)]; dsimp only [env16]; rw [htwA.2.2.2.2.1, p_in_15_0 10 (by omega), hc_3]
  have htw_132 : env17 132 = (2 * c 1 : ZMod M) := by rw [k17 _ (by omega)]; dsimp only [env16]; rw [htwA.2.2.2.2.2.1, p_in_15_0 8 (by omega), hc_1]
  have htw_133 : env17 133 = (2 * c 0 : ZMod M) := by rw [k17 _ (by omega)]; dsimp only [env16]; rw [htwA.2.2.2.2.2.2.1, p_in_15_0 7 (by omega), hc_0]
  have htw_134 : env17 134 = 2 * env7 89 := by rw [k17 _ (by omega)]; dsimp only [env16]; rw [htwA.2.2.2.2.2.2.2.1, p_in_15_7 _ (by omega)]
  have htw_135 : env17 135 = 2 * env7 86 := by rw [k17 _ (by omega)]; dsimp only [env16]; rw [htwA.2.2.2.2.2.2.2.2.1, p_in_15_7 _ (by omega)]
  have htw_136 : env17 136 = 2 * env7 88 := by rw [k17 _ (by omega)]; dsimp only [env16]; rw [htwA.2.2.2.2.2.2.2.2.2, p_in_15_7 _ (by omega)]
  have htw_137 : env17 137 = 2 * env7 85 := by dsimp only [env17]; rw [htwB.2.2.2.1, k16 _ (by omega), p_in_15_7 _ (by omega)]
  have htw_138 : env17 138 = 2 * env7 87 := by dsimp only [env17]; rw [htwB.2.2.2.2.1, k16 _ (by omega), p_in_15_7 _ (by omega)]
  have htw_139 : env17 139 = 2 * env7 84 := by dsimp only [env17]; rw [htwB.2.2.2.2.2.1, k16 _ (by omega), p_in_15_7 _ (by omega)]
  have htw_140 : env17 140 = 2 * env7 83 := by dsimp only [env17]; rw [htwB.2.2.2.2.2.2.1, k16 _ (by omega), p_in_15_7 _ (by omega)]
  have htw_141 : env17 141 = 2 * env7 82 := by dsimp only [env17]; rw [htwB.2.2.2.2.2.2.2.1, k16 _ (by omega), p_in_15_7 _ (by omega)]
  have htw_142 : env17 142 = 2 * env7 81 := by dsimp only [env17]; rw [htwB.2.2.2.2.2.2.2.2, k16 _ (by omega), p_in_15_7 _ (by omega)]
  have p_in_17_0 : ∀ r < 23, env17 r = env r := fun r hr => (p_in_17_15 r (by omega)).trans (p_in_15_0 r hr)
  have p_in_17_1 : ∀ r < 32, env17 r = env1 r := fun r hr => (p_in_17_15 r (by omega)).trans (p_in_15_1 r hr)
  have p_in_17_5 : ∀ r < 74, env17 r = env5 r := fun r hr => (p_in_17_15 r (by omega)).trans (p_in_15_5 r hr)
  have p_in_17_7 : ∀ r < 90, env17 r = env7 r := fun r hr => (p_in_17_15 r (by omega)).trans (p_in_15_7 r hr)
  have p_in_17_9 : ∀ r < 103, env17 r = env9 r := fun r hr => (p_in_17_15 r (by omega)).trans (p_in_15_9 r hr)
  have p_in_18_17 : ∀ r < 143, env18 r = env17 r := k18
  have p_in_19_17 : ∀ r < 143, env19 r = env17 r := fun r hr => (k19 r (by omega)).trans (k18 r hr)
  have p_in_20_17 : ∀ r < 143, env20 r = env17 r := fun r hr => (k20 r (by omega)).trans (p_in_19_17 r hr)
  -- Residuals `L_0..L_8`:
  have hL0 : env21 149 = (L7 x c tp 0 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val_zero]
    rw [k21 _ (by omega), k20 _ (by omega), k19 _ (by omega)]; dsimp only [env18]
    rw [hr7.2.2.2.1, p_in_17_0 7 (by omega), hc_0,
      p_in_17_9 90 (by omega), ht_90, p_in_17_9 91 (by omega), ht_91,
      p_in_17_9 92 (by omega), ht_92, p_in_17_9 93 (by omega), ht_93,
      p_in_17_9 94 (by omega), ht_94, p_in_17_9 95 (by omega), ht_95,
      p_in_17_1 29 (by omega), hc0_xR4]; push_cast; ring
  have hL1 : env21 152 = (L7 x c tp 1 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [k21 _ (by omega), k20 _ (by omega), k19 _ (by omega)]; dsimp only [env18]
    rw [hr7.2.2.2.2, htw_130, p_in_17_7 80 (by omega), hc_80, p_in_17_5 62 (by omega), he1, hl1, hr1,
      p_in_17_1 23 (by omega), hc0_xR]; push_cast; ring
  have hL2 : env21 156 = (L7 x c tp 2 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val]
    rw [k21 _ (by omega), k20 _ (by omega)]; dsimp only [env19]
    rw [h65.2.2.2.1, p_in_18_17 79 (by omega), p_in_18_17 131 (by omega), p_in_18_17 134 (by omega),
      p_in_18_17 64 (by omega), p_in_18_17 96 (by omega),
      p_in_17_7 79 (by omega), hc_79, htw_131, htw_134, hc_89,
      p_in_17_9 96 (by omega), ht_96, p_in_17_5 64 (by omega), he2, he1, hl1, hl2, hr1, hr2]
    push_cast; ring
  have hL3 : env21 161 = (L7 x c tp 3 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val]
    rw [k21 _ (by omega), k20 _ (by omega)]; dsimp only [env19]
    rw [h65.2.2.2.2, p_in_18_17 135 (by omega), p_in_18_17 132 (by omega), p_in_18_17 78 (by omega),
      p_in_18_17 136 (by omega), p_in_18_17 67 (by omega), p_in_18_17 97 (by omega),
      htw_135, hc_86, htw_132, p_in_17_7 78 (by omega), hc_78, htw_136, hc_88,
      p_in_17_9 97 (by omega), ht_97, p_in_17_5 67 (by omega), he3, he2, hl1, hl2, hl3, hr1, hr2, hr3]
    push_cast; ring
  have hL4 : env21 167 = (L7 x c tp 4 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val]
    rw [k21 _ (by omega)]; dsimp only [env20]
    rw [h43.2.2.2.1, p_in_19_17 77 (by omega), p_in_19_17 137 (by omega), p_in_19_17 133 (by omega),
      p_in_19_17 138 (by omega), p_in_19_17 106 (by omega), p_in_19_17 70 (by omega), p_in_19_17 98 (by omega),
      p_in_17_7 77 (by omega), hc_77, htw_137, hc_85, htw_133, htw_138, hc_87,
      p_in_17_15 106 (by omega), hm_106, hc_80,
      p_in_17_9 98 (by omega), ht_98, p_in_17_5 70 (by omega), he4, he3, hl1, hl2, hl3, hr1, hr2, hr3, hr4]
    push_cast; ring
  have hL5 : env21 172 = (L7 x c tp 5 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val]
    rw [k21 _ (by omega)]; dsimp only [env20]
    rw [h43.2.2.2.2, p_in_19_17 139 (by omega), p_in_19_17 140 (by omega), p_in_19_17 76 (by omega),
      p_in_19_17 119 (by omega), p_in_19_17 72 (by omega), p_in_19_17 99 (by omega),
      htw_139, hc_84, htw_140, hc_83, p_in_17_7 76 (by omega), hc_76,
      p_in_17_15 119 (by omega), hm_119, hc_89,
      p_in_17_9 99 (by omega), ht_99, p_in_17_5 72 (by omega), he5, he4, hl1, hl2, hl3, hr1, hr2, hr3, hr4]
    push_cast; ring
  have hL6 : env21 177 = (L7 x c tp 6 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val]
    dsimp only [env21]
    rw [h210.2.2.2.1, p_in_20_17 75 (by omega), p_in_20_17 141 (by omega), p_in_20_17 110 (by omega),
      p_in_20_17 124 (by omega), p_in_20_17 73 (by omega), p_in_20_17 100 (by omega),
      p_in_17_7 75 (by omega), hc_75, htw_141, hc_82,
      p_in_17_15 110 (by omega), hm_110, hc_78, p_in_17_15 124 (by omega), hm_124, hc_88,
      p_in_17_9 100 (by omega), ht_100, p_in_17_5 73 (by omega), he6, he5, hl1, hl2, hl3, hr2, hr3, hr4]
    push_cast; ring
  have hL7 : env21 180 = (L7 x c tp 7 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val]
    dsimp only [env21]
    rw [h210.2.2.2.2.1, p_in_20_17 142 (by omega), p_in_20_17 129 (by omega), p_in_20_17 61 (by omega), p_in_20_17 101 (by omega),
      htw_142, hc_81, p_in_17_15 129 (by omega), hm_129, hc_87,
      p_in_17_9 101 (by omega), ht_101, p_in_17_5 61 (by omega), he7, he6, hl2, hl3, hr3, hr4]
    push_cast; ring
  have hL8 : env21 182 = (L7 x c tp 8 : ZMod M) := by
    rw [← evalL7_rns_eq]; simp only [evalL7_rns, Matrix.cons_val]
    dsimp only [env21]
    rw [h210.2.2.2.2.2, p_in_20_17 74 (by omega), p_in_20_17 114 (by omega), p_in_20_17 102 (by omega),
      p_in_17_7 74 (by omega), hc_74, p_in_17_15 114 (by omega), hm_114, hc_76,
      p_in_17_9 102 (by omega), ht_102, he7, hl3, hr4]; push_cast; ring
  have hq_0 : env21 14 = (q' 0 : ZMod M) := (p_in_21_0 14 (by omega)).trans (hq 0)
  have hq_1 : env21 15 = (q' 1 : ZMod M) := (p_in_21_0 15 (by omega)).trans (hq 1)
  have hq_2 : env21 16 = (q' 2 : ZMod M) := (p_in_21_0 16 (by omega)).trans (hq 2)
  have hq_3 : env21 17 = (q' 3 : ZMod M) := (p_in_21_0 17 (by omega)).trans (hq 3)
  have hq_4 : env21 18 = (q' 4 : ZMod M) := (p_in_21_0 18 (by omega)).trans (hq 4)
  have hq_5 : env21 19 = (q' 5 : ZMod M) := (p_in_21_0 19 (by omega)).trans (hq 5)
  have hq_6 : env21 20 = (q' 6 : ZMod M) := (p_in_21_0 20 (by omega)).trans (hq 6)
  have hq_7 : env21 21 = (q' 7 : ZMod M) := (p_in_21_0 21 (by omega)).trans (hq 7)
  have hq_8 : env21 22 = (q' 8 : ZMod M) := (p_in_21_0 22 (by omega)).trans (hq 8)
  have hp_r : env21 30 = (p_secp_int : ZMod M) := (p_in_21_1 30 (by omega)).trans hc0_p
  have hbp_r : env21 31 = ((23 : ℤ) * p_secp_int : ZMod M) := (p_in_21_1 31 (by omega)).trans hc0_bp
  rw [hq_0, hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7, hq_8, hp_r, hbp_r,
    hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8]
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, _⟩ k
    fin_cases k <;> assumption
  · intro hall
    exact ⟨hall 0, hall 1, hall 2, hall 3, hall 4, hall 5, hall 6, hall 7, hall 8, fun _ => trivial⟩

/-! ### 6.6 Concrete Secp256k1 Degree-3 BTNs and Functional-vs-Relational Separation -/

attribute [irreducible] rnsProg3 rnsProg5 rnsProg7

private lemma initRnsEnv_x (m r M : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (i : Fin m) :
    initRnsEnv m r M w i.1 = ((decodeX m r w i % M : ℕ) : ZMod M) := by
  unfold initRnsEnv
  rw [dite_eq_left_of_eq_true (eq_true i.2)]

private lemma initRnsEnv_c (m r M : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (i : Fin m) :
    initRnsEnv m r M w (m + i.1) = ((decodeC m r w i % M : ℕ) : ZMod M) := by
  have h1 : ¬ (m + i.1 < m) := by omega
  have h2 : m + i.1 < 2 * m := by have := i.2; omega
  unfold initRnsEnv
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
  exact congrArg (fun x => ((decodeC m r w x % M : ℕ) : ZMod M)) (Fin.ext (by dsimp only; omega))

private lemma initRnsEnv_q (m r M : ℕ) (w : Fin (qrrWitnessBits m r) → Bool) (k : Fin (m + 2)) :
    initRnsEnv m r M w (2 * m + k.1) = ((decodeQ m r w k % M : ℕ) : ZMod M) := by
  have h1 : ¬ (2 * m + k.1 < m) := by omega
  have h2 : ¬ (2 * m + k.1 < 2 * m) := by omega
  have h3 : 2 * m + k.1 < 3 * m + 2 := by have := k.2; omega
  unfold initRnsEnv
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
    dite_eq_left_of_eq_true (eq_true h3)]
  exact congrArg (fun x => ((decodeQ m r w x % M : ℕ) : ZMod M)) (Fin.ext (by dsimp only; omega))

def qrrCheckDAG_3 (tp : TargetPowers p_secp) : CheckedDAG (qrrWitnessBits 3 86) 0 :=
  mkQRRCheckDAG 3 86 12 (by omega) (Or.inr (by omega)) (rnsProg3 tp)

def qrrCheckDAG_5 (tp : TargetPowers p_secp) : CheckedDAG (qrrWitnessBits 5 52) 0 :=
  mkQRRCheckDAG 5 52 24 (by omega) (Or.inl (by omega)) (rnsProg5 tp)

def qrrCheckDAG_7 (tp : TargetPowers p_secp) : CheckedDAG (qrrWitnessBits 7 37) 0 :=
  mkQRRCheckDAG 7 37 23 (by omega) (Or.inl (by omega)) (rnsProg7 tp)

lemma qrrCheckDAG_3_nGates (tp : TargetPowers p_secp) :
    (qrrCheckDAG_3 tp).nGates = 6558503 := by
  unfold qrrCheckDAG_3
  rw [mkQRRCheckDAG_nGates _ _ _ _ _ _ _ (fun j => rnsProg3_nGates tp (secpRnsModuli j))]
  norm_num

lemma qrrCheckDAG_5_nGates (tp : TargetPowers p_secp) :
    (qrrCheckDAG_5 tp).nGates = 12336769 := by
  unfold qrrCheckDAG_5
  rw [mkQRRCheckDAG_nGates _ _ _ _ _ _ _ (fun j => rnsProg5_nGates tp (secpRnsModuli j))]
  norm_num

lemma qrrCheckDAG_7_nGates (tp : TargetPowers p_secp) :
    (qrrCheckDAG_7 tp).nGates = 20024776 := by
  unfold qrrCheckDAG_7
  rw [mkQRRCheckDAG_nGates _ _ _ _ _ _ _ (fun j => rnsProg7_nGates tp (secpRnsModuli j))]
  norm_num

lemma qrrCheckDAG_3_nChecks (tp : TargetPowers p_secp) :
    (qrrCheckDAG_3 tp).nChecks = 56 := by
  unfold qrrCheckDAG_3
  rw [mkQRRCheckDAG_nChecks _ _ _ _ _ _ _ (fun j => rnsProg3_nChecks tp (secpRnsModuli j))]

lemma qrrCheckDAG_5_nChecks (tp : TargetPowers p_secp) :
    (qrrCheckDAG_5 tp).nChecks = 80 := by
  unfold qrrCheckDAG_5
  rw [mkQRRCheckDAG_nChecks _ _ _ _ _ _ _ (fun j => rnsProg5_nChecks tp (secpRnsModuli j))]

lemma qrrCheckDAG_7_nChecks (tp : TargetPowers p_secp) :
    (qrrCheckDAG_7 tp).nChecks = 104 := by
  unfold qrrCheckDAG_7
  rw [mkQRRCheckDAG_nChecks _ _ _ _ _ _ _ (fun j => rnsProg7_nChecks tp (secpRnsModuli j))]

lemma qrrCheckDAG_3_checksHold (tp : TargetPowers p_secp) (w : Fin (qrrWitnessBits 3 86) → Bool) :
    (qrrCheckDAG_3 tp).checksHold w = true ↔
      StrictOrdered 86 (decodeX 3 86 w) ∧
      (∀ i : Fin 3, decodeC 3 86 w i < p_secp) ∧
      (∀ k : Fin 5, decodeQ 3 86 w k < 2 * 12 * p_secp) ∧
      (∀ (j : Fin 9) (k : Fin 5),
        ((L3 (fun i => ((decodeX 3 86 w i % secpRnsModuli j : ℕ) : ℤ))
             (fun i => ((decodeC 3 86 w i % secpRnsModuli j : ℕ) : ℤ)) tp k : ℤ) :
          ZMod (secpRnsModuli j)) =
        ((((decodeQ 3 86 w k % secpRnsModuli j : ℕ) : ℤ) - (12 : ℤ) * p_secp_int) * p_secp_int :
          ZMod (secpRnsModuli j))) := by
  unfold qrrCheckDAG_3
  rw [mkQRRCheckDAG_checksHold _ _ _ _ _ (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hmod : ∀ j : Fin 9,
      (evalRnsEnv (secpRnsModuli j) 11 (initRnsEnv 3 86 (secpRnsModuli j) w)
        (rnsProg3 tp (secpRnsModuli j))).1 ↔
      ∀ k : Fin 5,
        ((L3 (fun i => ((decodeX 3 86 w i % secpRnsModuli j : ℕ) : ℤ))
             (fun i => ((decodeC 3 86 w i % secpRnsModuli j : ℕ) : ℤ)) tp k : ℤ) :
          ZMod (secpRnsModuli j)) =
        ((((decodeQ 3 86 w k % secpRnsModuli j : ℕ) : ℤ) - (12 : ℤ) * p_secp_int) * p_secp_int :
          ZMod (secpRnsModuli j)) := by
    intro j
    rw [rnsProg3_eval tp (secpRnsModuli_pos j)
      (fun i => ((decodeX 3 86 w i % secpRnsModuli j : ℕ) : ℤ))
      (fun i => ((decodeC 3 86 w i % secpRnsModuli j : ℕ) : ℤ))
      (fun k => ((decodeQ 3 86 w k % secpRnsModuli j : ℕ) : ℤ))
      (initRnsEnv 3 86 (secpRnsModuli j) w)
      (fun i => by rw [initRnsEnv_x, Int.cast_natCast])
      (fun i => by rw [initRnsEnv_c, Int.cast_natCast])
      (fun k => by rw [initRnsEnv_q, Int.cast_natCast])]
    exact ⟨fun h k => (h k).symm, fun h k => (h k).symm⟩
  exact ⟨fun h j => (hmod j).mp (h j), fun h j => (hmod j).mpr (h j)⟩

lemma qrrCheckDAG_5_checksHold (tp : TargetPowers p_secp) (w : Fin (qrrWitnessBits 5 52) → Bool) :
    (qrrCheckDAG_5 tp).checksHold w = true ↔
      StrictOrdered 52 (decodeX 5 52 w) ∧
      (∀ i : Fin 5, decodeC 5 52 w i < p_secp) ∧
      (∀ k : Fin 7, decodeQ 5 52 w k < 2 * 24 * p_secp) ∧
      (∀ (j : Fin 9) (k : Fin 7),
        ((L5 (fun i => ((decodeX 5 52 w i % secpRnsModuli j : ℕ) : ℤ))
             (fun i => ((decodeC 5 52 w i % secpRnsModuli j : ℕ) : ℤ)) tp k : ℤ) :
          ZMod (secpRnsModuli j)) =
        ((((decodeQ 5 52 w k % secpRnsModuli j : ℕ) : ℤ) - (24 : ℤ) * p_secp_int) * p_secp_int :
          ZMod (secpRnsModuli j))) := by
  unfold qrrCheckDAG_5
  rw [mkQRRCheckDAG_checksHold _ _ _ _ _ (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hmod : ∀ j : Fin 9,
      (evalRnsEnv (secpRnsModuli j) 17 (initRnsEnv 5 52 (secpRnsModuli j) w)
        (rnsProg5 tp (secpRnsModuli j))).1 ↔
      ∀ k : Fin 7,
        ((L5 (fun i => ((decodeX 5 52 w i % secpRnsModuli j : ℕ) : ℤ))
             (fun i => ((decodeC 5 52 w i % secpRnsModuli j : ℕ) : ℤ)) tp k : ℤ) :
          ZMod (secpRnsModuli j)) =
        ((((decodeQ 5 52 w k % secpRnsModuli j : ℕ) : ℤ) - (24 : ℤ) * p_secp_int) * p_secp_int :
          ZMod (secpRnsModuli j)) := by
    intro j
    rw [rnsProg5_eval tp (secpRnsModuli_pos j)
      (fun i => ((decodeX 5 52 w i % secpRnsModuli j : ℕ) : ℤ))
      (fun i => ((decodeC 5 52 w i % secpRnsModuli j : ℕ) : ℤ))
      (fun k => ((decodeQ 5 52 w k % secpRnsModuli j : ℕ) : ℤ))
      (initRnsEnv 5 52 (secpRnsModuli j) w)
      (fun i => by rw [initRnsEnv_x, Int.cast_natCast])
      (fun i => by rw [initRnsEnv_c, Int.cast_natCast])
      (fun k => by rw [initRnsEnv_q, Int.cast_natCast])]
    exact ⟨fun h k => (h k).symm, fun h k => (h k).symm⟩
  exact ⟨fun h j => (hmod j).mp (h j), fun h j => (hmod j).mpr (h j)⟩

lemma qrrCheckDAG_7_checksHold (tp : TargetPowers p_secp) (w : Fin (qrrWitnessBits 7 37) → Bool) :
    (qrrCheckDAG_7 tp).checksHold w = true ↔
      StrictOrdered 37 (decodeX 7 37 w) ∧
      (∀ i : Fin 7, decodeC 7 37 w i < p_secp) ∧
      (∀ k : Fin 9, decodeQ 7 37 w k < 2 * 23 * p_secp) ∧
      (∀ (j : Fin 9) (k : Fin 9),
        ((L7 (fun i => ((decodeX 7 37 w i % secpRnsModuli j : ℕ) : ℤ))
             (fun i => ((decodeC 7 37 w i % secpRnsModuli j : ℕ) : ℤ)) tp k : ℤ) :
          ZMod (secpRnsModuli j)) =
        ((((decodeQ 7 37 w k % secpRnsModuli j : ℕ) : ℤ) - (23 : ℤ) * p_secp_int) * p_secp_int :
          ZMod (secpRnsModuli j))) := by
  unfold qrrCheckDAG_7
  rw [mkQRRCheckDAG_checksHold _ _ _ _ _ (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hmod : ∀ j : Fin 9,
      (evalRnsEnv (secpRnsModuli j) 23 (initRnsEnv 7 37 (secpRnsModuli j) w)
        (rnsProg7 tp (secpRnsModuli j))).1 ↔
      ∀ k : Fin 9,
        ((L7 (fun i => ((decodeX 7 37 w i % secpRnsModuli j : ℕ) : ℤ))
             (fun i => ((decodeC 7 37 w i % secpRnsModuli j : ℕ) : ℤ)) tp k : ℤ) :
          ZMod (secpRnsModuli j)) =
        ((((decodeQ 7 37 w k % secpRnsModuli j : ℕ) : ℤ) - (23 : ℤ) * p_secp_int) * p_secp_int :
          ZMod (secpRnsModuli j)) := by
    intro j
    refine (rnsProg7_eval tp (secpRnsModuli_pos j)
      (fun i => ((decodeX 7 37 w i % secpRnsModuli j : ℕ) : ℤ))
      (fun i => ((decodeC 7 37 w i % secpRnsModuli j : ℕ) : ℤ))
      (fun k => ((decodeQ 7 37 w k % secpRnsModuli j : ℕ) : ℤ))
      (initRnsEnv 7 37 (secpRnsModuli j) w)
      (fun i => by rw [initRnsEnv_x, Int.cast_natCast])
      (fun i => by rw [initRnsEnv_c, Int.cast_natCast])
      (fun k => by rw [initRnsEnv_q, Int.cast_natCast])).trans
      ⟨fun h k => (h k).symm, fun h k => (h k).symm⟩
  exact ⟨fun h j => (hmod j).mp (h j), fun h j => (hmod j).mpr (h j)⟩

attribute [irreducible] qrrCheckDAG_3 qrrCheckDAG_5 qrrCheckDAG_7

/-- Concrete ordinary single-coset degree-`3` QRR-RNS Bipartite Tensor Networks for secp256k1 (`m = 3, 5, 7`). -/
def qrrDeg3BTN_3 (tp : TargetPowers p_secp) : BipartiteBTN := (qrrCheckDAG_3 tp).toDegree3BTN
def qrrDeg3BTN_5 (tp : TargetPowers p_secp) : BipartiteBTN := (qrrCheckDAG_5 tp).toDegree3BTN
def qrrDeg3BTN_7 (tp : TargetPowers p_secp) : BipartiteBTN := (qrrCheckDAG_7 tp).toDegree3BTN

theorem qrrDeg3BTN_3_maxDegree (tp : TargetPowers p_secp) : (qrrDeg3BTN_3 tp).maxDegree ≤ 3 :=
  toDegree3BTN_maxDegree (qrrCheckDAG_3 tp)

theorem qrrDeg3BTN_5_maxDegree (tp : TargetPowers p_secp) : (qrrDeg3BTN_5 tp).maxDegree ≤ 3 :=
  toDegree3BTN_maxDegree (qrrCheckDAG_5 tp)

theorem qrrDeg3BTN_7_maxDegree (tp : TargetPowers p_secp) : (qrrDeg3BTN_7 tp).maxDegree ≤ 3 :=
  toDegree3BTN_maxDegree (qrrCheckDAG_7 tp)

theorem qrrDeg3BTN_3_table_le_8 (tp : TargetPowers p_secp) : 2 ^ (qrrDeg3BTN_3 tp).maxDegree ≤ 8 :=
  toDegree3BTN_table_le_8 (qrrCheckDAG_3 tp)

theorem qrrDeg3BTN_5_table_le_8 (tp : TargetPowers p_secp) : 2 ^ (qrrDeg3BTN_5 tp).maxDegree ≤ 8 :=
  toDegree3BTN_table_le_8 (qrrCheckDAG_5 tp)

theorem qrrDeg3BTN_7_table_le_8 (tp : TargetPowers p_secp) : 2 ^ (qrrDeg3BTN_7 tp).maxDegree ≤ 8 :=
  toDegree3BTN_table_le_8 (qrrCheckDAG_7 tp)

theorem qrrDeg3BTN_3_edgeCount (tp : TargetPowers p_secp) : (qrrDeg3BTN_3 tp).edgeCount = 45912027 := by
  unfold qrrDeg3BTN_3
  rw [toDegree3BTN_edgeCount, qrrCheckDAG_3_nGates, qrrCheckDAG_3_nChecks]
  norm_num [qrrWitnessBits]

theorem qrrDeg3BTN_5_edgeCount (tp : TargetPowers p_secp) : (qrrDeg3BTN_5 tp).edgeCount = 86360999 := by
  unfold qrrDeg3BTN_5
  rw [toDegree3BTN_edgeCount, qrrCheckDAG_5_nGates, qrrCheckDAG_5_nChecks]
  norm_num [qrrWitnessBits]

theorem qrrDeg3BTN_7_edgeCount (tp : TargetPowers p_secp) : (qrrDeg3BTN_7 tp).edgeCount = 140178155 := by
  unfold qrrDeg3BTN_7
  rw [toDegree3BTN_edgeCount, qrrCheckDAG_7_nGates, qrrCheckDAG_7_nChecks]
  norm_num [qrrWitnessBits]

theorem qrrDeg3BTN_3_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 86 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrDeg3BTN_3 tp).Z =
      Nat.card {xy : (Fin 3 → ℕ) × (Fin 3 → ZMod p_secp) //
        StrictOrdered 86 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 3, Point.mk (hy i)) = Point.mk hR} := by
  unfold qrrDeg3BTN_3
  rw [checkedDAG_Z_eq_mkQRRBitExposedBTN_Z 3 86 12 (by norm_num) (fun x c => L3 x c tp)
    (qrrCheckDAG_3 tp) (qrrCheckDAG_3_checksHold tp)]
  exact qrrBitExposed_3_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

theorem qrrDeg3BTN_5_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 52 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrDeg3BTN_5 tp).Z =
      Nat.card {xy : (Fin 5 → ℕ) × (Fin 5 → ZMod p_secp) //
        StrictOrdered 52 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 5, Point.mk (hy i)) = Point.mk hR} := by
  unfold qrrDeg3BTN_5
  rw [checkedDAG_Z_eq_mkQRRBitExposedBTN_Z 5 52 24 (by norm_num) (fun x c => L5 x c tp)
    (qrrCheckDAG_5 tp) (qrrCheckDAG_5_checksHold tp)]
  exact qrrBitExposed_5_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

theorem qrrDeg3BTN_7_Z_eq_card_relations
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 37 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrDeg3BTN_7 tp).Z =
      Nat.card {xy : (Fin 7 → ℕ) × (Fin 7 → ZMod p_secp) //
        StrictOrdered 37 xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin 7, Point.mk (hy i)) = Point.mk hR} := by
  unfold qrrDeg3BTN_7
  rw [checkedDAG_Z_eq_mkQRRBitExposedBTN_Z 7 37 23 (by norm_num) (fun x c => L7 x c tp)
    (qrrCheckDAG_7 tp) (qrrCheckDAG_7_checksHold tp)]
  exact qrrBitExposed_7_Z_eq_card_relations tp hval hxR_b hyR_b hR hxR

/-- Secp256k1 square-root exponent `(p + 1) / 4 = 2^254 - 2^30 - 244`. -/
theorem secp_sqrt_exp_eq : (p_secp + 1) / 4 = 2 ^ 254 - 2 ^ 30 - 244 := by
  norm_num [p_secp]

theorem schoolbook256Gates_eq : (mulDAG 256 256).nGates = 393216 := by
  simp [mulDAG_nGates]

def karatsuba2_256LowerBound : ℕ := 9 * (mulDAG 64 64).nGates

lemma karatsuba2_256LowerBound_eq : karatsuba2_256LowerBound = 221184 := by
  simp [karatsuba2_256LowerBound, mulDAG_nGates]

/-- Reference functional elliptic-curve `F_p`-multiplication cost model:
`255` muls per square-root recovery (`(p+1)/4` has 253 squarings + `x^3` = `255` muls in the
standard square-and-multiply model, omitting addition-chain optimizations), `12*(m-1)` for
Jacobian additions, plus `2` final check muls. Defined as an explicit arithmetic cost model for
numerical comparison, not a lower bound over all possible EC circuits. -/
def functionalEcFpMuls (m : ℕ) : ℕ := 255 * m + 12 * (m - 1) + 2

/-- Reference relational Jacobian elliptic-curve `F_p`-multiplication cost model when `y_i`
are witnessed: `3*m` curve-equation checks + `12*(m-1)` Jacobian additions + `2` final check muls. -/
def relationalEcFpMuls (m : ℕ) : ℕ := 3 * m + 12 * (m - 1) + 2

/-- Machine-checked numerical gate-count comparisons of the ordinary single-coset degree-`3`
QRR-RNS circuits (`qrrCheckDAG_{3,5,7}`) against the specified functional and relational EC
arithmetic cost formulas (`mulDAG 256 256` schoolbook and 9-product `karatsuba2_256LowerBound`).
Proved via `simp` and `norm_num` against these defined models; does not establish a general
Boolean circuit lower bound over arbitrary elliptic-curve circuits. -/
theorem qrr_vs_functional_ec_gate_reduction (tp : TargetPowers p_secp) :
    47 * (qrrCheckDAG_3 tp).nGates < functionalEcFpMuls 3 * (mulDAG 256 256).nGates ∧
    42 * (qrrCheckDAG_5 tp).nGates < functionalEcFpMuls 5 * (mulDAG 256 256).nGates ∧
    36 * (qrrCheckDAG_7 tp).nGates < functionalEcFpMuls 7 * (mulDAG 256 256).nGates ∧
    26 * (qrrCheckDAG_3 tp).nGates < functionalEcFpMuls 3 * karatsuba2_256LowerBound ∧
    23 * (qrrCheckDAG_5 tp).nGates < functionalEcFpMuls 5 * karatsuba2_256LowerBound ∧
    20 * (qrrCheckDAG_7 tp).nGates < functionalEcFpMuls 7 * karatsuba2_256LowerBound ∧
    (qrrCheckDAG_3 tp).nGates < relationalEcFpMuls 3 * (mulDAG 256 256).nGates ∧
    (qrrCheckDAG_5 tp).nGates < relationalEcFpMuls 5 * (mulDAG 256 256).nGates ∧
    (qrrCheckDAG_7 tp).nGates < relationalEcFpMuls 7 * (mulDAG 256 256).nGates := by
  simp only [qrrCheckDAG_3_nGates, qrrCheckDAG_5_nGates, qrrCheckDAG_7_nGates,
    functionalEcFpMuls, relationalEcFpMuls, mulDAG_nGates, karatsuba2_256LowerBound_eq]
  norm_num

end Secp256k1Deg3BTN

end QRR

