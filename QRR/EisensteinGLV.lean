import QRR.GLV
import QRR.BTNPareto
import Mathlib.Data.Nat.Choose.Basic

/-!
# Pillar 1: 3^m-Fold Mixed-Coset Cyclotomic / Eisenstein QRR-RNS Compression

Whereas rotating only the target `R` (`QRR/GLV.lean`) restricts all `m` factor-base points to
share the same GLV coset `F_k` (`3x` density), allowing *independent* per-summand coset
selectors `k_i ∈ Fin 3` unlocks all `3^m ∈ {27, 243, 2187}` coset combinations (and `6^m`
signed-point combinations) over `F_0 ⊔ F_1 ⊔ F_2`.

Naively substituting 256-bit representatives `(β^{k_i} x_i) mod p` into the integer system `L`
causes `e_m` and `x_R * e_m` to blow up to `> 2^{254 m}` (`> 2^{1778}` at `m = 7`), overflowing
the 9-prime 576-bit RNS dynamic range.

This module resolves the blow-up using positive-cone 3-cyclotomic lifting over `ℤ[C_3]`:
1. **`Cyclo3` and `Eisenstein` rings** (`sum3Hom`, `toEisHom`, `evalCyclo3Hom`, and the
   3-multiplication `eisenstein_mul_karatsuba` identity).
2. **Cyclotomic symmetric splitting** (`esym{3,5,7}_cyclo_nonneg_and_sum`): every `e_j(x_cyc)`
   decomposes into three non-negative integer parts `S_{j,0} + S_{j,1} + S_{j,2} = e_j(x)`.
3. **Eisenstein target-power pre-reduction** (`L3_eis`, `L5_eis`, `L7_eis`): preserves
   `coeff_equiv_eis_m{3,5,7}` while compressing integer bounds to `< 12 p^2` (`m=3,r=86`),
   `< 8 p^2` (`m=3,r=85`), `< 24 p^2` (`m=5,r=52`), `< 15 p^2` (`m=5,r=51`), and `< 23 p^2`
   (`m=7,r=37`)—fitting in the **exact same 9-prime 64-bit RNS basis**.
4. **`3^m`-fold combinatorial candidate-tuple threshold proofs** (`mixed_density_m3_85`, `mixed_density_m5_51`,
   `mixed_density_m7_37`) and exact `#P` word-level mixed-coset BTNs (`mkQRRMixedGLVBTN`) with
   `+20m` extra edges (kept distinct from ordinary degree-3 compilation in `QRR/GateBTN.lean`).
-/

namespace QRR

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-! ## 1. Positive-Cone 3-Cyclotomic Ring & Eisenstein Karatsuba Bridge -/

section CycloAndEisenstein

/-- Elements `c0 + c1 * ω + c2 * ω^2` of the 3-cyclotomic group ring `R[C_3] = R[ω]/(ω^3 - 1)`. -/
@[ext]
structure Cyclo3 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  deriving DecidableEq

/-- Elements `re + im * ω` of the Eisenstein ring `R[ω]/(ω^2 + ω + 1)`. -/
@[ext]
structure Eisenstein (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

section Instances
variable {R : Type*} [CommRing R]

instance : Zero (Cyclo3 R) := ⟨⟨0, 0, 0⟩⟩
instance : One (Cyclo3 R) := ⟨⟨1, 0, 0⟩⟩
instance : Add (Cyclo3 R) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg (Cyclo3 R) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub (Cyclo3 R) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Mul (Cyclo3 R) :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1,
     a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c2,
     a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩
instance : NatCast (Cyclo3 R) := ⟨fun n => ⟨(n : R), 0, 0⟩⟩
instance : IntCast (Cyclo3 R) := ⟨fun z => ⟨(z : R), 0, 0⟩⟩

@[simp] lemma cyclo3_zero_c0 : (0 : Cyclo3 R).c0 = 0 := rfl
@[simp] lemma cyclo3_zero_c1 : (0 : Cyclo3 R).c1 = 0 := rfl
@[simp] lemma cyclo3_zero_c2 : (0 : Cyclo3 R).c2 = 0 := rfl
@[simp] lemma cyclo3_one_c0 : (1 : Cyclo3 R).c0 = 1 := rfl
@[simp] lemma cyclo3_one_c1 : (1 : Cyclo3 R).c1 = 0 := rfl
@[simp] lemma cyclo3_one_c2 : (1 : Cyclo3 R).c2 = 0 := rfl
@[simp] lemma cyclo3_add_c0 (a b : Cyclo3 R) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma cyclo3_add_c1 (a b : Cyclo3 R) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma cyclo3_add_c2 (a b : Cyclo3 R) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma cyclo3_neg_c0 (a : Cyclo3 R) : (-a).c0 = -a.c0 := rfl
@[simp] lemma cyclo3_neg_c1 (a : Cyclo3 R) : (-a).c1 = -a.c1 := rfl
@[simp] lemma cyclo3_neg_c2 (a : Cyclo3 R) : (-a).c2 = -a.c2 := rfl
@[simp] lemma cyclo3_sub_c0 (a b : Cyclo3 R) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma cyclo3_sub_c1 (a b : Cyclo3 R) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma cyclo3_sub_c2 (a b : Cyclo3 R) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma cyclo3_mul_c0 (a b : Cyclo3 R) : (a * b).c0 = a.c0 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 := rfl
@[simp] lemma cyclo3_mul_c1 (a b : Cyclo3 R) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c2 := rfl
@[simp] lemma cyclo3_mul_c2 (a b : Cyclo3 R) : (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma cyclo3_natCast_c0 (n : ℕ) : ((n : Cyclo3 R)).c0 = (n : R) := rfl
@[simp] lemma cyclo3_natCast_c1 (n : ℕ) : ((n : Cyclo3 R)).c1 = 0 := rfl
@[simp] lemma cyclo3_natCast_c2 (n : ℕ) : ((n : Cyclo3 R)).c2 = 0 := rfl
@[simp] lemma cyclo3_intCast_c0 (z : ℤ) : ((z : Cyclo3 R)).c0 = (z : R) := rfl
@[simp] lemma cyclo3_intCast_c1 (z : ℤ) : ((z : Cyclo3 R)).c1 = 0 := rfl
@[simp] lemma cyclo3_intCast_c2 (z : ℤ) : ((z : Cyclo3 R)).c2 = 0 := rfl

instance : CommRing (Cyclo3 R) where
  add_assoc := fun a b c => by ext <;> simp <;> ring
  zero_add := fun a => by ext <;> simp
  add_zero := fun a => by ext <;> simp
  nsmul := nsmulRec
  nsmul_zero := fun a => rfl
  nsmul_succ := fun n a => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun a => rfl
  zsmul_succ' := fun n a => rfl
  zsmul_neg' := fun n a => rfl
  neg_add_cancel := fun a => by ext <;> simp
  add_comm := fun a b => by ext <;> simp <;> ring
  left_distrib := fun a b c => by ext <;> simp <;> ring
  right_distrib := fun a b c => by ext <;> simp <;> ring
  zero_mul := fun a => by ext <;> simp
  mul_zero := fun a => by ext <;> simp
  mul_assoc := fun a b c => by ext <;> simp <;> ring
  one_mul := fun a => by ext <;> simp
  mul_one := fun a => by ext <;> simp
  npow := npowRec
  npow_zero := fun a => rfl
  npow_succ := fun n a => rfl
  sub_eq_add_neg := fun a b => by ext <;> simp [sub_eq_add_neg]
  natCast_zero := by ext <;> simp
  natCast_succ := fun n => by ext <;> simp
  intCast_ofNat := fun n => by ext <;> simp
  intCast_negSucc := fun n => by ext <;> simp [Int.negSucc_eq]
  mul_comm := fun a b => by ext <;> simp <;> ring

instance : Zero (Eisenstein R) := ⟨⟨0, 0⟩⟩
instance : One (Eisenstein R) := ⟨⟨1, 0⟩⟩
instance : Add (Eisenstein R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (Eisenstein R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (Eisenstein R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (Eisenstein R) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩⟩
instance : NatCast (Eisenstein R) := ⟨fun n => ⟨(n : R), 0⟩⟩
instance : IntCast (Eisenstein R) := ⟨fun z => ⟨(z : R), 0⟩⟩

@[simp] lemma eis_zero_re : (0 : Eisenstein R).re = 0 := rfl
@[simp] lemma eis_zero_im : (0 : Eisenstein R).im = 0 := rfl
@[simp] lemma eis_one_re : (1 : Eisenstein R).re = 1 := rfl
@[simp] lemma eis_one_im : (1 : Eisenstein R).im = 0 := rfl
@[simp] lemma eis_add_re (a b : Eisenstein R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma eis_add_im (a b : Eisenstein R) : (a + b).im = a.im + b.im := rfl
@[simp] lemma eis_neg_re (a : Eisenstein R) : (-a).re = -a.re := rfl
@[simp] lemma eis_neg_im (a : Eisenstein R) : (-a).im = -a.im := rfl
@[simp] lemma eis_sub_re (a b : Eisenstein R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma eis_sub_im (a b : Eisenstein R) : (a - b).im = a.im - b.im := rfl
@[simp] lemma eis_mul_re (a b : Eisenstein R) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma eis_mul_im (a b : Eisenstein R) : (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl
@[simp] lemma eis_natCast_re (n : ℕ) : ((n : Eisenstein R)).re = (n : R) := rfl
@[simp] lemma eis_natCast_im (n : ℕ) : ((n : Eisenstein R)).im = 0 := rfl
@[simp] lemma eis_intCast_re (z : ℤ) : ((z : Eisenstein R)).re = (z : R) := rfl
@[simp] lemma eis_intCast_im (z : ℤ) : ((z : Eisenstein R)).im = 0 := rfl

instance : CommRing (Eisenstein R) where
  add_assoc := fun a b c => by ext <;> simp <;> ring
  zero_add := fun a => by ext <;> simp
  add_zero := fun a => by ext <;> simp
  nsmul := nsmulRec
  nsmul_zero := fun a => rfl
  nsmul_succ := fun n a => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun a => rfl
  zsmul_succ' := fun n a => rfl
  zsmul_neg' := fun n a => rfl
  neg_add_cancel := fun a => by ext <;> simp
  add_comm := fun a b => by ext <;> simp <;> ring
  left_distrib := fun a b c => by ext <;> simp <;> ring
  right_distrib := fun a b c => by ext <;> simp <;> ring
  zero_mul := fun a => by ext <;> simp
  mul_zero := fun a => by ext <;> simp
  mul_assoc := fun a b c => by ext <;> simp <;> ring
  one_mul := fun a => by ext <;> simp
  mul_one := fun a => by ext <;> simp
  npow := npowRec
  npow_zero := fun a => rfl
  npow_succ := fun n a => rfl
  sub_eq_add_neg := fun a b => by ext <;> simp [sub_eq_add_neg]
  natCast_zero := by ext <;> simp
  natCast_succ := fun n => by ext <;> simp
  intCast_ofNat := fun n => by ext <;> simp
  intCast_negSucc := fun n => by ext <;> simp [Int.negSucc_eq]
  mul_comm := fun a b => by ext <;> simp <;> ring

/-- 3-multiplication Karatsuba identity in the Eisenstein ring `R[ω]/(ω^2 + ω + 1)`. -/
theorem eisenstein_mul_karatsuba (a b : Eisenstein R) :
    let p0 := a.re * b.re
    let p1 := a.im * b.im
    let p2 := (a.re + a.im) * (b.re + b.im)
    a * b = ⟨p0 - p1, p2 - p0 - 2 * p1⟩ := by
  ext
  · simp; try ring
  · simp; try ring

end Instances

/-- Augmentation homomorphism `Cyclo3 R →+* R` sending `ω ↦ 1`. -/
def sum3Hom (R : Type*) [CommRing R] : Cyclo3 R →+* R where
  toFun c := c.c0 + c.c1 + c.c2
  map_one' := by simp
  map_mul' a b := by simp; ring
  map_zero' := by simp
  map_add' a b := by simp; ring

/-- Quotient homomorphism `Cyclo3 R →+* Eisenstein R` reducing modulo `ω^2 + ω + 1`. -/
def toEisHom (R : Type*) [CommRing R] : Cyclo3 R →+* Eisenstein R where
  toFun c := ⟨c.c0 - c.c2, c.c1 - c.c2⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp <;> ring

/-- Specialization homomorphism `Cyclo3 R →+* S` evaluating `ω` at any cube root `ω^3 = 1`. -/
def evalCyclo3Hom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : S) (hω3 : ω ^ 3 = 1) : Cyclo3 R →+* S where
  toFun c := f c.c0 + f c.c1 * ω + f c.c2 * ω ^ 2
  map_one' := by simp
  map_mul' a b := by
    simp only [cyclo3_mul_c0, cyclo3_mul_c1, cyclo3_mul_c2, map_add, map_mul]
    have h4 : ω ^ 4 = ω := by
      calc ω ^ 4 = ω ^ 3 * ω := by ring
        _ = ω := by rw [hω3, one_mul]
    calc
      (f a.c0 * f b.c0 + f a.c1 * f b.c2 + f a.c2 * f b.c1) +
        (f a.c0 * f b.c1 + f a.c1 * f b.c0 + f a.c2 * f b.c2) * ω +
        (f a.c0 * f b.c2 + f a.c1 * f b.c1 + f a.c2 * f b.c0) * ω ^ 2 =
        (f a.c0 + f a.c1 * ω + f a.c2 * ω ^ 2) * (f b.c0 + f b.c1 * ω + f b.c2 * ω ^ 2) -
          (f a.c1 * f b.c2 + f a.c2 * f b.c1) * (ω ^ 3 - 1) -
          (f a.c2 * f b.c2) * (ω ^ 4 - ω) := by ring
      _ = (f a.c0 + f a.c1 * ω + f a.c2 * ω ^ 2) * (f b.c0 + f b.c1 * ω + f b.c2 * ω ^ 2) := by
          rw [hω3, h4, sub_self, sub_self, mul_zero, mul_zero, sub_zero, sub_zero]
  map_zero' := by simp
  map_add' a b := by simp only [cyclo3_add_c0, cyclo3_add_c1, cyclo3_add_c2, map_add]; ring

/-- Basis units `1, ω, ω^2` in `Cyclo3 R`. -/
def cycloUnit {R : Type*} [Zero R] [One R] : Fin 3 → Cyclo3 R
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | 2 => ⟨0, 0, 1⟩

lemma cycloUnit_sum3 {R : Type*} [CommRing R] (k : Fin 3) :
    sum3Hom R (cycloUnit k) = 1 := by
  fin_cases k <;> simp [sum3Hom, cycloUnit]

lemma cycloUnit_eval {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : S) (hω3 : ω ^ 3 = 1) (k : Fin 3) :
    evalCyclo3Hom f ω hω3 (cycloUnit k) = ω ^ k.1 := by
  fin_cases k <;> simp [evalCyclo3Hom, cycloUnit]

/-- Lift abscissa `x i` with coset selector `ksel i ∈ Fin 3` to `Cyclo3 R`. -/
def xCyc {m : ℕ} {R : Type*} [CommRing R] (ksel : Fin m → Fin 3) (x : Fin m → R) :
    Fin m → Cyclo3 R :=
  fun i => cycloUnit (ksel i) * ⟨x i, 0, 0⟩

lemma xCyc_sum3 {m : ℕ} {R : Type*} [CommRing R] (ksel : Fin m → Fin 3) (x : Fin m → R) (i : Fin m) :
    sum3Hom R (xCyc ksel x i) = x i := by
  unfold xCyc
  rw [map_mul, cycloUnit_sum3, one_mul]
  simp [sum3Hom]

lemma xCyc_eval {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : S) (hω3 : ω ^ 3 = 1) (ksel : Fin m → Fin 3) (x : Fin m → R) (i : Fin m) :
    evalCyclo3Hom f ω hω3 (xCyc ksel x i) = f (x i) * ω ^ (ksel i).1 := by
  unfold xCyc
  rw [map_mul, cycloUnit_eval]
  simp [evalCyclo3Hom, mul_comm]

/-- Positive cone predicate on `Cyclo3 ℤ` (`c0, c1, c2 ≥ 0`). -/
def Cyclo3.Nonneg (c : Cyclo3 ℤ) : Prop :=
  0 ≤ c.c0 ∧ 0 ≤ c.c1 ∧ 0 ≤ c.c2

lemma cyclo3_nonneg_zero : (0 : Cyclo3 ℤ).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩

lemma cyclo3_nonneg_unit {k : Fin 3} : (cycloUnit k : Cyclo3 ℤ).Nonneg := by
  fin_cases k <;> simp [Cyclo3.Nonneg, cycloUnit]

lemma cyclo3_nonneg_add {a b : Cyclo3 ℤ} (ha : a.Nonneg) (hb : b.Nonneg) : (a + b).Nonneg :=
  ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2.1 hb.2.1, add_nonneg ha.2.2 hb.2.2⟩

lemma cyclo3_nonneg_mul {a b : Cyclo3 ℤ} (ha : a.Nonneg) (hb : b.Nonneg) : (a * b).Nonneg := by
  refine ⟨?_, ?_, ?_⟩
  · exact add_nonneg (add_nonneg (mul_nonneg ha.1 hb.1) (mul_nonneg ha.2.1 hb.2.2))
      (mul_nonneg ha.2.2 hb.2.1)
  · exact add_nonneg (add_nonneg (mul_nonneg ha.1 hb.2.1) (mul_nonneg ha.2.1 hb.1))
      (mul_nonneg ha.2.2 hb.2.2)
  · exact add_nonneg (add_nonneg (mul_nonneg ha.1 hb.2.2) (mul_nonneg ha.2.1 hb.2.1))
      (mul_nonneg ha.2.2 hb.1)

lemma xCyc_nonneg {m : ℕ} (ksel : Fin m → Fin 3) (x : Fin m → ℤ) (hx : ∀ i, 0 ≤ x i) (i : Fin m) :
    (xCyc ksel x i).Nonneg :=
  cyclo3_nonneg_mul cyclo3_nonneg_unit ⟨hx i, le_rfl, le_rfl⟩

lemma esym3_cyclo_nonneg_and_sum (ksel : Fin 3 → Fin 3) (x : Fin 3 → ℤ) (hx : ∀ i, 0 ≤ x i) :
    let xc := xCyc ksel x
    ((esym3_1 xc).Nonneg ∧ sum3Hom ℤ (esym3_1 xc) = esym3_1 x) ∧
    ((esym3_2 xc).Nonneg ∧ sum3Hom ℤ (esym3_2 xc) = esym3_2 x) ∧
    ((esym3_3 xc).Nonneg ∧ sum3Hom ℤ (esym3_3 xc) = esym3_3 x) := by
  have h := xCyc_nonneg ksel x hx
  have hs := xCyc_sum3 ksel x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact cyclo3_nonneg_add (cyclo3_nonneg_add (h 0) (h 1)) (h 2)
  · rw [map_esym3_1]; simp_rw [hs]
  · exact cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_mul (h 0) (h 1))
      (cyclo3_nonneg_mul (h 0) (h 2))) (cyclo3_nonneg_mul (h 1) (h 2))
  · rw [map_esym3_2]; simp_rw [hs]
  · exact cyclo3_nonneg_mul (cyclo3_nonneg_mul (h 0) (h 1)) (h 2)
  · rw [map_esym3_3]; simp_rw [hs]

private lemma esym5_nonneg_of {xc : Fin 5 → Cyclo3 ℤ} (h : ∀ i, (xc i).Nonneg) :
    (esym5_1 xc).Nonneg ∧ (esym5_2 xc).Nonneg ∧ (esym5_3 xc).Nonneg ∧
    (esym5_4 xc).Nonneg ∧ (esym5_5 xc).Nonneg := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold esym5_1; repeat (first | apply cyclo3_nonneg_add | apply cyclo3_nonneg_mul | exact h _)
  · unfold esym5_2; repeat (first | apply cyclo3_nonneg_add | apply cyclo3_nonneg_mul | exact h _)
  · unfold esym5_3; repeat (first | apply cyclo3_nonneg_add | apply cyclo3_nonneg_mul | exact h _)
  · unfold esym5_4; repeat (first | apply cyclo3_nonneg_add | apply cyclo3_nonneg_mul | exact h _)
  · unfold esym5_5; repeat (first | apply cyclo3_nonneg_add | apply cyclo3_nonneg_mul | exact h _)

lemma esym5_cyclo_nonneg_and_sum (ksel : Fin 5 → Fin 3) (x : Fin 5 → ℤ) (hx : ∀ i, 0 ≤ x i) :
    let xc := xCyc ksel x
    ((esym5_1 xc).Nonneg ∧ sum3Hom ℤ (esym5_1 xc) = esym5_1 x) ∧
    ((esym5_2 xc).Nonneg ∧ sum3Hom ℤ (esym5_2 xc) = esym5_2 x) ∧
    ((esym5_3 xc).Nonneg ∧ sum3Hom ℤ (esym5_3 xc) = esym5_3 x) ∧
    ((esym5_4 xc).Nonneg ∧ sum3Hom ℤ (esym5_4 xc) = esym5_4 x) ∧
    ((esym5_5 xc).Nonneg ∧ sum3Hom ℤ (esym5_5 xc) = esym5_5 x) := by
  have hn := esym5_nonneg_of (xCyc_nonneg ksel x hx)
  have hs := xCyc_sum3 ksel x
  exact ⟨⟨hn.1, by rw [map_esym5_1]; simp_rw [hs]⟩,
    ⟨hn.2.1, by rw [map_esym5_2]; simp_rw [hs]⟩,
    ⟨hn.2.2.1, by rw [map_esym5_3]; simp_rw [hs]⟩,
    ⟨hn.2.2.2.1, by rw [map_esym5_4]; simp_rw [hs]⟩,
    ⟨hn.2.2.2.2, by rw [map_esym5_5]; simp_rw [hs]⟩⟩

private lemma esym7_nonneg_of {xc : Fin 7 → Cyclo3 ℤ} (h : ∀ i, (xc i).Nonneg) :
    (esym7_1 xc).Nonneg ∧ (esym7_2 xc).Nonneg ∧ (esym7_3 xc).Nonneg ∧
    (esym7_4 xc).Nonneg ∧ (esym7_5 xc).Nonneg ∧ (esym7_6 xc).Nonneg ∧
    (esym7_7 xc).Nonneg := by
  have hp1 : (xc 0 + xc 1 + xc 2).Nonneg :=
    cyclo3_nonneg_add (cyclo3_nonneg_add (h 0) (h 1)) (h 2)
  have hp2 : (xc 0 * xc 1 + xc 0 * xc 2 + xc 1 * xc 2).Nonneg :=
    cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_mul (h 0) (h 1))
      (cyclo3_nonneg_mul (h 0) (h 2))) (cyclo3_nonneg_mul (h 1) (h 2))
  have hp3 : (xc 0 * xc 1 * xc 2).Nonneg :=
    cyclo3_nonneg_mul (cyclo3_nonneg_mul (h 0) (h 1)) (h 2)
  have hq1 : (xc 3 + xc 4 + xc 5 + xc 6).Nonneg :=
    cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_add (h 3) (h 4)) (h 5)) (h 6)
  have hq2 : (xc 3 * xc 4 + xc 3 * xc 5 + xc 3 * xc 6 + xc 4 * xc 5 +
      xc 4 * xc 6 + xc 5 * xc 6).Nonneg :=
    cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_add
      (cyclo3_nonneg_mul (h 3) (h 4)) (cyclo3_nonneg_mul (h 3) (h 5)))
      (cyclo3_nonneg_mul (h 3) (h 6))) (cyclo3_nonneg_mul (h 4) (h 5)))
      (cyclo3_nonneg_mul (h 4) (h 6))) (cyclo3_nonneg_mul (h 5) (h 6))
  have hq3 : (xc 3 * xc 4 * xc 5 + xc 3 * xc 4 * xc 6 + xc 3 * xc 5 * xc 6 +
      xc 4 * xc 5 * xc 6).Nonneg :=
    cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_add
      (cyclo3_nonneg_mul (cyclo3_nonneg_mul (h 3) (h 4)) (h 5))
      (cyclo3_nonneg_mul (cyclo3_nonneg_mul (h 3) (h 4)) (h 6)))
      (cyclo3_nonneg_mul (cyclo3_nonneg_mul (h 3) (h 5)) (h 6)))
      (cyclo3_nonneg_mul (cyclo3_nonneg_mul (h 4) (h 5)) (h 6))
  have hq4 : (xc 3 * xc 4 * xc 5 * xc 6).Nonneg :=
    cyclo3_nonneg_mul (cyclo3_nonneg_mul (cyclo3_nonneg_mul (h 3) (h 4)) (h 5)) (h 6)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold esym7_1
    repeat (first | apply cyclo3_nonneg_add | exact h _)
  · unfold esym7_2
    exact cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_mul hp1 hq1) hp2) hq2
  · unfold esym7_3
    exact cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_add
      (cyclo3_nonneg_mul hp2 hq1) (cyclo3_nonneg_mul hp1 hq2)) hp3) hq3
  · unfold esym7_4
    exact cyclo3_nonneg_add (cyclo3_nonneg_add (cyclo3_nonneg_add
      (cyclo3_nonneg_mul hp3 hq1) (cyclo3_nonneg_mul hp2 hq2)) (cyclo3_nonneg_mul hp1 hq3)) hq4
  · unfold esym7_5
    exact cyclo3_nonneg_add (cyclo3_nonneg_add
      (cyclo3_nonneg_mul hp3 hq2) (cyclo3_nonneg_mul hp2 hq3)) (cyclo3_nonneg_mul hp1 hq4)
  · unfold esym7_6
    exact cyclo3_nonneg_add (cyclo3_nonneg_mul hp3 hq3) (cyclo3_nonneg_mul hp2 hq4)
  · unfold esym7_7
    repeat (first | apply cyclo3_nonneg_mul | exact h _)

lemma esym7_cyclo_nonneg_and_sum (ksel : Fin 7 → Fin 3) (x : Fin 7 → ℤ) (hx : ∀ i, 0 ≤ x i) :
    let xc := xCyc ksel x
    ((esym7_1 xc).Nonneg ∧ sum3Hom ℤ (esym7_1 xc) = esym7_1 x) ∧
    ((esym7_2 xc).Nonneg ∧ sum3Hom ℤ (esym7_2 xc) = esym7_2 x) ∧
    ((esym7_3 xc).Nonneg ∧ sum3Hom ℤ (esym7_3 xc) = esym7_3 x) ∧
    ((esym7_4 xc).Nonneg ∧ sum3Hom ℤ (esym7_4 xc) = esym7_4 x) ∧
    ((esym7_5 xc).Nonneg ∧ sum3Hom ℤ (esym7_5 xc) = esym7_5 x) ∧
    ((esym7_6 xc).Nonneg ∧ sum3Hom ℤ (esym7_6 xc) = esym7_6 x) ∧
    ((esym7_7 xc).Nonneg ∧ sum3Hom ℤ (esym7_7 xc) = esym7_7 x) := by
  have hn := esym7_nonneg_of (xCyc_nonneg ksel x hx)
  have hs := xCyc_sum3 ksel x
  exact ⟨⟨hn.1, by rw [map_esym7_1]; simp_rw [hs]⟩,
    ⟨hn.2.1, by rw [map_esym7_2]; simp_rw [hs]⟩,
    ⟨hn.2.2.1, by rw [map_esym7_3]; simp_rw [hs]⟩,
    ⟨hn.2.2.2.1, by rw [map_esym7_4]; simp_rw [hs]⟩,
    ⟨hn.2.2.2.2.1, by rw [map_esym7_5]; simp_rw [hs]⟩,
    ⟨hn.2.2.2.2.2.1, by rw [map_esym7_6]; simp_rw [hs]⟩,
    ⟨hn.2.2.2.2.2.2, by rw [map_esym7_7]; simp_rw [hs]⟩⟩

end CycloAndEisenstein

/-! ## 2. Pre-Reduced Mixed-Coset Quadratic Integer Systems `L3_eis`, `L5_eis`, `L7_eis` -/

section EisensteinEquations

/-- Pre-reduced target powers plus pre-reduced GLV constants modulo `p`. -/
structure EisensteinTargetPowers (p : ℕ) extends TargetPowers p where
  beta1 : ℤ
  beta2 : ℤ
  xR_b1 : ℤ
  xR_b2 : ℤ

namespace EisensteinTargetPowers

/-- Construct valid pre-reduced target powers + GLV multipliers on `secp256k1`. -/
def ofSecpPoint (xR yR : ℤ) : EisensteinTargetPowers p_secp :=
  { toTargetPowers := TargetPowers.ofPoint p_secp xR yR
    beta1 := (beta_secp_nat : ℤ)
    beta2 := (beta_secp_sq_nat : ℤ)
    xR_b1 := (xR * (beta_secp_nat : ℤ)) % p_secp_int
    xR_b2 := (xR * (beta_secp_sq_nat : ℤ)) % p_secp_int }

/-- Validity predicate linking the pre-reduced integer constants to `[0, p)` and `ω ∈ ZMod p`. -/
def ValidOn {p : ℕ} (ω : ZMod p) (etp : EisensteinTargetPowers p) : Prop :=
  etp.toTargetPowers.Valid ∧
  (0 ≤ etp.beta1 ∧ etp.beta1 < p) ∧
  (0 ≤ etp.beta2 ∧ etp.beta2 < p) ∧
  (0 ≤ etp.xR_b1 ∧ etp.xR_b1 < p) ∧
  (0 ≤ etp.xR_b2 ∧ etp.xR_b2 < p) ∧
  (etp.beta1 : ZMod p) = ω ∧
  (etp.beta2 : ZMod p) = ω ^ 2 ∧
  (etp.xR_b1 : ZMod p) = (etp.xR : ZMod p) * ω ∧
  (etp.xR_b2 : ZMod p) = (etp.xR : ZMod p) * ω ^ 2

lemma ofSecpPoint_valid (xR yR : ℤ) :
    (ofSecpPoint xR yR).ValidOn beta_secp := by
  have hp : 0 < (p_secp : ℤ) := p_secp_int_pos
  have hb1_lt : (beta_secp_nat : ℤ) < p_secp := by exact_mod_cast beta_secp_lt
  have hb2_lt : (beta_secp_sq_nat : ℤ) < p_secp := by exact_mod_cast beta_secp_sq_nat_lt
  refine ⟨TargetPowers.ofPoint_valid p_secp xR yR,
    ⟨Int.natCast_nonneg _, hb1_lt⟩,
    ⟨Int.natCast_nonneg _, hb2_lt⟩,
    ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩,
    ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩, ?_, ?_, ?_, ?_⟩
  · simp [ofSecpPoint, beta_secp]
  · simp [ofSecpPoint, beta_secp_sq_eq]
  · dsimp [ofSecpPoint, TargetPowers.ofPoint, p_secp_int]
    rw [ZMod.intCast_mod]
    simp [beta_secp]
  · dsimp [ofSecpPoint, TargetPowers.ofPoint, p_secp_int]
    rw [ZMod.intCast_mod, beta_secp_sq_eq]
    simp

end EisensteinTargetPowers

/-- Pre-reduced integer evaluation of a 3-cyclotomic symmetric sum `s`. -/
def evalC3 {p : ℕ} (etp : EisensteinTargetPowers p) (s : Cyclo3 ℤ) : ℤ :=
  s.c0 + etp.beta1 * s.c1 + etp.beta2 * s.c2

/-- Pre-reduced integer evaluation of `xR * s`. -/
def evalC3_xR {p : ℕ} (etp : EisensteinTargetPowers p) (s : Cyclo3 ℤ) : ℤ :=
  etp.xR * s.c0 + etp.xR_b1 * s.c1 + etp.xR_b2 * s.c2

lemma evalC3_cast {p : ℕ} {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    {etp : EisensteinTargetPowers p} (hval : etp.ValidOn ω) (s : Cyclo3 ℤ) :
    ((evalC3 etp s : ℤ) : ZMod p) = evalCyclo3Hom (Int.castRingHom (ZMod p)) ω hω3 s := by
  rcases hval with ⟨_, _, _, _, _, hb1, hb2, _, _⟩
  unfold evalC3 evalCyclo3Hom
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eq_intCast,
    Int.cast_add, Int.cast_mul, hb1, hb2]
  ring

lemma evalC3_xR_cast {p : ℕ} {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    {etp : EisensteinTargetPowers p} (hval : etp.ValidOn ω) (s : Cyclo3 ℤ) :
    ((evalC3_xR etp s : ℤ) : ZMod p) =
      (etp.xR : ZMod p) * evalCyclo3Hom (Int.castRingHom (ZMod p)) ω hω3 s := by
  rcases hval with ⟨_, _, _, _, _, _, _, hx1, hx2⟩
  unfold evalC3_xR evalCyclo3Hom
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eq_intCast,
    Int.cast_add, Int.cast_mul, hx1, hx2]
  ring

lemma evalC3_bounds {p : ℕ} {ω : ZMod p} (hp2 : 2 ≤ (p : ℤ))
    {etp : EisensteinTargetPowers p} (hval : etp.ValidOn ω)
    {s : Cyclo3 ℤ} (hs : s.Nonneg) {B : ℤ} (hsum : sum3Hom ℤ s < B) :
    0 ≤ evalC3 etp s ∧ evalC3 etp s < (p : ℤ) * B := by
  rcases hval with ⟨_, ⟨hb1_0, hb1_u⟩, ⟨hb2_0, hb2_u⟩, _⟩
  rcases hs with ⟨hc0, hc1, hc2⟩
  unfold evalC3
  have hsum' : s.c0 + s.c1 + s.c2 ≤ B - 1 := by
    change s.c0 + s.c1 + s.c2 < B at hsum; omega
  constructor
  · exact add_nonneg (add_nonneg hc0 (mul_nonneg hb1_0 hc1)) (mul_nonneg hb2_0 hc2)
  · have h1 : s.c0 ≤ ((p : ℤ) - 1) * s.c0 := by nlinarith
    have h2 : etp.beta1 * s.c1 ≤ ((p : ℤ) - 1) * s.c1 := mul_le_mul_of_nonneg_right (by omega) hc1
    have h3 : etp.beta2 * s.c2 ≤ ((p : ℤ) - 1) * s.c2 := mul_le_mul_of_nonneg_right (by omega) hc2
    have h4 : ((p : ℤ) - 1) * (s.c0 + s.c1 + s.c2) ≤ ((p : ℤ) - 1) * (B - 1) :=
      mul_le_mul_of_nonneg_left hsum' (by omega)
    have hBpos : 0 < B := by linarith
    nlinarith

lemma evalC3_xR_bounds {p : ℕ} {ω : ZMod p} (hp : 0 < (p : ℤ))
    {etp : EisensteinTargetPowers p} (hval : etp.ValidOn ω)
    (hxR : 0 ≤ etp.xR ∧ etp.xR < p)
    {s : Cyclo3 ℤ} (hs : s.Nonneg) {B : ℤ} (hsum : sum3Hom ℤ s < B) :
    0 ≤ evalC3_xR etp s ∧ evalC3_xR etp s < (p : ℤ) * B := by
  rcases hval with ⟨_, _, _, ⟨hx1_0, hx1_u⟩, ⟨hx2_0, hx2_u⟩, _⟩
  rcases hs with ⟨hc0, hc1, hc2⟩
  unfold evalC3_xR
  have hsum' : s.c0 + s.c1 + s.c2 ≤ B - 1 := by
    change s.c0 + s.c1 + s.c2 < B at hsum; omega
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg hxR.1 hc0) (mul_nonneg hx1_0 hc1)) (mul_nonneg hx2_0 hc2)
  · have h1 : etp.xR * s.c0 ≤ ((p : ℤ) - 1) * s.c0 := mul_le_mul_of_nonneg_right (by omega) hc0
    have h2 : etp.xR_b1 * s.c1 ≤ ((p : ℤ) - 1) * s.c1 := mul_le_mul_of_nonneg_right (by omega) hc1
    have h3 : etp.xR_b2 * s.c2 ≤ ((p : ℤ) - 1) * s.c2 := mul_le_mul_of_nonneg_right (by omega) hc2
    have h4 : ((p : ℤ) - 1) * (s.c0 + s.c1 + s.c2) ≤ ((p : ℤ) - 1) * (B - 1) :=
      mul_le_mul_of_nonneg_left hsum' (by omega)
    have hBpos : 0 < B := by linarith
    nlinarith

/-- Mixed-coset Eisenstein quadratic integer equations for `m = 3` (5 equations). -/
def L3_eis {p : ℕ} (ksel : Fin 3 → Fin 3) (x c : Fin 3 → ℤ)
    (etp : EisensteinTargetPowers p) : Fin 5 → ℤ
  | 0 => c 0 + etp.xR * c 1 - etp.yR * c 2 + etp.xR2
  | 1 => 2 * c 1 - c 2 ^ 2 + evalC3 etp (esym3_1 (xCyc ksel x)) + etp.xR
  | 2 => c 1 ^ 2 + 2 * c 0 - evalC3 etp (esym3_2 (xCyc ksel x)) - evalC3_xR etp (esym3_1 (xCyc ksel x))
  | 3 => 2 * c 1 * c 0 + evalC3 etp (esym3_3 (xCyc ksel x)) + evalC3_xR etp (esym3_2 (xCyc ksel x))
  | 4 => c 0 ^ 2 - 7 * c 2 ^ 2 - evalC3_xR etp (esym3_3 (xCyc ksel x))

/-- Mixed-coset Eisenstein quadratic integer equations for `m = 5` (7 equations). -/
def L5_eis {p : ℕ} (ksel : Fin 5 → Fin 3) (x c : Fin 5 → ℤ)
    (etp : EisensteinTargetPowers p) : Fin 7 → ℤ
  | 0 => c 0 + etp.xR * c 1 - etp.yR * c 2 + etp.xR2 * c 3 - etp.xRyR * c 4 + etp.xR3
  | 1 => 2 * c 3 - c 4 ^ 2 + evalC3 etp (esym5_1 (xCyc ksel x)) + etp.xR
  | 2 => c 3 ^ 2 + 2 * c 1 - 2 * c 4 * c 2 - evalC3 etp (esym5_2 (xCyc ksel x)) -
      evalC3_xR etp (esym5_1 (xCyc ksel x))
  | 3 => 2 * c 3 * c 1 + 2 * c 0 - c 2 ^ 2 + evalC3 etp (esym5_3 (xCyc ksel x)) +
      evalC3_xR etp (esym5_2 (xCyc ksel x))
  | 4 => c 1 ^ 2 + 2 * c 3 * c 0 - 7 * c 4 ^ 2 - evalC3 etp (esym5_4 (xCyc ksel x)) -
      evalC3_xR etp (esym5_3 (xCyc ksel x))
  | 5 => 2 * c 1 * c 0 - 14 * c 4 * c 2 + evalC3 etp (esym5_5 (xCyc ksel x)) +
      evalC3_xR etp (esym5_4 (xCyc ksel x))
  | 6 => c 0 ^ 2 - 7 * c 2 ^ 2 - evalC3_xR etp (esym5_5 (xCyc ksel x))

/-- Mixed-coset Eisenstein quadratic integer equations for `m = 7` (9 equations). -/
def L7_eis {p : ℕ} (ksel : Fin 7 → Fin 3) (x c : Fin 7 → ℤ)
    (etp : EisensteinTargetPowers p) : Fin 9 → ℤ
  | 0 => c 0 + etp.xR * c 1 - etp.yR * c 2 + etp.xR2 * c 3 - etp.xRyR * c 4 +
      etp.xR3 * c 5 - etp.xR2yR * c 6 + etp.xR4
  | 1 => 2 * c 5 - c 6 ^ 2 + evalC3 etp (esym7_1 (xCyc ksel x)) + etp.xR
  | 2 => c 5 ^ 2 + 2 * c 3 - 2 * c 6 * c 4 - evalC3 etp (esym7_2 (xCyc ksel x)) -
      evalC3_xR etp (esym7_1 (xCyc ksel x))
  | 3 => 2 * c 5 * c 3 + 2 * c 1 - c 4 ^ 2 - 2 * c 6 * c 2 + evalC3 etp (esym7_3 (xCyc ksel x)) +
      evalC3_xR etp (esym7_2 (xCyc ksel x))
  | 4 => c 3 ^ 2 + 2 * c 5 * c 1 + 2 * c 0 - 2 * c 4 * c 2 - 7 * c 6 ^ 2 -
      evalC3 etp (esym7_4 (xCyc ksel x)) - evalC3_xR etp (esym7_3 (xCyc ksel x))
  | 5 => 2 * c 3 * c 1 + 2 * c 5 * c 0 - c 2 ^ 2 - 14 * c 6 * c 4 +
      evalC3 etp (esym7_5 (xCyc ksel x)) + evalC3_xR etp (esym7_4 (xCyc ksel x))
  | 6 => c 1 ^ 2 + 2 * c 3 * c 0 - 7 * c 4 ^ 2 - 14 * c 6 * c 2 -
      evalC3 etp (esym7_6 (xCyc ksel x)) - evalC3_xR etp (esym7_5 (xCyc ksel x))
  | 7 => 2 * c 1 * c 0 - 14 * c 4 * c 2 + evalC3 etp (esym7_7 (xCyc ksel x)) +
      evalC3_xR etp (esym7_6 (xCyc ksel x))
  | 8 => c 0 ^ 2 - 7 * c 2 ^ 2 - evalC3_xR etp (esym7_7 (xCyc ksel x))

private lemma zmod_poly_ext_3_eis {p : ℕ} (A0 A1 A2 A3 : ZMod p) :
    C A3 * X ^ 3 + C A2 * X ^ 2 + C A1 * X + C A0 = 0 ↔
      A3 = 0 ∧ A2 = 0 ∧ A1 = 0 ∧ A0 = 0 := by
  constructor
  · intro h
    have h3 := congr_arg (fun f : (ZMod p)[X] => f.coeff 3) h
    have h2 := congr_arg (fun f : (ZMod p)[X] => f.coeff 2) h
    have h1 := congr_arg (fun f : (ZMod p)[X] => f.coeff 1) h
    have h0 := congr_arg (fun f : (ZMod p)[X] => f.coeff 0) h
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h3 h2 h1 h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h3
    · simpa using h2
    · simpa using h1
    · simpa using h0
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp

private lemma zmod_poly_ext_5_eis {p : ℕ} (A0 A1 A2 A3 A4 A5 : ZMod p) :
    C A5 * X ^ 5 + C A4 * X ^ 4 + C A3 * X ^ 3 + C A2 * X ^ 2 + C A1 * X + C A0 = 0 ↔
      A5 = 0 ∧ A4 = 0 ∧ A3 = 0 ∧ A2 = 0 ∧ A1 = 0 ∧ A0 = 0 := by
  constructor
  · intro h
    have h5 := congr_arg (fun f : (ZMod p)[X] => f.coeff 5) h
    have h4 := congr_arg (fun f : (ZMod p)[X] => f.coeff 4) h
    have h3 := congr_arg (fun f : (ZMod p)[X] => f.coeff 3) h
    have h2 := congr_arg (fun f : (ZMod p)[X] => f.coeff 2) h
    have h1 := congr_arg (fun f : (ZMod p)[X] => f.coeff 1) h
    have h0 := congr_arg (fun f : (ZMod p)[X] => f.coeff 0) h
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h5 h4 h3 h2 h1 h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h5
    · simpa using h4
    · simpa using h3
    · simpa using h2
    · simpa using h1
    · simpa using h0
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp

private lemma zmod_poly_ext_7_eis {p : ℕ} (A0 A1 A2 A3 A4 A5 A6 A7 : ZMod p) :
    C A7 * X ^ 7 + C A6 * X ^ 6 + C A5 * X ^ 5 + C A4 * X ^ 4 +
      C A3 * X ^ 3 + C A2 * X ^ 2 + C A1 * X + C A0 = 0 ↔
      A7 = 0 ∧ A6 = 0 ∧ A5 = 0 ∧ A4 = 0 ∧ A3 = 0 ∧ A2 = 0 ∧ A1 = 0 ∧ A0 = 0 := by
  constructor
  · intro h
    have h7 := congr_arg (fun f : (ZMod p)[X] => f.coeff 7) h
    have h6 := congr_arg (fun f : (ZMod p)[X] => f.coeff 6) h
    have h5 := congr_arg (fun f : (ZMod p)[X] => f.coeff 5) h
    have h4 := congr_arg (fun f : (ZMod p)[X] => f.coeff 4) h
    have h3 := congr_arg (fun f : (ZMod p)[X] => f.coeff 3) h
    have h2 := congr_arg (fun f : (ZMod p)[X] => f.coeff 2) h
    have h1 := congr_arg (fun f : (ZMod p)[X] => f.coeff 1) h
    have h0 := congr_arg (fun f : (ZMod p)[X] => f.coeff 0) h
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h7 h6 h5 h4 h3 h2 h1 h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h7
    · simpa using h6
    · simpa using h5
    · simpa using h4
    · simpa using h3
    · simpa using h2
    · simpa using h1
    · simpa using h0
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp

/-- **Mixed-Coset Coefficient Equivalence (`m = 3`)**: over `ZMod p`, `(H1) ∧ (H2)` for rotated
abscissae `(x i) * ω^(ksel i)` holds iff `p ∣ L3_eis ksel x c etp idx` for all `idx : Fin 5`. -/
theorem coeff_equiv_eis_m3 {p : ℕ} {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (ksel : Fin 3 → Fin 3) (x c : Fin 3 → ℤ)
    (etp : EisensteinTargetPowers p) (hval : etp.ValidOn ω) :
    let xm : Fin 3 → ZMod p := fun i => (x i : ZMod p) * ω ^ (ksel i).1
    let cm : Fin 3 → ZMod p := fun i => (c i : ZMod p)
    let ab := abOfC_3 cm
    H1 (P_poly ab.1) (Q_poly (d := 2) ab.2) (etp.xR : ZMod p) (etp.yR : ZMod p) ∧
      H2 (P_poly ab.1) (Q_poly (d := 2) ab.2) (etp.xR : ZMod p) xm ↔
      ∀ k : Fin 5, (p : ℤ) ∣ L3_eis ksel x c etp k := by
  intro xm cm ab
  rcases hval.1 with ⟨hx2, _hx3, _hx4, _hxy, _hx2y⟩
  have hxe : ∀ i, evalCyclo3Hom (Int.castRingHom (ZMod p)) ω hω3 (xCyc ksel x i) = xm i :=
    fun i => xCyc_eval _ ω hω3 ksel x i
  have he1 : ((evalC3 etp (esym3_1 (xCyc ksel x)) : ℤ) : ZMod p) = esym3_1 xm := by
    rw [evalC3_cast hω3 hval, map_esym3_1]; simp_rw [hxe]
  have he2 : ((evalC3 etp (esym3_2 (xCyc ksel x)) : ℤ) : ZMod p) = esym3_2 xm := by
    rw [evalC3_cast hω3 hval, map_esym3_2]; simp_rw [hxe]
  have he3 : ((evalC3 etp (esym3_3 (xCyc ksel x)) : ℤ) : ZMod p) = esym3_3 xm := by
    rw [evalC3_cast hω3 hval, map_esym3_3]; simp_rw [hxe]
  have hr1 : ((evalC3_xR etp (esym3_1 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym3_1 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym3_1]; simp_rw [hxe]
  have hr2 : ((evalC3_xR etp (esym3_2 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym3_2 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym3_2]; simp_rw [hxe]
  have hr3 : ((evalC3_xR etp (esym3_3 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym3_3 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym3_3]; simp_rw [hxe]
  have hH1 : H1 (P_poly ab.1) (Q_poly (d := 2) ab.2) (etp.xR : ZMod p) (etp.yR : ZMod p) ↔
      ((L3_eis ksel x c etp 0 : ℤ) : ZMod p) = 0 := by
    unfold H1 L3_eis
    rw [P_poly_3, Q_poly_3]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, cm]
    push_cast
    rw [etp.toTargetPowers.xR2_cast hx2]
    have heq : (c 0 : ZMod p) + (etp.xR : ZMod p) * (c 1 : ZMod p) -
        (etp.yR : ZMod p) * (c 2 : ZMod p) + (etp.xR : ZMod p) ^ 2 =
        ((etp.xR : ZMod p) ^ 2 + (c 1 : ZMod p) * (etp.xR : ZMod p) + (c 0 : ZMod p) -
          (c 2 : ZMod p) * (etp.yR : ZMod p)) := by ring
    rw [heq]
  have hH2 : H2 (P_poly ab.1) (Q_poly (d := 2) ab.2) (etp.xR : ZMod p) xm ↔
      ((L3_eis ksel x c etp 1 : ℤ) : ZMod p) = 0 ∧
      ((L3_eis ksel x c etp 2 : ℤ) : ZMod p) = 0 ∧
      ((L3_eis ksel x c etp 3 : ℤ) : ZMod p) = 0 ∧
      ((L3_eis ksel x c etp 4 : ℤ) : ZMod p) = 0 := by
    unfold H2 F_poly targetPoly
    rw [sub_eq_zero.symm, P_poly_3, Q_poly_3, prod_X_sub_C_3]
    have hpoly : (X ^ 2 + C (cm 1) * X + C (cm 0)) ^ 2 - (C (cm 2)) ^ 2 * (X ^ 3 + C 7) -
        (X - C (etp.xR : ZMod p)) *
          (X ^ 3 - C (esym3_1 xm) * X ^ 2 + C (esym3_2 xm) * X - C (esym3_3 xm)) =
        C ((L3_eis ksel x c etp 1 : ℤ) : ZMod p) * X ^ 3 +
        C ((L3_eis ksel x c etp 2 : ℤ) : ZMod p) * X ^ 2 +
        C ((L3_eis ksel x c etp 3 : ℤ) : ZMod p) * X +
        C ((L3_eis ksel x c etp 4 : ℤ) : ZMod p) := by
      unfold L3_eis
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        he1, he2, he3, hr1, hr2, hr3]
      dsimp only [cm]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly, zmod_poly_ext_3_eis]
  rw [hH1, hH2]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ k
    fin_cases k <;> assumption
  · intro hk
    exact ⟨hk 0, hk 1, hk 2, hk 3, hk 4⟩

/-- **Mixed-Coset Coefficient Equivalence (`m = 5`)**. -/
theorem coeff_equiv_eis_m5 {p : ℕ} {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (ksel : Fin 5 → Fin 3) (x c : Fin 5 → ℤ)
    (etp : EisensteinTargetPowers p) (hval : etp.ValidOn ω) :
    let xm : Fin 5 → ZMod p := fun i => (x i : ZMod p) * ω ^ (ksel i).1
    let cm : Fin 5 → ZMod p := fun i => (c i : ZMod p)
    let ab := abOfC_5 cm
    H1 (P_poly ab.1) (Q_poly (d := 3) ab.2) (etp.xR : ZMod p) (etp.yR : ZMod p) ∧
      H2 (P_poly ab.1) (Q_poly (d := 3) ab.2) (etp.xR : ZMod p) xm ↔
      ∀ k : Fin 7, (p : ℤ) ∣ L5_eis ksel x c etp k := by
  intro xm cm ab
  rcases hval.1 with ⟨hx2, hx3, _hx4, hxy, _hx2y⟩
  have hxe : ∀ i, evalCyclo3Hom (Int.castRingHom (ZMod p)) ω hω3 (xCyc ksel x i) = xm i :=
    fun i => xCyc_eval _ ω hω3 ksel x i
  have he1 : ((evalC3 etp (esym5_1 (xCyc ksel x)) : ℤ) : ZMod p) = esym5_1 xm := by
    rw [evalC3_cast hω3 hval, map_esym5_1]; simp_rw [hxe]
  have he2 : ((evalC3 etp (esym5_2 (xCyc ksel x)) : ℤ) : ZMod p) = esym5_2 xm := by
    rw [evalC3_cast hω3 hval, map_esym5_2]; simp_rw [hxe]
  have he3 : ((evalC3 etp (esym5_3 (xCyc ksel x)) : ℤ) : ZMod p) = esym5_3 xm := by
    rw [evalC3_cast hω3 hval, map_esym5_3]; simp_rw [hxe]
  have he4 : ((evalC3 etp (esym5_4 (xCyc ksel x)) : ℤ) : ZMod p) = esym5_4 xm := by
    rw [evalC3_cast hω3 hval, map_esym5_4]; simp_rw [hxe]
  have he5 : ((evalC3 etp (esym5_5 (xCyc ksel x)) : ℤ) : ZMod p) = esym5_5 xm := by
    rw [evalC3_cast hω3 hval, map_esym5_5]; simp_rw [hxe]
  have hr1 : ((evalC3_xR etp (esym5_1 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym5_1 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym5_1]; simp_rw [hxe]
  have hr2 : ((evalC3_xR etp (esym5_2 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym5_2 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym5_2]; simp_rw [hxe]
  have hr3 : ((evalC3_xR etp (esym5_3 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym5_3 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym5_3]; simp_rw [hxe]
  have hr4 : ((evalC3_xR etp (esym5_4 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym5_4 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym5_4]; simp_rw [hxe]
  have hr5 : ((evalC3_xR etp (esym5_5 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym5_5 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym5_5]; simp_rw [hxe]
  have hH1 : H1 (P_poly ab.1) (Q_poly (d := 3) ab.2) (etp.xR : ZMod p) (etp.yR : ZMod p) ↔
      ((L5_eis ksel x c etp 0 : ℤ) : ZMod p) = 0 := by
    unfold H1 L5_eis
    rw [P_poly_5, Q_poly_5]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, cm]
    push_cast
    rw [etp.toTargetPowers.xR2_cast hx2, etp.toTargetPowers.xR3_cast hx3, etp.toTargetPowers.xRyR_cast hxy]
    have heq : (c 0 : ZMod p) + (etp.xR : ZMod p) * (c 1 : ZMod p) -
        (etp.yR : ZMod p) * (c 2 : ZMod p) + (etp.xR : ZMod p) ^ 2 * (c 3 : ZMod p) -
        (etp.xR : ZMod p) * (etp.yR : ZMod p) * (c 4 : ZMod p) + (etp.xR : ZMod p) ^ 3 =
        ((etp.xR : ZMod p) ^ 3 + (c 3 : ZMod p) * (etp.xR : ZMod p) ^ 2 +
          (c 1 : ZMod p) * (etp.xR : ZMod p) + (c 0 : ZMod p) -
          ((c 4 : ZMod p) * (etp.xR : ZMod p) + (c 2 : ZMod p)) * (etp.yR : ZMod p)) := by ring
    rw [heq]
  have hH2 : H2 (P_poly ab.1) (Q_poly (d := 3) ab.2) (etp.xR : ZMod p) xm ↔
      ((L5_eis ksel x c etp 1 : ℤ) : ZMod p) = 0 ∧
      ((L5_eis ksel x c etp 2 : ℤ) : ZMod p) = 0 ∧
      ((L5_eis ksel x c etp 3 : ℤ) : ZMod p) = 0 ∧
      ((L5_eis ksel x c etp 4 : ℤ) : ZMod p) = 0 ∧
      ((L5_eis ksel x c etp 5 : ℤ) : ZMod p) = 0 ∧
      ((L5_eis ksel x c etp 6 : ℤ) : ZMod p) = 0 := by
    unfold H2 F_poly targetPoly
    rw [sub_eq_zero.symm, P_poly_5, Q_poly_5, prod_X_sub_C_5]
    have hpoly : (X ^ 3 + C (cm 3) * X ^ 2 + C (cm 1) * X + C (cm 0)) ^ 2 -
        (C (cm 4) * X + C (cm 2)) ^ 2 * (X ^ 3 + C 7) -
        (X - C (etp.xR : ZMod p)) *
          (X ^ 5 - C (esym5_1 xm) * X ^ 4 + C (esym5_2 xm) * X ^ 3 -
            C (esym5_3 xm) * X ^ 2 + C (esym5_4 xm) * X - C (esym5_5 xm)) =
        C ((L5_eis ksel x c etp 1 : ℤ) : ZMod p) * X ^ 5 +
        C ((L5_eis ksel x c etp 2 : ℤ) : ZMod p) * X ^ 4 +
        C ((L5_eis ksel x c etp 3 : ℤ) : ZMod p) * X ^ 3 +
        C ((L5_eis ksel x c etp 4 : ℤ) : ZMod p) * X ^ 2 +
        C ((L5_eis ksel x c etp 5 : ℤ) : ZMod p) * X +
        C ((L5_eis ksel x c etp 6 : ℤ) : ZMod p) := by
      unfold L5_eis
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        he1, he2, he3, he4, he5, hr1, hr2, hr3, hr4, hr5]
      dsimp only [cm]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly, zmod_poly_ext_5_eis]
  rw [hH1, hH2]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ k
    fin_cases k <;> assumption
  · intro hk
    exact ⟨hk 0, hk 1, hk 2, hk 3, hk 4, hk 5, hk 6⟩

/-- **Mixed-Coset Coefficient Equivalence (`m = 7`)**. -/
theorem coeff_equiv_eis_m7 {p : ℕ} {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (ksel : Fin 7 → Fin 3) (x c : Fin 7 → ℤ)
    (etp : EisensteinTargetPowers p) (hval : etp.ValidOn ω) :
    let xm : Fin 7 → ZMod p := fun i => (x i : ZMod p) * ω ^ (ksel i).1
    let cm : Fin 7 → ZMod p := fun i => (c i : ZMod p)
    let ab := abOfC_7 cm
    H1 (P_poly ab.1) (Q_poly (d := 4) ab.2) (etp.xR : ZMod p) (etp.yR : ZMod p) ∧
      H2 (P_poly ab.1) (Q_poly (d := 4) ab.2) (etp.xR : ZMod p) xm ↔
      ∀ k : Fin 9, (p : ℤ) ∣ L7_eis ksel x c etp k := by
  intro xm cm ab
  rcases hval.1 with ⟨hx2, hx3, hx4, hxy, hx2y⟩
  have hxe : ∀ i, evalCyclo3Hom (Int.castRingHom (ZMod p)) ω hω3 (xCyc ksel x i) = xm i :=
    fun i => xCyc_eval _ ω hω3 ksel x i
  have he1 : ((evalC3 etp (esym7_1 (xCyc ksel x)) : ℤ) : ZMod p) = esym7_1 xm := by
    rw [evalC3_cast hω3 hval, map_esym7_1]; simp_rw [hxe]
  have he2 : ((evalC3 etp (esym7_2 (xCyc ksel x)) : ℤ) : ZMod p) = esym7_2 xm := by
    rw [evalC3_cast hω3 hval, map_esym7_2]; simp_rw [hxe]
  have he3 : ((evalC3 etp (esym7_3 (xCyc ksel x)) : ℤ) : ZMod p) = esym7_3 xm := by
    rw [evalC3_cast hω3 hval, map_esym7_3]; simp_rw [hxe]
  have he4 : ((evalC3 etp (esym7_4 (xCyc ksel x)) : ℤ) : ZMod p) = esym7_4 xm := by
    rw [evalC3_cast hω3 hval, map_esym7_4]; simp_rw [hxe]
  have he5 : ((evalC3 etp (esym7_5 (xCyc ksel x)) : ℤ) : ZMod p) = esym7_5 xm := by
    rw [evalC3_cast hω3 hval, map_esym7_5]; simp_rw [hxe]
  have he6 : ((evalC3 etp (esym7_6 (xCyc ksel x)) : ℤ) : ZMod p) = esym7_6 xm := by
    rw [evalC3_cast hω3 hval, map_esym7_6]; simp_rw [hxe]
  have he7 : ((evalC3 etp (esym7_7 (xCyc ksel x)) : ℤ) : ZMod p) = esym7_7 xm := by
    rw [evalC3_cast hω3 hval, map_esym7_7]; simp_rw [hxe]
  have hr1 : ((evalC3_xR etp (esym7_1 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym7_1 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym7_1]; simp_rw [hxe]
  have hr2 : ((evalC3_xR etp (esym7_2 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym7_2 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym7_2]; simp_rw [hxe]
  have hr3 : ((evalC3_xR etp (esym7_3 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym7_3 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym7_3]; simp_rw [hxe]
  have hr4 : ((evalC3_xR etp (esym7_4 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym7_4 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym7_4]; simp_rw [hxe]
  have hr5 : ((evalC3_xR etp (esym7_5 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym7_5 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym7_5]; simp_rw [hxe]
  have hr6 : ((evalC3_xR etp (esym7_6 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym7_6 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym7_6]; simp_rw [hxe]
  have hr7 : ((evalC3_xR etp (esym7_7 (xCyc ksel x)) : ℤ) : ZMod p) = (etp.xR : ZMod p) * esym7_7 xm := by
    rw [evalC3_xR_cast hω3 hval, map_esym7_7]; simp_rw [hxe]
  have hH1 : H1 (P_poly ab.1) (Q_poly (d := 4) ab.2) (etp.xR : ZMod p) (etp.yR : ZMod p) ↔
      ((L7_eis ksel x c etp 0 : ℤ) : ZMod p) = 0 := by
    unfold H1 L7_eis
    rw [P_poly_7, Q_poly_7]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, cm]
    push_cast
    rw [etp.toTargetPowers.xR2_cast hx2, etp.toTargetPowers.xR3_cast hx3,
      etp.toTargetPowers.xR4_cast hx4, etp.toTargetPowers.xRyR_cast hxy,
      etp.toTargetPowers.xR2yR_cast hx2y]
    have heq : (c 0 : ZMod p) + (etp.xR : ZMod p) * (c 1 : ZMod p) -
        (etp.yR : ZMod p) * (c 2 : ZMod p) + (etp.xR : ZMod p) ^ 2 * (c 3 : ZMod p) -
        (etp.xR : ZMod p) * (etp.yR : ZMod p) * (c 4 : ZMod p) +
        (etp.xR : ZMod p) ^ 3 * (c 5 : ZMod p) -
        (etp.xR : ZMod p) ^ 2 * (etp.yR : ZMod p) * (c 6 : ZMod p) + (etp.xR : ZMod p) ^ 4 =
        ((etp.xR : ZMod p) ^ 4 + (c 5 : ZMod p) * (etp.xR : ZMod p) ^ 3 +
          (c 3 : ZMod p) * (etp.xR : ZMod p) ^ 2 + (c 1 : ZMod p) * (etp.xR : ZMod p) +
          (c 0 : ZMod p) -
          ((c 6 : ZMod p) * (etp.xR : ZMod p) ^ 2 + (c 4 : ZMod p) * (etp.xR : ZMod p) +
            (c 2 : ZMod p)) * (etp.yR : ZMod p)) := by ring
    rw [heq]
  have hH2 : H2 (P_poly ab.1) (Q_poly (d := 4) ab.2) (etp.xR : ZMod p) xm ↔
      ((L7_eis ksel x c etp 1 : ℤ) : ZMod p) = 0 ∧
      ((L7_eis ksel x c etp 2 : ℤ) : ZMod p) = 0 ∧
      ((L7_eis ksel x c etp 3 : ℤ) : ZMod p) = 0 ∧
      ((L7_eis ksel x c etp 4 : ℤ) : ZMod p) = 0 ∧
      ((L7_eis ksel x c etp 5 : ℤ) : ZMod p) = 0 ∧
      ((L7_eis ksel x c etp 6 : ℤ) : ZMod p) = 0 ∧
      ((L7_eis ksel x c etp 7 : ℤ) : ZMod p) = 0 ∧
      ((L7_eis ksel x c etp 8 : ℤ) : ZMod p) = 0 := by
    unfold H2 F_poly targetPoly
    rw [sub_eq_zero.symm, P_poly_7, Q_poly_7, prod_X_sub_C_7]
    have hpoly : (X ^ 4 + C (cm 5) * X ^ 3 + C (cm 3) * X ^ 2 + C (cm 1) * X + C (cm 0)) ^ 2 -
        (C (cm 6) * X ^ 2 + C (cm 4) * X + C (cm 2)) ^ 2 * (X ^ 3 + C 7) -
        (X - C (etp.xR : ZMod p)) *
          (X ^ 7 - C (esym7_1 xm) * X ^ 6 + C (esym7_2 xm) * X ^ 5 -
            C (esym7_3 xm) * X ^ 4 + C (esym7_4 xm) * X ^ 3 -
            C (esym7_5 xm) * X ^ 2 + C (esym7_6 xm) * X - C (esym7_7 xm)) =
        C ((L7_eis ksel x c etp 1 : ℤ) : ZMod p) * X ^ 7 +
        C ((L7_eis ksel x c etp 2 : ℤ) : ZMod p) * X ^ 6 +
        C ((L7_eis ksel x c etp 3 : ℤ) : ZMod p) * X ^ 5 +
        C ((L7_eis ksel x c etp 4 : ℤ) : ZMod p) * X ^ 4 +
        C ((L7_eis ksel x c etp 5 : ℤ) : ZMod p) * X ^ 3 +
        C ((L7_eis ksel x c etp 6 : ℤ) : ZMod p) * X ^ 2 +
        C ((L7_eis ksel x c etp 7 : ℤ) : ZMod p) * X +
        C ((L7_eis ksel x c etp 8 : ℤ) : ZMod p) := by
      unfold L7_eis
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        he1, he2, he3, he4, he5, he6, he7, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
      dsimp only [cm]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly, zmod_poly_ext_7_eis]
  rw [hH1, hH2]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ k
    fin_cases k <;> assumption
  · intro hk
    exact ⟨hk 0, hk 1, hk 2, hk 3, hk 4, hk 5, hk 6, hk 7, hk 8⟩

end EisensteinEquations

/-! ## 3. Dynamic-Range Overflow, Tight Integer Bounds & `3^m` Combinatorial Candidate Thresholds -/

section BoundsAndSeparation

set_option exponentiation.threshold 600 in
/-- **Naive Mixed-Coset Overflow Separation:**
Naively instantiating a single unit point `x_i = 1` in coset `β` makes the integer product
`β^m > 2^{254 m}`, overflowing the entire 9-prime 576-bit RNS basis even at `m = 3`. -/
theorem naive_glv_rep_overflow :
    2 ^ 254 < beta_secp_nat ∧
    (∀ m ≥ 3, ∏ j : Fin 9, secpRnsModuli j < beta_secp_nat ^ m) := by
  have hb : 2 ^ 254 < beta_secp_nat := by unfold beta_secp_nat; norm_num
  have hM : ∏ j : Fin 9, secpRnsModuli j < 2 ^ 576 := by
    have hle : ∀ j : Fin 9, secpRnsModuli j ≤ 2 ^ 64 - 1 := fun j =>
      Nat.le_pred_of_lt (secpRnsModuli_range j).2
    have hp : ∏ j : Fin 9, secpRnsModuli j ≤ ∏ _j : Fin 9, (2 ^ 64 - 1 : ℕ) :=
      Finset.prod_le_prod fun j _ => hle j
    have hpow_le : (∏ _j : Fin 9, (2 ^ 64 - 1 : ℕ)) < (2 ^ 64) ^ 9 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_lt_pow_left (by norm_num) (by norm_num)
    have hpow : (2 ^ 64 : ℕ) ^ 9 = 2 ^ 576 := by
      rw [← pow_mul]
    exact lt_of_le_of_lt hp (hpow ▸ hpow_le)
  refine ⟨hb, fun m hm => ?_⟩
  have hpow1 : 2 ^ 576 < 2 ^ (254 * m) :=
    Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have hpow2 : (2 ^ 254) ^ m < beta_secp_nat ^ m := Nat.pow_lt_pow_left hb (by omega)
  rw [← pow_mul] at hpow2
  exact lt_trans (lt_trans hM hpow1) hpow2

private lemma mul_nonneg_lt_eis {a b A B : ℤ}
    (ha0 : 0 ≤ a) (ha : a < A) (hb0 : 0 ≤ b) (hb : b < B) :
    0 ≤ a * b ∧ a * b < A * B :=
  ⟨mul_nonneg ha0 hb0, mul_lt_mul'' ha hb ha0 hb0⟩

private lemma sq_nonneg_lt_eis {a A : ℤ} (ha0 : 0 ≤ a) (ha : a < A) :
    0 ≤ a ^ 2 ∧ a ^ 2 < A ^ 2 := by
  rw [sq, sq]; exact mul_nonneg_lt_eis ha0 ha ha0 ha

private lemma esym3_bounds_eis {x : Fin 3 → ℤ} {X : ℤ} (_hX : 0 ≤ X)
    (hx : ∀ i, 0 ≤ x i ∧ x i < X) :
    esym3_1 x < 3 * X ∧ esym3_2 x < 3 * X ^ 2 ∧ esym3_3 x < X ^ 3 := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  have t01 := mul_nonneg_lt_eis hx0.1 hx0.2 hx1.1 hx1.2
  have t02 := mul_nonneg_lt_eis hx0.1 hx0.2 hx2.1 hx2.2
  have t12 := mul_nonneg_lt_eis hx1.1 hx1.2 hx2.1 hx2.2
  have t012 := mul_nonneg_lt_eis t01.1 t01.2 hx2.1 hx2.2
  unfold esym3_1 esym3_2 esym3_3
  refine ⟨by omega, by rw [sq]; linarith, by rw [show X ^ 3 = X * X * X by ring]; exact t012.2⟩

private lemma esym5_bounds_eis {x : Fin 5 → ℤ} {X : ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < X) :
    esym5_1 x < 5 * X ∧ esym5_2 x < 10 * X ^ 2 ∧ esym5_3 x < 10 * X ^ 3 ∧
    esym5_4 x < 5 * X ^ 4 ∧ esym5_5 x < X ^ 5 := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3; have hx4 := hx 4
  have h2 : ∀ a b, (0 ≤ a ∧ a < X) → (0 ≤ b ∧ b < X) → 0 ≤ a * b ∧ a * b < X ^ 2 := fun a b ha hb =>
    ⟨mul_nonneg ha.1 hb.1, by rw [sq]; exact mul_lt_mul'' ha.2 hb.2 ha.1 hb.1⟩
  have h3 : ∀ a b c, (0 ≤ a ∧ a < X) → (0 ≤ b ∧ b < X) → (0 ≤ c ∧ c < X) →
      0 ≤ a * b * c ∧ a * b * c < X ^ 3 := fun a b c ha hb hc =>
    let hab := h2 a b ha hb
    ⟨mul_nonneg hab.1 hc.1, by rw [pow_succ]; exact mul_lt_mul'' hab.2 hc.2 hab.1 hc.1⟩
  have h4 : ∀ a b c d, (0 ≤ a ∧ a < X) → (0 ≤ b ∧ b < X) → (0 ≤ c ∧ c < X) →
      (0 ≤ d ∧ d < X) → 0 ≤ a * b * c * d ∧ a * b * c * d < X ^ 4 := fun a b c d ha hb hc hd =>
    let habc := h3 a b c ha hb hc
    ⟨mul_nonneg habc.1 hd.1, by rw [pow_succ]; exact mul_lt_mul'' habc.2 hd.2 habc.1 hd.1⟩
  have p01 := (h2 _ _ hx0 hx1).2; have p02 := (h2 _ _ hx0 hx2).2
  have p03 := (h2 _ _ hx0 hx3).2; have p04 := (h2 _ _ hx0 hx4).2
  have p12 := (h2 _ _ hx1 hx2).2; have p13 := (h2 _ _ hx1 hx3).2
  have p14 := (h2 _ _ hx1 hx4).2; have p23 := (h2 _ _ hx2 hx3).2
  have p24 := (h2 _ _ hx2 hx4).2; have p34 := (h2 _ _ hx3 hx4).2
  have s012 := (h3 _ _ _ hx0 hx1 hx2).2; have s013 := (h3 _ _ _ hx0 hx1 hx3).2
  have s014 := (h3 _ _ _ hx0 hx1 hx4).2; have s023 := (h3 _ _ _ hx0 hx2 hx3).2
  have s024 := (h3 _ _ _ hx0 hx2 hx4).2; have s034 := (h3 _ _ _ hx0 hx3 hx4).2
  have s123 := (h3 _ _ _ hx1 hx2 hx3).2; have s124 := (h3 _ _ _ hx1 hx2 hx4).2
  have s134 := (h3 _ _ _ hx1 hx3 hx4).2; have s234 := (h3 _ _ _ hx2 hx3 hx4).2
  have f0123 := h4 _ _ _ _ hx0 hx1 hx2 hx3
  have f0124 := (h4 _ _ _ _ hx0 hx1 hx2 hx4).2
  have f0134 := (h4 _ _ _ _ hx0 hx1 hx3 hx4).2
  have f0234 := (h4 _ _ _ _ hx0 hx2 hx3 hx4).2
  have f1234 := (h4 _ _ _ _ hx1 hx2 hx3 hx4).2
  have h5lt : x 0 * x 1 * x 2 * x 3 * x 4 < X ^ 5 := by
    rw [pow_succ]; exact mul_lt_mul'' f0123.2 hx4.2 f0123.1 hx4.1
  unfold esym5_1 esym5_2 esym5_3 esym5_4 esym5_5
  exact ⟨by omega, by linarith, by linarith, by linarith [f0123.2], h5lt⟩

private lemma esym7_bounds_eis {x : Fin 7 → ℤ} {X : ℤ} (_hX : 0 ≤ X)
    (hx : ∀ i, 0 ≤ x i ∧ x i < X) :
    esym7_1 x < 7 * X ∧ esym7_2 x < 21 * X ^ 2 ∧ esym7_3 x < 35 * X ^ 3 ∧
    esym7_4 x < 35 * X ^ 4 ∧ esym7_5 x < 21 * X ^ 5 ∧ esym7_6 x < 7 * X ^ 6 ∧
    esym7_7 x < X ^ 7 := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
  have hx4 := hx 4; have hx5 := hx 5; have hx6 := hx 6
  let p1 := x 0 + x 1 + x 2
  let p2 := x 0 * x 1 + x 0 * x 2 + x 1 * x 2
  let p3 := x 0 * x 1 * x 2
  let q1 := x 3 + x 4 + x 5 + x 6
  let q2 := x 3 * x 4 + x 3 * x 5 + x 3 * x 6 + x 4 * x 5 + x 4 * x 6 + x 5 * x 6
  let q3 := x 3 * x 4 * x 5 + x 3 * x 4 * x 6 + x 3 * x 5 * x 6 + x 4 * x 5 * x 6
  let q4 := x 3 * x 4 * x 5 * x 6
  have hp1 : 0 ≤ p1 ∧ p1 < 3 * X := ⟨by omega, by omega⟩
  have t01 := mul_nonneg_lt_eis hx0.1 hx0.2 hx1.1 hx1.2
  have t02 := mul_nonneg_lt_eis hx0.1 hx0.2 hx2.1 hx2.2
  have t12 := mul_nonneg_lt_eis hx1.1 hx1.2 hx2.1 hx2.2
  have hp2 : 0 ≤ p2 ∧ p2 < 3 * X ^ 2 := ⟨by linarith, by rw [sq]; linarith⟩
  have t012 := mul_nonneg_lt_eis t01.1 t01.2 hx2.1 hx2.2
  have hp3 : 0 ≤ p3 ∧ p3 < X ^ 3 :=
    ⟨t012.1, by rw [show X ^ 3 = X * X * X by ring]; exact t012.2⟩
  have hq1 : 0 ≤ q1 ∧ q1 < 4 * X := ⟨by omega, by omega⟩
  have u34 := mul_nonneg_lt_eis hx3.1 hx3.2 hx4.1 hx4.2
  have u35 := mul_nonneg_lt_eis hx3.1 hx3.2 hx5.1 hx5.2
  have u36 := mul_nonneg_lt_eis hx3.1 hx3.2 hx6.1 hx6.2
  have u45 := mul_nonneg_lt_eis hx4.1 hx4.2 hx5.1 hx5.2
  have u46 := mul_nonneg_lt_eis hx4.1 hx4.2 hx6.1 hx6.2
  have u56 := mul_nonneg_lt_eis hx5.1 hx5.2 hx6.1 hx6.2
  have hq2 : 0 ≤ q2 ∧ q2 < 6 * X ^ 2 := ⟨by linarith, by rw [sq]; linarith⟩
  have v345 := mul_nonneg_lt_eis u34.1 u34.2 hx5.1 hx5.2
  have v346 := mul_nonneg_lt_eis u34.1 u34.2 hx6.1 hx6.2
  have v356 := mul_nonneg_lt_eis u35.1 u35.2 hx6.1 hx6.2
  have v456 := mul_nonneg_lt_eis u45.1 u45.2 hx6.1 hx6.2
  have hq3 : 0 ≤ q3 ∧ q3 < 4 * X ^ 3 :=
    ⟨by linarith, by rw [show X ^ 3 = X * X * X by ring]; linarith⟩
  have w3456 := mul_nonneg_lt_eis v345.1 v345.2 hx6.1 hx6.2
  have hq4 : 0 ≤ q4 ∧ q4 < X ^ 4 :=
    ⟨w3456.1, by rw [show X ^ 4 = X * X * X * X by ring]; exact w3456.2⟩
  have m11 := mul_nonneg_lt_eis hp1.1 hp1.2 hq1.1 hq1.2
  have m21 := mul_nonneg_lt_eis hp2.1 hp2.2 hq1.1 hq1.2
  have m12 := mul_nonneg_lt_eis hp1.1 hp1.2 hq2.1 hq2.2
  have m31 := mul_nonneg_lt_eis hp3.1 hp3.2 hq1.1 hq1.2
  have m22 := mul_nonneg_lt_eis hp2.1 hp2.2 hq2.1 hq2.2
  have m13 := mul_nonneg_lt_eis hp1.1 hp1.2 hq3.1 hq3.2
  have m32 := mul_nonneg_lt_eis hp3.1 hp3.2 hq2.1 hq2.2
  have m23 := mul_nonneg_lt_eis hp2.1 hp2.2 hq3.1 hq3.2
  have m14 := mul_nonneg_lt_eis hp1.1 hp1.2 hq4.1 hq4.2
  have m33 := mul_nonneg_lt_eis hp3.1 hp3.2 hq3.1 hq3.2
  have m24 := mul_nonneg_lt_eis hp2.1 hp2.2 hq4.1 hq4.2
  have m34 := mul_nonneg_lt_eis hp3.1 hp3.2 hq4.1 hq4.2
  refine ⟨by unfold esym7_1; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show esym7_2 x = p1 * q1 + p2 + q2 from rfl]
    linarith only [m11.2, hp2.2, hq2.2, show (3 * X) * (4 * X) = 12 * X ^ 2 by ring]
  · rw [show esym7_3 x = p2 * q1 + p1 * q2 + p3 + q3 from rfl]
    linarith only [m21.2, m12.2, hp3.2, hq3.2,
      show (3 * X ^ 2) * (4 * X) = 12 * X ^ 3 by ring,
      show (3 * X) * (6 * X ^ 2) = 18 * X ^ 3 by ring]
  · rw [show esym7_4 x = p3 * q1 + p2 * q2 + p1 * q3 + q4 from rfl]
    linarith only [m31.2, m22.2, m13.2, hq4.2,
      show X ^ 3 * (4 * X) = 4 * X ^ 4 by ring,
      show (3 * X ^ 2) * (6 * X ^ 2) = 18 * X ^ 4 by ring,
      show (3 * X) * (4 * X ^ 3) = 12 * X ^ 4 by ring]
  · rw [show esym7_5 x = p3 * q2 + p2 * q3 + p1 * q4 from rfl]
    linarith only [m32.2, m23.2, m14.2,
      show X ^ 3 * (6 * X ^ 2) = 6 * X ^ 5 by ring,
      show (3 * X ^ 2) * (4 * X ^ 3) = 12 * X ^ 5 by ring,
      show (3 * X) * X ^ 4 = 3 * X ^ 5 by ring]
  · rw [show esym7_6 x = p3 * q3 + p2 * q4 from rfl]
    linarith only [m33.2, m24.2,
      show X ^ 3 * (4 * X ^ 3) = 4 * X ^ 6 by ring,
      show (3 * X ^ 2) * X ^ 4 = 3 * X ^ 6 by ring]
  · rw [show esym7_7 x = p3 * q4 by unfold esym7_7; ring]
    linarith only [m34.2, show X ^ 3 * X ^ 4 = X ^ 7 by ring]

private theorem abs_L3_eis_helper {r B : ℕ}
    (hX3 : (2 ^ r : ℤ) ^ 3 < (B : ℤ) * p_secp_int)
    (h3X2 : 3 * (2 ^ r : ℤ) ^ 2 < p_secp_int)
    (h3X : 3 * (2 ^ r : ℤ) < p_secp_int)
    (hR3 : B ≤ 5)
    (hL3 : 7 + B ≤ 12 ∧ 2 + B + 1 ≤ 12)
    {ksel : Fin 3 → Fin 3} {x c : Fin 3 → ℤ} {etp : EisensteinTargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ r)
    (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ etp.xR ∧ etp.xR < p_secp_int)
    (hyR : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hval : etp.ValidOn beta_secp) :
    ∀ k : Fin 5, |L3_eis ksel x c etp k| < (7 + B : ℤ) * p_secp_int ^ 2 := by
  have hp := p_secp_int_pos
  have hp2 : 2 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp_ge20 : 20 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp_le_p2 : p_secp_int ≤ p_secp_int ^ 2 := by nlinarith
  have hp20_le : 20 * p_secp_int ≤ p_secp_int ^ 2 := by nlinarith
  unfold p_secp_int at *
  have hcyc := esym3_cyclo_nonneg_and_sum ksel x (fun i => (hx i).1)
  rcases esym3_bounds_eis (by positivity) hx with ⟨he1u, he2u, he3u⟩
  have hs1p : sum3Hom ℤ (esym3_1 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.1.2]; exact lt_trans he1u h3X
  have hs2p : sum3Hom ℤ (esym3_2 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.1.2]; exact lt_trans he2u h3X2
  have hs3B : sum3Hom ℤ (esym3_3 (xCyc ksel x)) < (B : ℤ) * (p_secp : ℤ) := by
    rw [hcyc.2.2.2]; exact lt_trans he3u hX3
  have hE1 := evalC3_bounds hp2 hval hcyc.1.1 hs1p
  have hE2 := evalC3_bounds hp2 hval hcyc.2.1.1 hs2p
  have hE3 := evalC3_bounds hp2 hval hcyc.2.2.1 hs3B
  have hER1 := evalC3_xR_bounds hp hval hxR hcyc.1.1 hs1p
  have hER2 := evalC3_xR_bounds hp hval hxR hcyc.2.1.1 hs2p
  have hER3 := evalC3_xR_bounds hp hval hxR hcyc.2.2.1 hs3B
  have htp := targetPowers_bounds hp etp.toTargetPowers hxR hyR hval.1
  rcases htp with ⟨⟨hxR20, hxR2u⟩, _, _, _, _⟩
  have hxR20' : 0 ≤ etp.xR2 := hxR20
  have hxR2u' : etp.xR2 < (p_secp : ℤ) := hxR2u
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  have pxRc1 := mul_nonneg_lt_eis hxR.1 hxR.2 hc1.1 hc1.2
  have pyRc2 := mul_nonneg_lt_eis hyR.1 hyR.2 hc2.1 hc2.2
  have pc2sq := sq_nonneg_lt_eis hc2.1 hc2.2
  have pc1sq := sq_nonneg_lt_eis hc1.1 hc1.2
  have pc0sq := sq_nonneg_lt_eis hc0.1 hc0.2
  have pc1c0 := mul_nonneg_lt_eis hc1.1 hc1.2 hc0.1 hc0.2
  have hBp2 : (p_secp : ℤ) * ((B : ℤ) * (p_secp : ℤ)) = (B : ℤ) * (p_secp : ℤ) ^ 2 := by ring
  have hp_sq1 : (p_secp : ℤ) * (p_secp : ℤ) = (p_secp : ℤ) ^ 2 := by ring
  have hp2_nonneg : (0 : ℤ) ≤ (p_secp : ℤ) ^ 2 := sq_nonneg _
  have hBpos : (1 : ℤ) ≤ B := by
    by_contra hnb
    have h0 : B = 0 := by omega
    subst h0
    have : (0 : ℤ) ≤ (2 ^ r : ℤ) ^ 3 := by positivity
    omega
  have h_le_1 : (1 : ℤ) * (p_secp : ℤ) ^ 2 ≤ (7 + (B : ℤ)) * (p_secp : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h_le_3 : (3 : ℤ) * (p_secp : ℤ) ^ 2 ≤ (7 + (B : ℤ)) * (p_secp : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h_le_neg1 : -(7 + (B : ℤ)) * (p_secp : ℤ) ^ 2 ≤ -((p_secp : ℤ) ^ 2) := by
    have := h_le_1; linarith
  have h_neg_lt : -(7 + (B : ℤ)) * (p_secp : ℤ) ^ 2 < 0 := by
    have hp2_pos : 0 < (p_secp : ℤ) ^ 2 := sq_pos_of_pos hp
    nlinarith
  have h_le_3B : (2 + (B : ℤ) + 1) * (p_secp : ℤ) ^ 2 ≤ (7 + (B : ℤ)) * (p_secp : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  intro k
  fin_cases k <;> unfold L3_eis <;> dsimp <;> rw [abs_lt] <;> constructor
  · linarith only [hc0.1, pxRc1.1, pyRc2.2, hxR20', hp_le_p2, h_le_neg1, hp2_nonneg]
  · linarith only [hc0.2, pxRc1.2, pyRc2.1, hxR2u', hp_le_p2, h_le_3, hp2_nonneg]
  · linarith only [hc1.1, pc2sq.2, hE1.1, hxR.1, hp_le_p2, h_le_3, hp2_nonneg]
  · linarith only [hc1.2, pc2sq.1, hE1.2, hxR.2, hp_sq1, hp20_le, h_le_3, hp2_nonneg]
  · linarith only [pc1sq.1, hc0.1, hE2.2, hER1.2, hp_sq1, h_le_3, hp2_nonneg]
  · linarith only [pc1sq.2, hc0.2, hE2.1, hER1.1, hp_le_p2, h_le_3, hp2_nonneg]
  · linarith only [pc1c0.1, hE3.1, hER2.1, h_neg_lt]
  · linarith only [pc1c0.2, hE3.2, hER2.2, hBp2, hp_sq1, h_le_3B, hp2_nonneg]
  · linarith only [pc0sq.1, pc2sq.2, hER3.2, hBp2, hp2_nonneg]
  · linarith only [pc0sq.2, pc2sq.1, hER3.1, h_le_1, hp2_nonneg]

/-- Tight Eisenstein mixed-coset bound for `m = 3, r = 86`: `|L3_eis| < 12 * p_secp^2`. -/
theorem abs_L3_eis_lt_86 {ksel : Fin 3 → Fin 3} {x c : Fin 3 → ℤ}
    {etp : EisensteinTargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 86) (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hval : etp.ValidOn beta_secp) :
    ∀ k : Fin 5, |L3_eis ksel x c etp k| < 12 * p_secp_int ^ 2 :=
  abs_L3_eis_helper (r := 86) (B := 5)
    pow86_cubed_lt
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by omega) ⟨by omega, by omega⟩ hx hc hxR hyR hval

/-- Tighter Eisenstein mixed-coset bound for compressed `m = 3, r = 85`: `|L3_eis| < 8 * p_secp^2`. -/
theorem abs_L3_eis_lt_85 {ksel : Fin 3 → Fin 3} {x c : Fin 3 → ℤ}
    {etp : EisensteinTargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 85) (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hval : etp.ValidOn beta_secp) :
    ∀ k : Fin 5, |L3_eis ksel x c etp k| < 8 * p_secp_int ^ 2 :=
  abs_L3_eis_helper (r := 85) (B := 1)
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by omega) ⟨by omega, by omega⟩ hx hc hxR hyR hval

private theorem abs_L5_eis_helper {r Bmax BX5 : ℕ}
    (hBX5 : (2 ^ r : ℤ) ^ 5 < (BX5 : ℤ) * p_secp_int)
    (h5X4 : 5 * (2 ^ r : ℤ) ^ 4 < p_secp_int)
    (h10X3 : 10 * (2 ^ r : ℤ) ^ 3 < p_secp_int)
    (h10X2 : 10 * (2 ^ r : ℤ) ^ 2 < p_secp_int)
    (h5X : 5 * (2 ^ r : ℤ) < p_secp_int)
    (_hBX5_pos : 1 ≤ BX5)
    (hBmax1 : 14 ≤ Bmax)
    (hBmax2 : 7 + BX5 ≤ Bmax)
    (hBmax3 : 3 + BX5 ≤ Bmax)
    {ksel : Fin 5 → Fin 3} {x c : Fin 5 → ℤ} {etp : EisensteinTargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ r)
    (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ etp.xR ∧ etp.xR < p_secp_int)
    (hyR : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hval : etp.ValidOn beta_secp) :
    ∀ k : Fin 7, |L5_eis ksel x c etp k| < (Bmax : ℤ) * p_secp_int ^ 2 := by
  have hp := p_secp_int_pos
  have hp2 : 2 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp_ge20 : 20 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp20_le : 20 * p_secp_int ≤ p_secp_int ^ 2 := by nlinarith
  have hp_le_p2 : p_secp_int ≤ p_secp_int ^ 2 := by nlinarith
  unfold p_secp_int at *
  have hcyc := esym5_cyclo_nonneg_and_sum ksel x (fun i => (hx i).1)
  rcases esym5_bounds_eis hx with ⟨he1u, he2u, he3u, he4u, he5u⟩
  have hs1p : sum3Hom ℤ (esym5_1 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.1.2]; exact lt_trans he1u h5X
  have hs2p : sum3Hom ℤ (esym5_2 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.1.2]; exact lt_trans he2u h10X2
  have hs3p : sum3Hom ℤ (esym5_3 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.2.1.2]; exact lt_trans he3u h10X3
  have hs4p : sum3Hom ℤ (esym5_4 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.2.2.1.2]; exact lt_trans he4u h5X4
  have hs5B : sum3Hom ℤ (esym5_5 (xCyc ksel x)) < (BX5 : ℤ) * (p_secp : ℤ) := by
    rw [hcyc.2.2.2.2.2]; exact lt_trans he5u hBX5
  have hE1 := evalC3_bounds hp2 hval hcyc.1.1 hs1p
  have hE2 := evalC3_bounds hp2 hval hcyc.2.1.1 hs2p
  have hE3 := evalC3_bounds hp2 hval hcyc.2.2.1.1 hs3p
  have hE4 := evalC3_bounds hp2 hval hcyc.2.2.2.1.1 hs4p
  have hE5 := evalC3_bounds hp2 hval hcyc.2.2.2.2.1 hs5B
  have hER1 := evalC3_xR_bounds hp hval hxR hcyc.1.1 hs1p
  have hER2 := evalC3_xR_bounds hp hval hxR hcyc.2.1.1 hs2p
  have hER3 := evalC3_xR_bounds hp hval hxR hcyc.2.2.1.1 hs3p
  have hER4 := evalC3_xR_bounds hp hval hxR hcyc.2.2.2.1.1 hs4p
  have hER5 := evalC3_xR_bounds hp hval hxR hcyc.2.2.2.2.1 hs5B
  have htp := targetPowers_bounds hp etp.toTargetPowers hxR hyR hval.1
  rcases htp with ⟨⟨hxR20, hxR2u⟩, ⟨hxR30, hxR3u⟩, _, ⟨hxRyR0, hxRyRu⟩, _⟩
  have hxR20' : 0 ≤ etp.xR2 := hxR20; have hxR2u' : etp.xR2 < (p_secp : ℤ) := hxR2u
  have hxR30' : 0 ≤ etp.xR3 := hxR30; have hxR3u' : etp.xR3 < (p_secp : ℤ) := hxR3u
  have hxRyR0' : 0 ≤ etp.xRyR := hxRyR0; have hxRyRu' : etp.xRyR < (p_secp : ℤ) := hxRyRu
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3; have hc4 := hc 4
  have pc0sq := sq_nonneg_lt_eis hc0.1 hc0.2; have pc1sq := sq_nonneg_lt_eis hc1.1 hc1.2
  have pc2sq := sq_nonneg_lt_eis hc2.1 hc2.2; have pc3sq := sq_nonneg_lt_eis hc3.1 hc3.2
  have pc4sq := sq_nonneg_lt_eis hc4.1 hc4.2
  have pxRc1 := mul_nonneg_lt_eis hxR.1 hxR.2 hc1.1 hc1.2
  have pyRc2 := mul_nonneg_lt_eis hyR.1 hyR.2 hc2.1 hc2.2
  have pxR2c3 := mul_nonneg_lt_eis hxR20' hxR2u' hc3.1 hc3.2
  have pxRyRc4 := mul_nonneg_lt_eis hxRyR0' hxRyRu' hc4.1 hc4.2
  have pc4c2 := mul_nonneg_lt_eis hc4.1 hc4.2 hc2.1 hc2.2
  have pc3c1 := mul_nonneg_lt_eis hc3.1 hc3.2 hc1.1 hc1.2
  have pc3c0 := mul_nonneg_lt_eis hc3.1 hc3.2 hc0.1 hc0.2
  have pc1c0 := mul_nonneg_lt_eis hc1.1 hc1.2 hc0.1 hc0.2
  have hp_sq1 : (p_secp : ℤ) * (p_secp : ℤ) = (p_secp : ℤ) ^ 2 := by ring
  have hBp2 : (p_secp : ℤ) * ((BX5 : ℤ) * (p_secp : ℤ)) = (BX5 : ℤ) * (p_secp : ℤ) ^ 2 := by ring
  have h14 : (14 : ℤ) * (p_secp : ℤ) ^ 2 ≤ (Bmax : ℤ) * (p_secp : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hBmax1) (sq_nonneg _)
  have h7B : (7 + (BX5 : ℤ)) * (p_secp : ℤ) ^ 2 ≤ (Bmax : ℤ) * (p_secp : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hBmax2) (sq_nonneg _)
  have h3B : (3 + (BX5 : ℤ)) * (p_secp : ℤ) ^ 2 ≤ (Bmax : ℤ) * (p_secp : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hBmax3) (sq_nonneg _)
  have hp2_nonneg : (0 : ℤ) ≤ (p_secp : ℤ) ^ 2 := sq_nonneg _
  intro k
  fin_cases k <;> unfold L5_eis <;> dsimp <;> rw [abs_lt] <;> constructor
  · linarith only [hc0.1, pxRc1.1, pyRc2.2, pxR2c3.1, pxRyRc4.2, hxR30', hp_le_p2, h14, hp2_nonneg]
  · linarith only [hc0.2, pxRc1.2, pyRc2.1, pxR2c3.2, pxRyRc4.1, hxR3u', hp_le_p2, h14, hp2_nonneg]
  · linarith only [hc3.1, pc4sq.2, hE1.1, hxR.1, hp_le_p2, h14, hp2_nonneg]
  · linarith only [hc3.2, pc4sq.1, hE1.2, hxR.2, hp_sq1, hp20_le, h14, hp2_nonneg]
  · linarith only [pc3sq.1, hc1.1, pc4c2.2, hE2.2, hER1.2, hp_sq1, h14, hp2_nonneg]
  · linarith only [pc3sq.2, hc1.2, pc4c2.1, hE2.1, hER1.1, hp_le_p2, h14, hp2_nonneg]
  · linarith only [pc3c1.1, hc0.1, pc2sq.2, hE3.1, hER2.1, hp_le_p2, h14, hp2_nonneg]
  · linarith only [pc3c1.2, hc0.2, pc2sq.1, hE3.2, hER2.2, hp_sq1, hp20_le, hp_le_p2, h14, hp2_nonneg]
  · linarith only [pc1sq.1, pc3c0.1, pc4sq.2, hE4.2, hER3.2, hp_sq1, h14, hp2_nonneg]
  · linarith only [pc1sq.2, pc3c0.2, pc4sq.1, hE4.1, hER3.1, hp_sq1, h14, hp2_nonneg]
  · linarith only [pc1c0.1, pc4c2.2, hE5.1, hER4.1, h14, hp2_nonneg]
  · linarith only [pc1c0.2, pc4c2.1, hE5.2, hER4.2, hBp2, hp_sq1, h3B, hp2_nonneg]
  · linarith only [pc0sq.1, pc2sq.2, hER5.2, hBp2, h7B, hp2_nonneg]
  · linarith only [pc0sq.2, pc2sq.1, hER5.1, h14, hp2_nonneg]

/-- Tight Eisenstein mixed-coset bound for `m = 5, r = 52`: `|L5_eis| < 24 * p_secp^2`. -/
theorem abs_L5_eis_lt_52 {ksel : Fin 5 → Fin 3} {x c : Fin 5 → ℤ}
    {etp : EisensteinTargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 52) (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hval : etp.ValidOn beta_secp) :
    ∀ k : Fin 7, |L5_eis ksel x c etp k| < 24 * p_secp_int ^ 2 :=
  abs_L5_eis_helper (r := 52) (Bmax := 24) (BX5 := 17)
    pow52_fifth_lt
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by omega) (by omega) (by omega) (by omega) hx hc hxR hyR hval

/-- Tighter Eisenstein mixed-coset bound for compressed `m = 5, r = 51`: `|L5_eis| < 15 * p_secp^2`. -/
theorem abs_L5_eis_lt_51 {ksel : Fin 5 → Fin 3} {x c : Fin 5 → ℤ}
    {etp : EisensteinTargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 51) (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hval : etp.ValidOn beta_secp) :
    ∀ k : Fin 7, |L5_eis ksel x c etp k| < 15 * p_secp_int ^ 2 :=
  abs_L5_eis_helper (r := 51) (Bmax := 15) (BX5 := 1)
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by unfold p_secp_int p_secp; norm_num)
    (by omega) (by omega) (by omega) (by omega) hx hc hxR hyR hval

/-- Tight Eisenstein mixed-coset bound for `m = 7, r = 37`: `|L7_eis| < 23 * p_secp^2`. -/
theorem abs_L7_eis_lt_37 {ksel : Fin 7 → Fin 3} {x c : Fin 7 → ℤ}
    {etp : EisensteinTargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 37) (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hval : etp.ValidOn beta_secp) :
    ∀ k : Fin 9, |L7_eis ksel x c etp k| < 23 * p_secp_int ^ 2 := by
  have hp := p_secp_int_pos
  have hp2 : 2 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp_ge20 : 20 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp20_le : 20 * p_secp_int ≤ p_secp_int ^ 2 := by nlinarith
  have hp_le_p2 : p_secp_int ≤ p_secp_int ^ 2 := by nlinarith
  unfold p_secp_int at *
  have hp_sq1 : (p_secp : ℤ) * (p_secp : ℤ) = (p_secp : ℤ) ^ 2 := by ring
  have h7X : 7 * (2 ^ 37 : ℤ) < (p_secp : ℤ) := by unfold p_secp; norm_num
  have h21X2 : 21 * (2 ^ 37 : ℤ) ^ 2 < (p_secp : ℤ) := by unfold p_secp; norm_num
  have h35X3 : 35 * (2 ^ 37 : ℤ) ^ 3 < (p_secp : ℤ) := by unfold p_secp; norm_num
  have h35X4 : 35 * (2 ^ 37 : ℤ) ^ 4 < (p_secp : ℤ) := by unfold p_secp; norm_num
  have h21X5 : 21 * (2 ^ 37 : ℤ) ^ 5 < (p_secp : ℤ) := by unfold p_secp; norm_num
  have h7X6 : 7 * (2 ^ 37 : ℤ) ^ 6 < (p_secp : ℤ) := by unfold p_secp; norm_num
  have hX7 : (2 ^ 37 : ℤ) ^ 7 < 9 * (p_secp : ℤ) := pow37_seventh_lt
  have hcyc := esym7_cyclo_nonneg_and_sum ksel x (fun i => (hx i).1)
  rcases esym7_bounds_eis (by positivity) hx with
    ⟨he1u, he2u, he3u, he4u, he5u, he6u, he7u⟩
  have hs1p : sum3Hom ℤ (esym7_1 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.1.2]; exact lt_trans he1u h7X
  have hs2p : sum3Hom ℤ (esym7_2 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.1.2]; exact lt_trans he2u h21X2
  have hs3p : sum3Hom ℤ (esym7_3 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.2.1.2]; exact lt_trans he3u h35X3
  have hs4p : sum3Hom ℤ (esym7_4 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.2.2.1.2]; exact lt_trans he4u h35X4
  have hs5p : sum3Hom ℤ (esym7_5 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.2.2.2.1.2]; exact lt_trans he5u h21X5
  have hs6p : sum3Hom ℤ (esym7_6 (xCyc ksel x)) < (p_secp : ℤ) := by rw [hcyc.2.2.2.2.2.1.2]; exact lt_trans he6u h7X6
  have hs7B : sum3Hom ℤ (esym7_7 (xCyc ksel x)) < 9 * (p_secp : ℤ) := by
    rw [hcyc.2.2.2.2.2.2.2]; exact lt_trans he7u hX7
  have hE1 := evalC3_bounds hp2 hval hcyc.1.1 hs1p
  have hE2 := evalC3_bounds hp2 hval hcyc.2.1.1 hs2p
  have hE3 := evalC3_bounds hp2 hval hcyc.2.2.1.1 hs3p
  have hE4 := evalC3_bounds hp2 hval hcyc.2.2.2.1.1 hs4p
  have hE5 := evalC3_bounds hp2 hval hcyc.2.2.2.2.1.1 hs5p
  have hE6 := evalC3_bounds hp2 hval hcyc.2.2.2.2.2.1.1 hs6p
  have hE7 := evalC3_bounds hp2 hval hcyc.2.2.2.2.2.2.1 hs7B
  have hER1 := evalC3_xR_bounds hp hval hxR hcyc.1.1 hs1p
  have hER2 := evalC3_xR_bounds hp hval hxR hcyc.2.1.1 hs2p
  have hER3 := evalC3_xR_bounds hp hval hxR hcyc.2.2.1.1 hs3p
  have hER4 := evalC3_xR_bounds hp hval hxR hcyc.2.2.2.1.1 hs4p
  have hER5 := evalC3_xR_bounds hp hval hxR hcyc.2.2.2.2.1.1 hs5p
  have hER6 := evalC3_xR_bounds hp hval hxR hcyc.2.2.2.2.2.1.1 hs6p
  have hER7 := evalC3_xR_bounds hp hval hxR hcyc.2.2.2.2.2.2.1 hs7B
  have h9p2 : (p_secp : ℤ) * (9 * (p_secp : ℤ)) = 9 * (p_secp : ℤ) ^ 2 := by ring
  have htp := targetPowers_bounds hp etp.toTargetPowers hxR hyR hval.1
  rcases htp with ⟨⟨hxR20, hxR2u⟩, ⟨hxR30, hxR3u⟩, ⟨hxR40, hxR4u⟩, ⟨hxRyR0, hxRyRu⟩, ⟨hxR2yR0, hxR2yRu⟩⟩
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
  have hc4 := hc 4; have hc5 := hc 5; have hc6 := hc 6
  have pc0sq := sq_nonneg_lt_eis hc0.1 hc0.2; have pc1sq := sq_nonneg_lt_eis hc1.1 hc1.2
  have pc2sq := sq_nonneg_lt_eis hc2.1 hc2.2; have pc3sq := sq_nonneg_lt_eis hc3.1 hc3.2
  have pc4sq := sq_nonneg_lt_eis hc4.1 hc4.2; have pc5sq := sq_nonneg_lt_eis hc5.1 hc5.2
  have pc6sq := sq_nonneg_lt_eis hc6.1 hc6.2
  have pxRc1 := mul_nonneg_lt_eis hxR.1 hxR.2 hc1.1 hc1.2
  have pyRc2 := mul_nonneg_lt_eis hyR.1 hyR.2 hc2.1 hc2.2
  have pxR2c3 := mul_nonneg_lt_eis (by exact hxR20) (by exact hxR2u) hc3.1 hc3.2
  have pxRyRc4 := mul_nonneg_lt_eis (by exact hxRyR0) (by exact hxRyRu) hc4.1 hc4.2
  have pxR3c5 := mul_nonneg_lt_eis (by exact hxR30) (by exact hxR3u) hc5.1 hc5.2
  have pxR2yRc6 := mul_nonneg_lt_eis (by exact hxR2yR0) (by exact hxR2yRu) hc6.1 hc6.2
  have pc6c4 := mul_nonneg_lt_eis hc6.1 hc6.2 hc4.1 hc4.2
  have pc5c3 := mul_nonneg_lt_eis hc5.1 hc5.2 hc3.1 hc3.2
  have pc6c2 := mul_nonneg_lt_eis hc6.1 hc6.2 hc2.1 hc2.2
  have pc5c1 := mul_nonneg_lt_eis hc5.1 hc5.2 hc1.1 hc1.2
  have pc4c2 := mul_nonneg_lt_eis hc4.1 hc4.2 hc2.1 hc2.2
  have pc3c1 := mul_nonneg_lt_eis hc3.1 hc3.2 hc1.1 hc1.2
  have pc5c0 := mul_nonneg_lt_eis hc5.1 hc5.2 hc0.1 hc0.2
  have pc3c0 := mul_nonneg_lt_eis hc3.1 hc3.2 hc0.1 hc0.2
  have pc1c0 := mul_nonneg_lt_eis hc1.1 hc1.2 hc0.1 hc0.2
  have hp2_nonneg : (0 : ℤ) ≤ (p_secp : ℤ) ^ 2 := sq_nonneg _
  intro k
  fin_cases k <;> unfold L7_eis <;> dsimp <;> rw [abs_lt] <;> constructor
  · linarith only [hc0.1, pxRc1.1, pyRc2.2, pxR2c3.1, pxRyRc4.2, pxR3c5.1, pxR2yRc6.2,
      show (0 : ℤ) ≤ etp.xR4 from hxR40, hp_le_p2, hp2_nonneg]
  · linarith only [hc0.2, pxRc1.2, pyRc2.1, pxR2c3.2, pxRyRc4.1, pxR3c5.2, pxR2yRc6.1,
      show etp.xR4 < (p_secp : ℤ) from hxR4u, hp_le_p2, hp2_nonneg]
  · linarith only [hc5.1, pc6sq.2, hE1.1, hxR.1, hp_le_p2, hp2_nonneg]
  · linarith only [hc5.2, pc6sq.1, hE1.2, hxR.2, hp_sq1, hp20_le, hp_le_p2, hp2_nonneg]
  · linarith only [pc5sq.1, hc3.1, pc6c4.2, hE2.2, hER1.2, hp_sq1, hp_le_p2, hp2_nonneg]
  · linarith only [pc5sq.2, hc3.2, pc6c4.1, hE2.1, hER1.1, hp_le_p2, hp2_nonneg]
  · linarith only [pc5c3.1, hc1.1, pc4sq.2, pc6c2.2, hE3.1, hER2.1, hp_le_p2, hp2_nonneg]
  · linarith only [pc5c3.2, hc1.2, pc4sq.1, pc6c2.1, hE3.2, hER2.2, hp_sq1, hp20_le, hp_le_p2, hp2_nonneg]
  · linarith only [pc3sq.1, pc5c1.1, hc0.1, pc4c2.2, pc6sq.2, hE4.2, hER3.2, hp_sq1, hp_le_p2, hp2_nonneg]
  · linarith only [pc3sq.2, pc5c1.2, hc0.2, pc4c2.1, pc6sq.1, hE4.1, hER3.1, hp_le_p2, hp2_nonneg]
  · linarith only [pc3c1.1, pc5c0.1, pc2sq.2, pc6c4.2, hE5.1, hER4.1, hp_le_p2, hp2_nonneg]
  · linarith only [pc3c1.2, pc5c0.2, pc2sq.1, pc6c4.1, hE5.2, hER4.2, hp_sq1, hp20_le, hp_le_p2, hp2_nonneg]
  · linarith only [pc1sq.1, pc3c0.1, pc4sq.2, pc6c2.2, hE6.2, hER5.2, hp_sq1, hp_le_p2, hp2_nonneg]
  · linarith only [pc1sq.2, pc3c0.2, pc4sq.1, pc6c2.1, hE6.1, hER5.1, hp_le_p2, hp2_nonneg]
  · linarith only [pc1c0.1, pc4c2.2, hE7.1, hER6.1, hp_le_p2, hp2_nonneg]
  · linarith only [pc1c0.2, pc4c2.1, hE7.2, hER6.2, h9p2, hp_sq1, hp_le_p2, hp2_nonneg]
  · linarith only [pc0sq.1, pc2sq.2, hER7.2, h9p2, hp_le_p2, hp2_nonneg]
  · linarith only [pc0sq.2, pc2sq.1, hER7.1, hp_le_p2, hp2_nonneg]

/-! ### `3^m`-Fold Combinatorial Candidate-Tuple Amplification & Threshold Crossing -/

private lemma descFactorial_three (n : ℕ) :
    n.descFactorial 3 = n * (n - 1) * (n - 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
      show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ,
      show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

private lemma descFactorial_five (n : ℕ) :
    n.descFactorial 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, Nat.descFactorial_succ,
      show (4 : ℕ) = 3 + 1 from rfl, Nat.descFactorial_succ, descFactorial_three]
  ring

private lemma descFactorial_seven (n : ℕ) :
    n.descFactorial 7 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, Nat.descFactorial_succ,
      show (6 : ℕ) = 5 + 1 from rfl, Nat.descFactorial_succ, descFactorial_five]
  ring

/-- `m = 3, r = 86`: single-coset combinatorial candidate abscissa-tuple count `< p`,
while 3-coset mixed combinatorial candidate count exceeds `17 * p` (distinct from actual
on-curve point counts or target relation counts). -/
theorem mixed_density_m3_86 :
    ((2 ^ 86 - 1 : ℕ).choose 3) < p_secp ∧
    17 * p_secp < ((3 * (2 ^ 86 - 1) : ℕ).choose 3) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 ^ 86 - 1) 3
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (3 * (2 ^ 86 - 1)) 3
  rw [descFactorial_three] at h1 h2
  have hn1 : (2 ^ 86 - 1) * ((2 ^ 86 - 1) - 1) * ((2 ^ 86 - 1) - 2) < 6 * p_secp := by
    unfold p_secp; norm_num
  have hn2 : 6 * (17 * p_secp) < (3 * (2 ^ 86 - 1)) * (3 * (2 ^ 86 - 1) - 1) * (3 * (2 ^ 86 - 1) - 2) := by
    unfold p_secp; norm_num
  have hf : (3 : ℕ).factorial = 6 := by decide
  rw [hf] at h1 h2
  omega

/-- `m = 3, r = 85` (1-bit compression): single-coset combinatorial candidate abscissa-tuple count
`< p / 10`, while mixed 3-coset combinatorial candidate count exceeds `2 * p`. -/
theorem mixed_density_m3_85 :
    10 * ((2 ^ 85 - 1 : ℕ).choose 3) < p_secp ∧
    2 * p_secp < ((3 * (2 ^ 85 - 1) : ℕ).choose 3) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 ^ 85 - 1) 3
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (3 * (2 ^ 85 - 1)) 3
  rw [descFactorial_three] at h1 h2
  have hn1 : 10 * ((2 ^ 85 - 1) * ((2 ^ 85 - 1) - 1) * ((2 ^ 85 - 1) - 2)) < 6 * p_secp := by
    unfold p_secp; norm_num
  have hn2 : 6 * (2 * p_secp) < (3 * (2 ^ 85 - 1)) * (3 * (2 ^ 85 - 1) - 1) * (3 * (2 ^ 85 - 1) - 2) := by
    unfold p_secp; norm_num
  have hf : (3 : ℕ).factorial = 6 := by decide
  rw [hf] at h1 h2
  omega

/-- `m = 5, r = 52`: single-coset combinatorial candidate abscissa-tuple count `< p / 7`,
while mixed 3-coset combinatorial candidate count exceeds `32 * p`. -/
theorem mixed_density_m5_52 :
    7 * ((2 ^ 52 - 1 : ℕ).choose 5) < p_secp ∧
    32 * p_secp < ((3 * (2 ^ 52 - 1) : ℕ).choose 5) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 ^ 52 - 1) 5
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (3 * (2 ^ 52 - 1)) 5
  rw [descFactorial_five] at h1 h2
  have hn1 : 7 * ((2 ^ 52 - 1) * ((2 ^ 52 - 1) - 1) * ((2 ^ 52 - 1) - 2) *
      ((2 ^ 52 - 1) - 3) * ((2 ^ 52 - 1) - 4)) < 120 * p_secp := by
    unfold p_secp; norm_num
  have hn2 : 120 * (32 * p_secp) < (3 * (2 ^ 52 - 1)) * (3 * (2 ^ 52 - 1) - 1) *
      (3 * (2 ^ 52 - 1) - 2) * (3 * (2 ^ 52 - 1) - 3) * (3 * (2 ^ 52 - 1) - 4) := by
    unfold p_secp; norm_num
  have hf : (5 : ℕ).factorial = 120 := by decide
  rw [hf] at h1 h2
  omega

/-- `m = 5, r = 51` (1-bit compression): mixed 3-coset combinatorial candidate count exceeds `p`
while single-coset combinatorial candidate count is `< p / 200`. -/
theorem mixed_density_m5_51 :
    200 * ((2 ^ 51 - 1 : ℕ).choose 5) < p_secp ∧
    p_secp < ((3 * (2 ^ 51 - 1) : ℕ).choose 5) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 ^ 51 - 1) 5
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (3 * (2 ^ 51 - 1)) 5
  rw [descFactorial_five] at h1 h2
  have hn1 : 200 * ((2 ^ 51 - 1) * ((2 ^ 51 - 1) - 1) * ((2 ^ 51 - 1) - 2) *
      ((2 ^ 51 - 1) - 3) * ((2 ^ 51 - 1) - 4)) < 120 * p_secp := by
    unfold p_secp; norm_num
  have hn2 : 120 * p_secp < (3 * (2 ^ 51 - 1)) * (3 * (2 ^ 51 - 1) - 1) *
      (3 * (2 ^ 51 - 1) - 2) * (3 * (2 ^ 51 - 1) - 3) * (3 * (2 ^ 51 - 1) - 4) := by
    unfold p_secp; norm_num
  have hf : (5 : ℕ).factorial = 120 := by decide
  rw [hf] at h1 h2
  omega

/-- **`m = 7, r = 37` Combinatorial Candidate Threshold Crossing:**
Even homogeneous 3-coset GLV (`3 * binom(2^37 - 1, 7)`) candidate abscissa-tuple counts lie
below `p_secp / 200`, whereas `3^7`-fold mixed-coset candidate counts cross above `3 * p_secp`
(combinatorial candidate counts only; on-curve validity and target existence depend on `R`). -/
theorem mixed_density_m7_37 :
    200 * (3 * ((2 ^ 37 - 1 : ℕ).choose 7)) < p_secp ∧
    3 * p_secp < ((3 * (2 ^ 37 - 1) : ℕ).choose 7) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 ^ 37 - 1) 7
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (3 * (2 ^ 37 - 1)) 7
  rw [descFactorial_seven] at h1 h2
  have hn1 : 600 * ((2 ^ 37 - 1) * ((2 ^ 37 - 1) - 1) * ((2 ^ 37 - 1) - 2) *
      ((2 ^ 37 - 1) - 3) * ((2 ^ 37 - 1) - 4) * ((2 ^ 37 - 1) - 5) * ((2 ^ 37 - 1) - 6)) <
      5040 * p_secp := by
    unfold p_secp; norm_num
  have hn2 : 5040 * (3 * p_secp) < (3 * (2 ^ 37 - 1)) * (3 * (2 ^ 37 - 1) - 1) *
      (3 * (2 ^ 37 - 1) - 2) * (3 * (2 ^ 37 - 1) - 3) * (3 * (2 ^ 37 - 1) - 4) *
      (3 * (2 ^ 37 - 1) - 5) * (3 * (2 ^ 37 - 1) - 6) := by
    unfold p_secp; norm_num
  have hf : (7 : ℕ).factorial = 5040 := by decide
  rw [hf] at h1 h2
  omega

end BoundsAndSeparation

/-! ## 4. Exact `#P` Mixed-Coset Eisenstein BTN (`mkQRRMixedGLVBTN`) -/

section MixedCosetBTN

/-- Strict canonical ordering on `(ksel, x)` in `F_0 ⊔ F_1 ⊔ F_2` via lexicographic key
`k * 2^r + x`. -/
def MixedStrictOrdered {m : ℕ} (r : ℕ) (ksel : Fin m → Fin 3) (x : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, 0 < x i ∧ x i < 2 ^ r) ∧
  (∀ i j : Fin m, i < j → (ksel i).1 * 2 ^ r + x i < (ksel j).1 * 2 ^ r + x j)

lemma mixedStrictOrdered_key_inj {m r : ℕ} {ksel : Fin m → Fin 3} {x : Fin m → ℕ}
    (h : MixedStrictOrdered r ksel x) :
    Function.Injective (fun i => (ksel i).1 * 2 ^ r + x i) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (ne_of_lt (h.2 i j hlt))
  · rfl
  · exact absurd hij.symm (ne_of_lt (h.2 j i hgt))

/-- Because `3 * (2^r)^2 ≤ p_secp`, any `MixedStrictOrdered` tuple yields pairwise distinct
abscissae `cosetPoint (ksel i) (x i)` in `ZMod p_secp`. -/
theorem mixed_coset_injective {m r : ℕ}
    (hr_norm : 3 * (2 ^ r) ^ 2 ≤ p_secp) (hr_p : 2 ^ r ≤ p_secp)
    {ksel : Fin m → Fin 3} {x : Fin m → ℕ} (h : MixedStrictOrdered r ksel x) :
    Function.Injective (fun i => cosetPoint (ksel i) (x i)) := by
  intro i j hij
  by_cases hk : ksel i = ksel j
  · have heq' : cosetPoint (ksel i) (x i) = cosetPoint (ksel i) (x j) := by
      simpa [hk] using hij
    have hx_eq : x i = x j := by
      unfold cosetPoint at heq'
      have hβ : beta_secp ^ (ksel i).1 ≠ 0 := pow_ne_zero _ beta_secp_ne_zero
      have hcast : (x i : ZMod p_secp) = (x j : ZMod p_secp) := by
        have : Fact (Nat.Prime p_secp) := ⟨p_secp_prime⟩
        exact mul_right_cancel₀ hβ heq'
      rw [ZMod.natCast_eq_natCast_iff] at hcast
      rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le (h.1 i).2 hr_p),
        Nat.mod_eq_of_lt (lt_of_lt_of_le (h.1 j).2 hr_p)] at hcast
      exact hcast
    exact mixedStrictOrdered_key_inj h (by dsimp only; rw [hk, hx_eq])
  · exact absurd hij (glv_coset_disjoint hr_norm hk (h.1 i).1 (h.1 i).2 (h.1 j).1 (h.1 j).2)

/-- Binary edges for `mkQRRMixedGLVBTN`: `QRREdge m r` plus `2m` coset-selector wires to `ord`
and `18m` coset-selector wires to the 9 RNS constraints (`+ 20m` edges total). -/
abbrev MixedQRREdge (m r : ℕ) :=
  QRREdge m r ⊕ (Fin m × Fin 2) ⊕ (Fin m × Fin 9 × Fin 2)

def mixedQrrSrc {m r : ℕ} : MixedQRREdge m r → QRRVar m
  | .inl e => qrrSrc e
  | .inr (.inl (i, _)) => .inl i
  | .inr (.inr (i, _, _)) => .inl i

def mixedQrrDst {m r : ℕ} : MixedQRREdge m r → QRRCon
  | .inl e => qrrDst e
  | .inr (.inl (_, _)) => .inl ()
  | .inr (.inr (_, j, _)) => .inr j

/-- Mixed-coset Eisenstein QRR-RNS Bipartite BTN with per-summand 2-bit GLV coset selectors. -/
def mkQRRMixedGLVBTN (m r B : ℕ)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) : BipartiteBTN where
  V_var := QRRVar m
  V_con := QRRCon
  E := MixedQRREdge m r
  src := mixedQrrSrc
  dst := mixedQrrDst
  predVar
    | .inl i, val =>
      let xv := bitVecVal (fun b : Fin r => val ⟨.inl (.inl (i, b)), rfl⟩)
      let kv := bitVecVal (fun b : Fin 2 => val ⟨.inr (.inl (i, b)), rfl⟩)
      xv < 2 ^ r ∧ kv < 3 ∧
      (∀ j : Fin 9,
        bitVecVal (fun b : Fin (min r 64) => val ⟨.inl (.inr (.inl (i, j, b))), rfl⟩) =
          xv % secpRnsModuli j) ∧
      (∀ j : Fin 9,
        bitVecVal (fun b : Fin 2 => val ⟨.inr (.inr (i, j, b)), rfl⟩) = kv)
    | .inr (.inl i), val =>
      ∃ c : ℕ, c < p_secp ∧ ∀ j : Fin 9,
        bitVecVal (fun b : Fin 64 => val ⟨.inl (.inr (.inr (.inl (i, j, b)))), rfl⟩) =
          c % secpRnsModuli j
    | .inr (.inr k), val =>
      ∃ q' : ℕ, q' < 2 * B * p_secp ∧ ∀ j : Fin 9,
        bitVecVal (fun b : Fin 64 => val ⟨.inl (.inr (.inr (.inr (k, j, b)))), rfl⟩) =
          q' % secpRnsModuli j
  predCon
    | .inl (), val =>
      let xv : Fin m → ℕ := fun i => bitVecVal (fun b : Fin r => val ⟨.inl (.inl (i, b)), rfl⟩)
      let kv : Fin m → ℕ := fun i => bitVecVal (fun b : Fin 2 => val ⟨.inr (.inl (i, b)), rfl⟩)
      ∃ hk : ∀ i, kv i < 3, MixedStrictOrdered r (fun i => ⟨kv i, hk i⟩) xv
    | .inr j, val =>
      let xr : Fin m → ℤ := fun i =>
        (bitVecVal (fun b : Fin (min r 64) => val ⟨.inl (.inr (.inl (i, j, b))), rfl⟩) : ℤ)
      let kr : Fin m → ℕ := fun i =>
        bitVecVal (fun b : Fin 2 => val ⟨.inr (.inr (i, j, b)), rfl⟩)
      let cr : Fin m → ℤ := fun i =>
        (bitVecVal (fun b : Fin 64 => val ⟨.inl (.inr (.inr (.inl (i, j, b)))), rfl⟩) : ℤ)
      ∃ hk : ∀ i, kr i < 3, ∀ k : Fin (m + 2),
        let qr : ℤ :=
          (bitVecVal (fun b : Fin 64 => val ⟨.inl (.inr (.inr (.inr (k, j, b)))), rfl⟩) : ℤ)
        (secpRnsModuli j : ℤ) ∣
          (L_eis (fun i => ⟨kr i, hk i⟩) xr cr k - (qr - (B : ℤ) * p_secp_int) * p_secp_int)

def qrrMixedGLV_3 (etp : EisensteinTargetPowers p_secp) : BipartiteBTN :=
  mkQRRMixedGLVBTN 3 86 12 (fun k x c => L3_eis k x c etp)

def qrrMixedGLV_3_85 (etp : EisensteinTargetPowers p_secp) : BipartiteBTN :=
  mkQRRMixedGLVBTN 3 85 8 (fun k x c => L3_eis k x c etp)

def qrrMixedGLV_5 (etp : EisensteinTargetPowers p_secp) : BipartiteBTN :=
  mkQRRMixedGLVBTN 5 52 24 (fun k x c => L5_eis k x c etp)

def qrrMixedGLV_5_51 (etp : EisensteinTargetPowers p_secp) : BipartiteBTN :=
  mkQRRMixedGLVBTN 5 51 15 (fun k x c => L5_eis k x c etp)

def qrrMixedGLV_7 (etp : EisensteinTargetPowers p_secp) : BipartiteBTN :=
  mkQRRMixedGLVBTN 7 37 23 (fun k x c => L7_eis k x c etp)

lemma mkQRRMixedGLVBTN_edgeCount (m r B : ℕ)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRMixedGLVBTN m r B L_eis).edgeCount =
      m * r + 9 * (m * min r 64 + m * 64 + (m + 2) * 64) + 20 * m := by
  unfold BipartiteBTN.edgeCount mkQRRMixedGLVBTN
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma mkQRRMixedGLVBTN_degVar_x (m r B : ℕ)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (i : Fin m) :
    (mkQRRMixedGLVBTN m r B L_eis).degVar (.inl i) = r + 9 * min r 64 + 20 := by
  unfold BipartiteBTN.degVar mkQRRMixedGLVBTN
  let e : {e : MixedQRREdge m r // mixedQrrSrc e = .inl i} ≃
      (Fin r ⊕ (Fin 9 × Fin (min r 64))) ⊕ (Fin 2 ⊕ (Fin 9 × Fin 2)) :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl (_, b)) => .inl (.inl b)
        | .inl (.inr (.inl (_, j, b))) => .inl (.inr (j, b))
        | .inl (.inr (.inr (.inl _))) => by simp [mixedQrrSrc, qrrSrc] at hx
        | .inl (.inr (.inr (.inr _))) => by simp [mixedQrrSrc, qrrSrc] at hx
        | .inr (.inl (_, b)) => .inr (.inl b)
        | .inr (.inr (_, j, b)) => .inr (.inr (j, b))
      invFun := fun
        | .inl (.inl b) => ⟨.inl (.inl (i, b)), rfl⟩
        | .inl (.inr (j, b)) => ⟨.inl (.inr (.inl (i, j, b))), rfl⟩
        | .inr (.inl b) => ⟨.inr (.inl (i, b)), rfl⟩
        | .inr (.inr (j, b)) => ⟨.inr (.inr (i, j, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | (⟨_, _⟩ | ⟨_, _, _⟩)
        · simp [mixedQrrSrc, qrrSrc] at hx; subst hx; rfl
        · simp [mixedQrrSrc, qrrSrc] at hx; subst hx; rfl
        · simp [mixedQrrSrc, qrrSrc] at hx
        · simp [mixedQrrSrc, qrrSrc] at hx
        · simp [mixedQrrSrc] at hx; subst hx; rfl
        · simp [mixedQrrSrc] at hx; subst hx; rfl
      right_inv := fun
        | .inl (.inl _) => rfl
        | .inl (.inr (_, _)) => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr (_, _)) => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; try omega

private lemma mkQRRMixedGLVBTN_degVar_cq (m r B : ℕ)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (∀ i, (mkQRRMixedGLVBTN m r B L_eis).degVar (.inr (.inl i)) = 576) ∧
    (∀ k, (mkQRRMixedGLVBTN m r B L_eis).degVar (.inr (.inr k)) = 576) := by
  constructor
  · intro i
    unfold BipartiteBTN.degVar mkQRRMixedGLVBTN
    let e : {e : MixedQRREdge m r // mixedQrrSrc e = .inr (.inl i)} ≃ Fin 9 × Fin 64 :=
      { toFun := fun ⟨x, hx⟩ => match x with
          | .inl (.inl _) => by simp [mixedQrrSrc, qrrSrc] at hx
          | .inl (.inr (.inl _)) => by simp [mixedQrrSrc, qrrSrc] at hx
          | .inl (.inr (.inr (.inl (_, j, b)))) => (j, b)
          | .inl (.inr (.inr (.inr _))) => by simp [mixedQrrSrc, qrrSrc] at hx
          | .inr (.inl _) => by simp [mixedQrrSrc] at hx
          | .inr (.inr _) => by simp [mixedQrrSrc] at hx
        invFun := fun (j, b) => ⟨.inl (.inr (.inr (.inl (i, j, b)))), rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | (⟨_, _⟩ | ⟨_, _, _⟩)
          · simp [mixedQrrSrc, qrrSrc] at hx
          · simp [mixedQrrSrc, qrrSrc] at hx
          · simp [mixedQrrSrc, qrrSrc] at hx; subst hx; rfl
          · simp [mixedQrrSrc, qrrSrc] at hx
          · simp [mixedQrrSrc] at hx
          · simp [mixedQrrSrc] at hx
        right_inv := fun (_, _) => rfl }
    rw [Fintype.card_congr e]; simp [Fintype.card_prod, Fintype.card_fin]
  · intro k
    unfold BipartiteBTN.degVar mkQRRMixedGLVBTN
    let e : {e : MixedQRREdge m r // mixedQrrSrc e = .inr (.inr k)} ≃ Fin 9 × Fin 64 :=
      { toFun := fun ⟨x, hx⟩ => match x with
          | .inl (.inl _) => by simp [mixedQrrSrc, qrrSrc] at hx
          | .inl (.inr (.inl _)) => by simp [mixedQrrSrc, qrrSrc] at hx
          | .inl (.inr (.inr (.inl _))) => by simp [mixedQrrSrc, qrrSrc] at hx
          | .inl (.inr (.inr (.inr (_, j, b)))) => (j, b)
          | .inr (.inl _) => by simp [mixedQrrSrc] at hx
          | .inr (.inr _) => by simp [mixedQrrSrc] at hx
        invFun := fun (j, b) => ⟨.inl (.inr (.inr (.inr (k, j, b)))), rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | (⟨_, _⟩ | ⟨_, _, _⟩)
          · simp [mixedQrrSrc, qrrSrc] at hx
          · simp [mixedQrrSrc, qrrSrc] at hx
          · simp [mixedQrrSrc, qrrSrc] at hx
          · simp [mixedQrrSrc, qrrSrc] at hx; subst hx; rfl
          · simp [mixedQrrSrc] at hx
          · simp [mixedQrrSrc] at hx
        right_inv := fun (_, _) => rfl }
    rw [Fintype.card_congr e]; simp [Fintype.card_prod, Fintype.card_fin]

private lemma mkQRRMixedGLVBTN_degCon_ord (m r B : ℕ)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) :
    (mkQRRMixedGLVBTN m r B L_eis).degCon (.inl ()) = m * r + 2 * m := by
  unfold BipartiteBTN.degCon mkQRRMixedGLVBTN
  let e : {e : MixedQRREdge m r // mixedQrrDst e = .inl ()} ≃
      (Fin m × Fin r) ⊕ (Fin m × Fin 2) :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl (i, b)) => .inl (i, b)
        | .inl (.inr (.inl _)) => by simp [mixedQrrDst, qrrDst] at hx
        | .inl (.inr (.inr (.inl _))) => by simp [mixedQrrDst, qrrDst] at hx
        | .inl (.inr (.inr (.inr _))) => by simp [mixedQrrDst, qrrDst] at hx
        | .inr (.inl (i, b)) => .inr (i, b)
        | .inr (.inr _) => by simp [mixedQrrDst] at hx
      invFun := fun
        | .inl (i, b) => ⟨.inl (.inl (i, b)), rfl⟩
        | .inr (i, b) => ⟨.inr (.inl (i, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | (⟨_, _⟩ | ⟨_, _, _⟩)
        · rfl
        · simp [mixedQrrDst, qrrDst] at hx
        · simp [mixedQrrDst, qrrDst] at hx
        · simp [mixedQrrDst, qrrDst] at hx
        · rfl
        · simp [mixedQrrDst] at hx
      right_inv := fun
        | .inl (_, _) => rfl
        | .inr (_, _) => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private lemma mkQRRMixedGLVBTN_degCon_rns (m r B : ℕ)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ) (j : Fin 9) :
    (mkQRRMixedGLVBTN m r B L_eis).degCon (.inr j) =
      m * min r 64 + m * 64 + (m + 2) * 64 + 2 * m := by
  unfold BipartiteBTN.degCon mkQRRMixedGLVBTN
  let e : {e : MixedQRREdge m r // mixedQrrDst e = .inr j} ≃
      (Fin m × Fin (min r 64)) ⊕ (Fin m × Fin 64) ⊕ (Fin (m + 2) × Fin 64) ⊕ (Fin m × Fin 2) :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl (.inl _) => by simp [mixedQrrDst, qrrDst] at hx
        | .inl (.inr (.inl (i, _, b))) => .inl (i, b)
        | .inl (.inr (.inr (.inl (i, _, b)))) => .inr (.inl (i, b))
        | .inl (.inr (.inr (.inr (k, _, b)))) => .inr (.inr (.inl (k, b)))
        | .inr (.inl _) => by simp [mixedQrrDst] at hx
        | .inr (.inr (i, _, b)) => .inr (.inr (.inr (i, b)))
      invFun := fun
        | .inl (i, b) => ⟨.inl (.inr (.inl (i, j, b))), rfl⟩
        | .inr (.inl (i, b)) => ⟨.inl (.inr (.inr (.inl (i, j, b)))), rfl⟩
        | .inr (.inr (.inl (k, b))) => ⟨.inl (.inr (.inr (.inr (k, j, b)))), rfl⟩
        | .inr (.inr (.inr (i, b))) => ⟨.inr (.inr (i, j, b)), rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with (⟨_, _⟩ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩) | (⟨_, _⟩ | ⟨_, _, _⟩)
        · simp [mixedQrrDst, qrrDst] at hx
        · simp [mixedQrrDst, qrrDst] at hx; subst hx; rfl
        · simp [mixedQrrDst, qrrDst] at hx; subst hx; rfl
        · simp [mixedQrrDst, qrrDst] at hx; subst hx; rfl
        · simp [mixedQrrDst] at hx
        · simp [mixedQrrDst] at hx; subst hx; rfl
      right_inv := fun
        | .inl (_, _) => rfl
        | .inr (.inl (_, _)) => rfl
        | .inr (.inr (.inl (_, _))) => rfl
        | .inr (.inr (.inr (_, _))) => rfl }
  rw [Fintype.card_congr e]; simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; try omega

private lemma mkQRRMixedGLVBTN_maxDegree_eq (m r B : ℕ) (hm : 3 ≤ m) (hr : 37 ≤ r)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (hr_rns : r + 9 * min r 64 + 20 ≤ m * min r 64 + m * 64 + (m + 2) * 64 + 2 * m)
    (hord : m * r + 2 * m ≤ m * min r 64 + m * 64 + (m + 2) * 64 + 2 * m) :
    (mkQRRMixedGLVBTN m r B L_eis).maxDegree =
      m * min r 64 + m * 64 + (m + 2) * 64 + 2 * m := by
  have hm0 : 0 < m := by omega
  have _ : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let R := m * min r 64 + m * 64 + (m + 2) * 64 + 2 * m
  have h576 : 576 ≤ R := by
    have : 37 ≤ min r 64 := le_min hr (by omega)
    dsimp [R]; nlinarith
  have hvar : Finset.univ.sup (mkQRRMixedGLVBTN m r B L_eis).degVar ≤ R := by
    apply Finset.sup_le
    rintro (i | (i | k)) _
    · rw [mkQRRMixedGLVBTN_degVar_x]; exact hr_rns
    · rw [(mkQRRMixedGLVBTN_degVar_cq m r B L_eis).1 i]; exact h576
    · rw [(mkQRRMixedGLVBTN_degVar_cq m r B L_eis).2 k]; exact h576
  have hcon : Finset.univ.sup (mkQRRMixedGLVBTN m r B L_eis).degCon = R := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro (⟨⟩ | j) _
      · rw [mkQRRMixedGLVBTN_degCon_ord]; exact hord
      · rw [mkQRRMixedGLVBTN_degCon_rns]
    · have hle := Finset.le_sup (f := (mkQRRMixedGLVBTN m r B L_eis).degCon)
        (Finset.mem_univ (Sum.inr 0))
      rwa [mkQRRMixedGLVBTN_degCon_rns] at hle
  unfold BipartiteBTN.maxDegree
  rw [hcon]
  exact max_eq_right hvar

theorem qrrMixedGLV_metrics (etp : EisensteinTargetPowers p_secp) :
    ((qrrMixedGLV_3 etp).edgeCount = 6654 ∧ (qrrMixedGLV_3 etp).maxDegree = 710 ∧
      710 ^ 10 ≤ 6654 ^ 9) ∧
    ((qrrMixedGLV_3_85 etp).edgeCount = 6651 ∧ (qrrMixedGLV_3_85 etp).maxDegree = 710 ∧
      710 ^ 10 ≤ 6651 ^ 9) ∧
    ((qrrMixedGLV_5 etp).edgeCount = 9612 ∧ (qrrMixedGLV_5 etp).maxDegree = 1038 ∧
      1038 ^ 10 ≤ 9612 ^ 9) ∧
    ((qrrMixedGLV_5_51 etp).edgeCount = 9562 ∧ (qrrMixedGLV_5_51 etp).maxDegree = 1033 ∧
      1033 ^ 10 ≤ 9562 ^ 9) ∧
    ((qrrMixedGLV_7 etp).edgeCount = 11946 ∧ (qrrMixedGLV_7 etp).maxDegree = 1297 ∧
      1297 ^ 10 ≤ 11946 ^ 9) := by
  refine ⟨⟨?_, ?_, by norm_num⟩, ⟨?_, ?_, by norm_num⟩, ⟨?_, ?_, by norm_num⟩,
    ⟨?_, ?_, by norm_num⟩, ⟨?_, ?_, by norm_num⟩⟩
  · unfold qrrMixedGLV_3; rw [mkQRRMixedGLVBTN_edgeCount]; norm_num
  · unfold qrrMixedGLV_3; rw [mkQRRMixedGLVBTN_maxDegree_eq 3 86 12 (by omega) (by omega) _ (by omega) (by omega)]; norm_num
  · unfold qrrMixedGLV_3_85; rw [mkQRRMixedGLVBTN_edgeCount]; norm_num
  · unfold qrrMixedGLV_3_85; rw [mkQRRMixedGLVBTN_maxDegree_eq 3 85 8 (by omega) (by omega) _ (by omega) (by omega)]; norm_num
  · unfold qrrMixedGLV_5; rw [mkQRRMixedGLVBTN_edgeCount]; norm_num
  · unfold qrrMixedGLV_5; rw [mkQRRMixedGLVBTN_maxDegree_eq 5 52 24 (by omega) (by omega) _ (by omega) (by omega)]; norm_num
  · unfold qrrMixedGLV_5_51; rw [mkQRRMixedGLVBTN_edgeCount]; norm_num
  · unfold qrrMixedGLV_5_51; rw [mkQRRMixedGLVBTN_maxDegree_eq 5 51 15 (by omega) (by omega) _ (by omega) (by omega)]; norm_num
  · unfold qrrMixedGLV_7; rw [mkQRRMixedGLVBTN_edgeCount]; norm_num
  · unfold qrrMixedGLV_7; rw [mkQRRMixedGLVBTN_maxDegree_eq 7 37 23 (by omega) (by omega) _ (by omega) (by omega)]; norm_num

/-! ### Exact Partition-Function Counting Equivalence for `mkQRRMixedGLVBTN` -/

/-- Exact set of mixed-coset point decompositions of `R` across `(F_0 ⊔ F_1 ⊔ F_2)^m`,
canonically ordered by `k * 2^r + x`. -/
def MixedCosetDecomps (r m : ℕ) {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR) : Type :=
  { kxy : (Fin m → Fin 3) × (Fin m → ℕ) × (Fin m → ZMod p_secp) //
    MixedStrictOrdered r kxy.1 kxy.2.1 ∧
    ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (cosetPoint (kxy.1 i) (kxy.2.1 i)) (kxy.2.2 i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR }

private lemma mod_zmod_eis (a m : ℕ) :
    ((a % m : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD (m : ℤ)] := by
  rw [Int.ModEq, Int.natCast_mod]
  exact Int.emod_emod_of_dvd (a : ℤ) (dvd_refl _)

private lemma crt_mod_injective_eis {a b : ℕ}
    (ha : a < ∏ idx : Fin 9, secpRnsModuli idx) (hb : b < ∏ idx : Fin 9, secpRnsModuli idx)
    (h : ∀ idx : Fin 9, a % secpRnsModuli idx = b % secpRnsModuli idx) : a = b := by
  let M := ∏ idx : Fin 9, secpRnsModuli idx
  have heq : (a : ZMod M) = (b : ZMod M) := by
    apply (ZMod.prodEquivPi secpRnsModuli secpRnsModuli_coprime).injective
    funext idx
    rw [map_natCast, map_natCast, Pi.natCast_apply, Pi.natCast_apply, ZMod.natCast_eq_natCast_iff]
    exact h idx
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  exact heq

private noncomputable def validSigmaEquivMixedWitness (m r B : ℕ)
    (_hr_lt_M : 2 ^ r < ∏ j : Fin 9, secpRnsModuli j)
    (hB_le : B ≤ 24)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (hL_cong : ∀ (k : Fin m → Fin 3) (x₁ x₂ c₁ c₂ : Fin m → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ idx, L_eis k x₁ c₁ idx ≡ L_eis k x₂ c₂ idx [ZMOD (m_nat : ℤ)]) :
    {σ : (mkQRRMixedGLVBTN m r B L_eis).E → Bool //
      (∀ u, (mkQRRMixedGLVBTN m r B L_eis).predVar u (fun e => σ e.1)) ∧
      (∀ v, (mkQRRMixedGLVBTN m r B L_eis).predCon v (fun e => σ e.1))} ≃
    {kxcq : (Fin m → Fin 3) × (Fin m → ℕ) × (Fin m → ℕ) × (Fin (m + 2) → ℕ) //
      MixedStrictOrdered r kxcq.1 kxcq.2.1 ∧
      (∀ i, kxcq.2.2.1 i < p_secp) ∧
      (∀ k, kxcq.2.2.2 k < 2 * B * p_secp) ∧
      (∀ idx j, (secpRnsModuli j : ℤ) ∣
        (L_eis kxcq.1 (fun i => (kxcq.2.1 i : ℤ)) (fun i => (kxcq.2.2.1 i : ℤ)) idx -
          ((kxcq.2.2.2 idx : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int))} := by
  classical
  have hp_lt_M : p_secp < ∏ j : Fin 9, secpRnsModuli j := by
    have h48 := secpRnsModuli_prod_gt_48p2
    have hp1 : 1 ≤ p_secp := p_secp_pos
    nlinarith
  have h2Bp_lt_M : 2 * B * p_secp < ∏ j : Fin 9, secpRnsModuli j :=
    secpRnsModuli_prod_gt_2Bp hB_le
  refine
    { toFun := fun ⟨σ, hvar, hcon⟩ => ?_
      invFun := fun ⟨⟨ksel, x, c, q'⟩, hord, hc, hq', hcong⟩ => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let x : Fin m → ℕ := fun i => bitVecVal (fun b => σ (.inl (.inl (i, b))))
    let ksel : Fin m → Fin 3 := fun i =>
      ⟨bitVecVal (fun b => σ (.inr (.inl (i, b)))), (hvar (.inl i)).2.1⟩
    let c : Fin m → ℕ := fun i => (hvar (.inr (.inl i))).choose
    let q' : Fin (m + 2) → ℕ := fun k => (hvar (.inr (.inr k))).choose
    refine ⟨(ksel, x, c, q'), ?_, ?_, ?_, ?_⟩
    · rcases hcon (.inl ()) with ⟨hk, hord⟩
      have hk_eq : (fun i => ⟨bitVecVal (fun b => σ (.inr (.inl (i, b)))), hk i⟩) = ksel := by
        ext i; rfl
      rwa [← hk_eq]
    · intro i; exact (hvar (.inr (.inl i))).choose_spec.1
    · intro k; exact (hvar (.inr (.inr k))).choose_spec.1
    · intro idx j
      have hx_eq : ∀ i, bitVecVal (fun b => σ (.inl (.inr (.inl (i, j, b))))) =
          x i % secpRnsModuli j := fun i => (hvar (.inl i)).2.2.1 j
      have hk_eq : ∀ i, bitVecVal (fun b => σ (.inr (.inr (i, j, b)))) = (ksel i).1 :=
        fun i => (hvar (.inl i)).2.2.2 j
      have hc_eq : ∀ i, bitVecVal (fun b => σ (.inl (.inr (.inr (.inl (i, j, b)))))) =
          c i % secpRnsModuli j := fun i => (hvar (.inr (.inl i))).choose_spec.2 j
      have hq_eq : bitVecVal (fun b => σ (.inl (.inr (.inr (.inr (idx, j, b)))))) =
          q' idx % secpRnsModuli j := (hvar (.inr (.inr idx))).choose_spec.2 j
      rcases hcon (.inr j) with ⟨hk_rns, hcon_j⟩
      have hcond := hcon_j idx
      dsimp only [mkQRRMixedGLVBTN] at hcond
      have hksel_eq : (fun i => (⟨bitVecVal (fun b => σ (.inr (.inr (i, j, b)))), hk_rns i⟩ : Fin 3)) = ksel := by
        ext i; exact hk_eq i
      rw [hksel_eq] at hcond
      have hx_cong : ∀ i, (bitVecVal (fun b => σ (.inl (.inr (.inl (i, j, b))))) : ℤ) ≡
          (x i : ℤ) [ZMOD (secpRnsModuli j : ℤ)] := fun i => by rw [hx_eq i]; exact mod_zmod_eis _ _
      have hc_cong : ∀ i, (bitVecVal (fun b => σ (.inl (.inr (.inr (.inl (i, j, b)))))) : ℤ) ≡
          (c i : ℤ) [ZMOD (secpRnsModuli j : ℤ)] := fun i => by rw [hc_eq i]; exact mod_zmod_eis _ _
      have hL := hL_cong ksel _ _ _ _ (secpRnsModuli j) hx_cong hc_cong idx
      have hq_cong :
          ((bitVecVal (fun b => σ (.inl (.inr (.inr (.inr (idx, j, b)))))) : ℤ) -
              (B : ℤ) * p_secp_int) * p_secp_int ≡
            ((q' idx : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int
              [ZMOD (secpRnsModuli j : ℤ)] := by
        rw [hq_eq]; exact ((mod_zmod_eis _ _).sub_right _).mul_right _
      have hdiff := hL.sub hq_cong
      rw [← Int.modEq_zero_iff_dvd] at hcond ⊢
      exact hdiff.symm.trans hcond
  · let σ : MixedQRREdge m r → Bool
      | .inl (.inl (i, b)) => ofNatBits r (x i) b
      | .inl (.inr (.inl (i, j, b))) => ofNatBits (min r 64) (x i % secpRnsModuli j) b
      | .inl (.inr (.inr (.inl (i, j, b)))) => ofNatBits 64 (c i % secpRnsModuli j) b
      | .inl (.inr (.inr (.inr (k, j, b)))) => ofNatBits 64 (q' k % secpRnsModuli j) b
      | .inr (.inl (i, b)) => ofNatBits 2 (ksel i).1 b
      | .inr (.inr (i, j, b)) => ofNatBits 2 (ksel i).1 b
    have hx_res_lt : ∀ i j, x i % secpRnsModuli j < 2 ^ min r 64 := fun i j => by
      by_cases h64 : r ≤ 64
      · rw [min_eq_left h64]; exact lt_of_le_of_lt (Nat.mod_le _ _) (hord.1 i).2
      · rw [min_eq_right (le_of_not_ge h64)]
        exact lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
    have hc_res_lt : ∀ i j, c i % secpRnsModuli j < 2 ^ 64 := fun i j =>
      lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
    have hq_res_lt : ∀ k j, q' k % secpRnsModuli j < 2 ^ 64 := fun k j =>
      lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2
    have hk_lt4 : ∀ i, (ksel i).1 < 2 ^ 2 := fun i => lt_trans (ksel i).2 (by decide)
    refine ⟨σ, ?_, ?_⟩
    · rintro (i | (i | k))
      · refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
        · change bitVecVal (ofNatBits r (x i)) < 2 ^ r
          rw [bitVecVal_ofNatBits (hord.1 i).2]; exact (hord.1 i).2
        · change bitVecVal (ofNatBits 2 (ksel i).1) < 3
          rw [bitVecVal_ofNatBits (hk_lt4 i)]; exact (ksel i).2
        · change bitVecVal (ofNatBits (min r 64) (x i % secpRnsModuli j)) =
              bitVecVal (ofNatBits r (x i)) % secpRnsModuli j
          rw [bitVecVal_ofNatBits (hx_res_lt i j), bitVecVal_ofNatBits (hord.1 i).2]
        · change bitVecVal (ofNatBits 2 (ksel i).1) = bitVecVal (ofNatBits 2 (ksel i).1)
          rfl
      · refine ⟨c i, hc i, fun j => ?_⟩
        change bitVecVal (ofNatBits 64 (c i % secpRnsModuli j)) = c i % secpRnsModuli j
        exact bitVecVal_ofNatBits (hc_res_lt i j)
      · refine ⟨q' k, hq' k, fun j => ?_⟩
        change bitVecVal (ofNatBits 64 (q' k % secpRnsModuli j)) = q' k % secpRnsModuli j
        exact bitVecVal_ofNatBits (hq_res_lt k j)
    · rintro (⟨⟩ | j)
      · refine ⟨fun i => by
          change bitVecVal (ofNatBits 2 (ksel i).1) < 3
          rw [bitVecVal_ofNatBits (hk_lt4 i)]; exact (ksel i).2, ?_⟩
        dsimp only [σ]
        have h1 : ∀ h : ∀ i, bitVecVal (ofNatBits 2 (ksel i).1) < 3,
            (fun i => (⟨bitVecVal (ofNatBits 2 (ksel i).1), h i⟩ : Fin 3)) = ksel := by
          intro h; ext i; exact bitVecVal_ofNatBits (hk_lt4 i)
        have h2 : (fun i => bitVecVal (ofNatBits r (x i))) = x := by
          ext i; exact bitVecVal_ofNatBits (hord.1 i).2
        rw [h1 _, h2]
        exact hord
      · refine ⟨fun i => by
          change bitVecVal (ofNatBits 2 (ksel i).1) < 3
          rw [bitVecVal_ofNatBits (hk_lt4 i)]; exact (ksel i).2, fun idx => ?_⟩
        dsimp only [mkQRRMixedGLVBTN, σ]
        have hks : ∀ h : ∀ i, bitVecVal (ofNatBits 2 (ksel i).1) < 3,
            (fun i => (⟨bitVecVal (ofNatBits 2 (ksel i).1), h i⟩ : Fin 3)) = ksel := by
          intro h; ext i; exact bitVecVal_ofNatBits (hk_lt4 i)
        have hx_eq : ∀ i, bitVecVal (ofNatBits (min r 64) (x i % secpRnsModuli j)) =
            x i % secpRnsModuli j := fun i => bitVecVal_ofNatBits (hx_res_lt i j)
        have hc_eq : ∀ i, bitVecVal (ofNatBits 64 (c i % secpRnsModuli j)) =
            c i % secpRnsModuli j := fun i => bitVecVal_ofNatBits (hc_res_lt i j)
        have hq_eq : bitVecVal (ofNatBits 64 (q' idx % secpRnsModuli j)) =
            q' idx % secpRnsModuli j := bitVecVal_ofNatBits (hq_res_lt idx j)
        change (secpRnsModuli j : ℤ) ∣ _
        rw [hks _]
        simp_rw [hx_eq, hc_eq, hq_eq]
        have hL := hL_cong ksel _ _ _ _ (secpRnsModuli j)
          (fun i => mod_zmod_eis (x i) (secpRnsModuli j))
          (fun i => mod_zmod_eis (c i) (secpRnsModuli j)) idx
        have hq_cong :
            (((q' idx % secpRnsModuli j : ℕ) : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int ≡
              ((q' idx : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int
                [ZMOD (secpRnsModuli j : ℤ)] :=
          ((mod_zmod_eis _ _).sub_right _).mul_right _
        rw [← Int.modEq_zero_iff_dvd]
        exact (hL.sub hq_cong).trans ((Int.modEq_zero_iff_dvd).mpr (hcong idx j))
  · rintro ⟨σ, hvar, hcon⟩
    ext e
    rcases e with (⟨i, b⟩ | ⟨⟨i, j, b⟩ | ⟨i, j, b⟩ | ⟨k, j, b⟩⟩) | (⟨i, b⟩ | ⟨i, j, b⟩)
    · change ofNatBits r (bitVecVal (fun b' => σ (.inl (.inl (i, b'))))) b = σ (.inl (.inl (i, b)))
      rw [ofNatBits_bitVecVal]
    · change ofNatBits (min r 64)
        (bitVecVal (fun b' => σ (.inl (.inl (i, b')))) % secpRnsModuli j) b = _
      rw [← (hvar (.inl i)).2.2.1 j, ofNatBits_bitVecVal]
    · change ofNatBits 64 ((hvar (.inr (.inl i))).choose % secpRnsModuli j) b = _
      rw [← (hvar (.inr (.inl i))).choose_spec.2 j, ofNatBits_bitVecVal]
    · change ofNatBits 64 ((hvar (.inr (.inr k))).choose % secpRnsModuli j) b = _
      rw [← (hvar (.inr (.inr k))).choose_spec.2 j, ofNatBits_bitVecVal]
    · change ofNatBits 2 (bitVecVal (fun b' => σ (.inr (.inl (i, b'))))) b = _
      rw [ofNatBits_bitVecVal]
    · change ofNatBits 2 (bitVecVal (fun b' => σ (.inr (.inl (i, b'))))) b = _
      rw [← (hvar (.inl i)).2.2.2 j, ofNatBits_bitVecVal]
  · rintro ⟨⟨ksel, x, c, q'⟩, hord, hc, hq', _⟩
    apply Subtype.ext
    apply Prod.ext
    · ext i
      exact bitVecVal_ofNatBits (lt_trans (ksel i).2 (by decide))
    · apply Prod.ext
      · ext i; exact bitVecVal_ofNatBits (hord.1 i).2
      · apply Prod.ext
        · ext i
          let σ : MixedQRREdge m r → Bool
            | .inl (.inl (i, b)) => ofNatBits r (x i) b
            | .inl (.inr (.inl (i, j, b))) => ofNatBits (min r 64) (x i % secpRnsModuli j) b
            | .inl (.inr (.inr (.inl (i, j, b)))) => ofNatBits 64 (c i % secpRnsModuli j) b
            | .inl (.inr (.inr (.inr (k, j, b)))) => ofNatBits 64 (q' k % secpRnsModuli j) b
            | .inr (.inl (i, b)) => ofNatBits 2 (ksel i).1 b
            | .inr (.inr (i, j, b)) => ofNatBits 2 (ksel i).1 b
          have hvar_c : ∃ c0 : ℕ, c0 < p_secp ∧ ∀ j : Fin 9,
              bitVecVal (fun b : Fin 64 => σ (.inl (.inr (.inr (.inl (i, j, b)))))) =
                c0 % secpRnsModuli j := ⟨c i, hc i, fun j =>
            bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)⟩
          let c0 := hvar_c.choose
          have hc0_spec := hvar_c.choose_spec
          change c0 = c i
          apply crt_mod_injective_eis (lt_trans hc0_spec.1 hp_lt_M) (lt_trans (hc i) hp_lt_M)
          intro j; rw [← hc0_spec.2 j]
          exact bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)
        · ext k
          let σ : MixedQRREdge m r → Bool
            | .inl (.inl (i, b)) => ofNatBits r (x i) b
            | .inl (.inr (.inl (i, j, b))) => ofNatBits (min r 64) (x i % secpRnsModuli j) b
            | .inl (.inr (.inr (.inl (i, j, b)))) => ofNatBits 64 (c i % secpRnsModuli j) b
            | .inl (.inr (.inr (.inr (k, j, b)))) => ofNatBits 64 (q' k % secpRnsModuli j) b
            | .inr (.inl (i, b)) => ofNatBits 2 (ksel i).1 b
            | .inr (.inr (i, j, b)) => ofNatBits 2 (ksel i).1 b
          have hvar_q : ∃ q0 : ℕ, q0 < 2 * B * p_secp ∧ ∀ j : Fin 9,
              bitVecVal (fun b : Fin 64 => σ (.inl (.inr (.inr (.inr (k, j, b)))))) =
                q0 % secpRnsModuli j := ⟨q' k, hq' k, fun j =>
            bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)⟩
          let q0 := hvar_q.choose
          have hq0_spec := hvar_q.choose_spec
          change q0 = q' k
          apply crt_mod_injective_eis (lt_trans hq0_spec.1 h2Bp_lt_M) (lt_trans (hq' k) h2Bp_lt_M)
          intro j; rw [← hq0_spec.2 j]
          exact bitVecVal_ofNatBits (lt_trans (Nat.mod_lt _ (secpRnsModuli_pos j)) (secpRnsModuli_range j).2)

private lemma L3_eis_modEq (etp : EisensteinTargetPowers p_secp) :
    ∀ (k : Fin 3 → Fin 3) (x₁ x₂ c₁ c₂ : Fin 3 → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ idx, L3_eis k x₁ c₁ etp idx ≡ L3_eis k x₂ c₂ etp idx [ZMOD (m_nat : ℤ)] := by
  intro k x₁ x₂ c₁ c₂ m_nat hx hc idx
  have hx' : ∀ i, (x₁ i : ZMod m_nat) = (x₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hx i)
  have hc' : ∀ i, (c₁ i : ZMod m_nat) = (c₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hc i)
  rw [← ZMod.intCast_eq_intCast_iff]
  fin_cases idx <;> unfold L3_eis evalC3 evalC3_xR esym3_1 esym3_2 esym3_3 xCyc <;>
    simp only [cycloUnit, Fin.isValue, cyclo3_mul_c0, cyclo3_mul_c1, cyclo3_mul_c2,
      cyclo3_add_c0, cyclo3_add_c1, cyclo3_add_c2,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hx', hc']

private lemma L5_eis_modEq (etp : EisensteinTargetPowers p_secp) :
    ∀ (k : Fin 5 → Fin 3) (x₁ x₂ c₁ c₂ : Fin 5 → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ idx, L5_eis k x₁ c₁ etp idx ≡ L5_eis k x₂ c₂ etp idx [ZMOD (m_nat : ℤ)] := by
  intro k x₁ x₂ c₁ c₂ m_nat hx hc idx
  have hx' : ∀ i, (x₁ i : ZMod m_nat) = (x₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hx i)
  have hc' : ∀ i, (c₁ i : ZMod m_nat) = (c₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hc i)
  rw [← ZMod.intCast_eq_intCast_iff]
  fin_cases idx <;> unfold L5_eis evalC3 evalC3_xR esym5_1 esym5_2 esym5_3 esym5_4 esym5_5 xCyc <;>
    simp only [cycloUnit, Fin.isValue, cyclo3_mul_c0, cyclo3_mul_c1, cyclo3_mul_c2,
      cyclo3_add_c0, cyclo3_add_c1, cyclo3_add_c2,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hx', hc']

private lemma L7_eis_modEq (etp : EisensteinTargetPowers p_secp) :
    ∀ (k : Fin 7 → Fin 3) (x₁ x₂ c₁ c₂ : Fin 7 → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ idx, L7_eis k x₁ c₁ etp idx ≡ L7_eis k x₂ c₂ etp idx [ZMOD (m_nat : ℤ)] := by
  intro k x₁ x₂ c₁ c₂ m_nat hx hc idx
  have hx' : ∀ i, (x₁ i : ZMod m_nat) = (x₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hx i)
  have hc' : ∀ i, (c₁ i : ZMod m_nat) = (c₂ i : ZMod m_nat) :=
    fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hc i)
  rw [← ZMod.intCast_eq_intCast_iff]
  fin_cases idx <;> unfold L7_eis evalC3 evalC3_xR esym7_1 esym7_2 esym7_3 esym7_4 esym7_5 esym7_6 esym7_7 xCyc <;>
    simp only [cycloUnit, Fin.isValue, cyclo3_mul_c0, cyclo3_mul_c1, cyclo3_mul_c2,
      cyclo3_add_c0, cyclo3_add_c1, cyclo3_add_c2,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hx', hc']

private noncomputable def rnsWitnessEquivMixedDvd {m r B : ℕ}
    (hB_pos : 0 < B) (hB : B ≤ 24)
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (hL_abs : ∀ (ksel : Fin m → Fin 3) (x c : Fin m → ℤ),
      (∀ i, 0 ≤ x i ∧ x i < 2 ^ r) → (∀ i, 0 ≤ c i ∧ c i < p_secp_int) →
      ∀ idx, |L_eis ksel x c idx| < (B : ℤ) * p_secp_int ^ 2) :
    {kxcq : (Fin m → Fin 3) × (Fin m → ℕ) × (Fin m → ℕ) × (Fin (m + 2) → ℕ) //
      MixedStrictOrdered r kxcq.1 kxcq.2.1 ∧
      (∀ i, kxcq.2.2.1 i < p_secp) ∧
      (∀ k, kxcq.2.2.2 k < 2 * B * p_secp) ∧
      (∀ idx j, (secpRnsModuli j : ℤ) ∣
        (L_eis kxcq.1 (fun i => (kxcq.2.1 i : ℤ)) (fun i => (kxcq.2.2.1 i : ℤ)) idx -
          ((kxcq.2.2.2 idx : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int))} ≃
    {kxc : (Fin m → Fin 3) × (Fin m → ℕ) × (Fin m → ℕ) //
      MixedStrictOrdered r kxc.1 kxc.2.1 ∧
      (∀ i, kxc.2.2 i < p_secp) ∧
      (∀ idx, p_secp_int ∣ L_eis kxc.1 (fun i => (kxc.2.1 i : ℤ)) (fun i => (kxc.2.2 i : ℤ)) idx)} := by
  classical
  have hM := secpRnsModuli_prod_gt_2Bp2 hB
  refine
    { toFun := fun ⟨⟨ksel, x, c, q'⟩, hord, hc, hq', hmod⟩ => ⟨(ksel, x, c), hord, hc, fun idx => ?_⟩
      invFun := fun ⟨⟨ksel, x, c⟩, hord, hc, hdvd⟩ => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hLk := hL_abs ksel (fun i => (x i : ℤ)) (fun i => (c i : ℤ))
      (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (hord.1 i).2⟩)
      (fun i => ⟨Int.natCast_nonneg _, by unfold p_secp_int; exact_mod_cast (hc i)⟩) idx
    exact (rns_iff_existsUnique_shifted p_secp_pos hB_pos secpRnsModuli_coprime hM hLk).mpr
      ⟨q' idx, hq' idx, fun j => hmod idx j⟩
  · have hq_ex : ∀ idx : Fin (m + 2), ∃ q'k : ℕ, q'k < 2 * B * p_secp ∧
        ∀ j : Fin 9, (secpRnsModuli j : ℤ) ∣
          (L_eis ksel (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) idx -
            ((q'k : ℤ) - (B : ℤ) * p_secp_int) * p_secp_int) := by
      intro idx
      have hLk := hL_abs ksel (fun i => (x i : ℤ)) (fun i => (c i : ℤ))
        (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (hord.1 i).2⟩)
        (fun i => ⟨Int.natCast_nonneg _, by unfold p_secp_int; exact_mod_cast (hc i)⟩) idx
      exact (rns_iff_existsUnique_shifted p_secp_pos hB_pos secpRnsModuli_coprime hM hLk).mp (hdvd idx)
    refine ⟨(ksel, x, c, fun idx => (hq_ex idx).choose), hord, hc,
      fun idx => (hq_ex idx).choose_spec.1, fun idx j => (hq_ex idx).choose_spec.2 j⟩
  · rintro ⟨⟨ksel, x, c, q'⟩, hord, hc, hq', hmod⟩
    apply Subtype.ext; apply Prod.ext; rfl; apply Prod.ext; rfl; apply Prod.ext; rfl
    ext idx
    have hLk := hL_abs ksel (fun i => (x i : ℤ)) (fun i => (c i : ℤ))
      (fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (hord.1 i).2⟩)
      (fun i => ⟨Int.natCast_nonneg _, by unfold p_secp_int; exact_mod_cast (hc i)⟩) idx
    let hdvd_k := (rns_iff_existsUnique_shifted p_secp_pos hB_pos secpRnsModuli_coprime hM hLk).mpr
      ⟨q' idx, hq' idx, fun j => hmod idx j⟩
    let ex_k := (rns_iff_existsUnique_shifted p_secp_pos hB_pos secpRnsModuli_coprime hM hLk).mp hdvd_k
    exact rns_shifted_unique p_secp_pos secpRnsModuli_coprime hM hLk
      ex_k.choose_spec.1 (hq' idx) ex_k.choose_spec.2 (fun j => hmod idx j)
  · rintro ⟨⟨ksel, x, c⟩, _hord, _hc, _hdvd⟩; rfl

private noncomputable def mixedRelationsCardEquiv {m d r : ℕ}
    (hd : 2 ≤ d) (hm : m = 2 * d - 1)
    (hr_norm : 3 * (2 ^ r) ^ 2 ≤ p_secp) (hr_p : 2 ^ r ≤ p_secp)
    {xR yR : ZMod p_secp} (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ r → xR ≠ cosetPoint k x)
    (eC : (Fin m → ZMod p_secp) ≃ (Fin d → ZMod p_secp) × (Fin (d - 1) → ZMod p_secp))
    (Pred : (Fin m → Fin 3) → (Fin m → ℕ) → (Fin m → ZMod p_secp) → Prop)
    (hPred_iff : ∀ (ksel : Fin m → Fin 3) (x : Fin m → ℕ) (cm : Fin m → ZMod p_secp),
      Pred ksel x cm ↔
        H1 (P_poly (eC cm).1) (Q_poly (eC cm).2) xR yR ∧
        H2 (P_poly (eC cm).1) (Q_poly (eC cm).2) xR
          (fun j : Fin (2 * d - 1) => cosetPoint (ksel (finCongr hm.symm j)) (x (finCongr hm.symm j)))) :
    {kxc : (Fin m → Fin 3) × (Fin m → ℕ) × (Fin m → ℕ) //
      MixedStrictOrdered r kxc.1 kxc.2.1 ∧ (∀ i, kxc.2.2 i < p_secp) ∧
      Pred kxc.1 kxc.2.1 (fun i => (kxc.2.2 i : ZMod p_secp))} ≃
    MixedCosetDecomps r m hR := by
  have : Fact (Nat.Prime p_secp) := ⟨p_secp_prime⟩
  let castFun : {kx : (Fin m → Fin 3) × (Fin m → ℕ) // MixedStrictOrdered r kx.1 kx.2} →
      (Fin (2 * d - 1) → ZMod p_secp) :=
    fun kx j => cosetPoint (kx.1.1 (finCongr hm.symm j)) (kx.1.2 (finCongr hm.symm j))
  let stepA :
      {kxc : (Fin m → Fin 3) × (Fin m → ℕ) × (Fin m → ℕ) //
        MixedStrictOrdered r kxc.1 kxc.2.1 ∧ (∀ i, kxc.2.2 i < p_secp) ∧
        Pred kxc.1 kxc.2.1 (fun i => (kxc.2.2 i : ZMod p_secp))} ≃
      Σ kx : {kx : (Fin m → Fin 3) × (Fin m → ℕ) // MixedStrictOrdered r kx.1 kx.2},
        {ab : (Fin d → ZMod p_secp) × (Fin (d - 1) → ZMod p_secp) //
          H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧
          H2 (P_poly ab.1) (Q_poly ab.2) xR (castFun kx)} :=
    { toFun := fun ⟨⟨ksel, x, c⟩, hord, hc, hP⟩ =>
        ⟨⟨(ksel, x), hord⟩, ⟨eC (fun i => (c i : ZMod p_secp)), (hPred_iff ksel x _).mp hP⟩⟩
      invFun := fun ⟨⟨⟨ksel, x⟩, hord⟩, ⟨ab, h12⟩⟩ =>
        let cm := eC.symm ab
        ⟨(ksel, x, fun i => (cm i).val), hord, fun i => (cm i).val_lt, (hPred_iff ksel x _).mpr (by
          have hcm : (fun i => ((cm i).val : ZMod p_secp)) = cm := by
            ext i; exact ZMod.natCast_zmod_val (cm i)
          rwa [hcm, Equiv.apply_symm_apply])⟩
      left_inv := fun ⟨⟨ksel, x, c⟩, hord, hc, hP⟩ => by
        apply Subtype.ext; apply Prod.ext; rfl; apply Prod.ext; rfl
        ext i; dsimp only; rw [Equiv.symm_apply_apply]; exact ZMod.val_natCast_of_lt (hc i)
      right_inv := fun ⟨⟨⟨ksel, x⟩, hord⟩, ⟨ab, h12⟩⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext; dsimp only
        have hcm : (fun i => (((eC.symm ab) i).val : ZMod p_secp)) = eC.symm ab := by
          ext i; exact ZMod.natCast_zmod_val _
        rw [hcm, Equiv.apply_symm_apply] }
  let stepB :
      (Σ kx : {kx : (Fin m → Fin 3) × (Fin m → ℕ) // MixedStrictOrdered r kx.1 kx.2},
        {ab : (Fin d → ZMod p_secp) × (Fin (d - 1) → ZMod p_secp) //
          H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧
          H2 (P_poly ab.1) (Q_poly ab.2) xR (castFun kx)}) ≃
      (Σ kx : {kx : (Fin m → Fin 3) × (Fin m → ℕ) // MixedStrictOrdered r kx.1 kx.2},
        {y : Fin (2 * d - 1) → ZMod p_secp //
          ∃ hy : ∀ j, (secpCurve (ZMod p_secp)).Equation (castFun kx j) (y j),
            (∑ j : Fin (2 * d - 1), Point.mk (hy j)) = Point.mk hR}) := by
    refine Equiv.sigmaCongrRight fun kx => ?_
    have hkx_inj : Function.Injective (castFun kx) := by
      intro i j hij
      apply (finCongr hm.symm).injective
      exact mixed_coset_injective hr_norm hr_p kx.2 hij
    have hxR' : ∀ j, xR ≠ castFun kx j := fun j =>
      havoid (kx.1.1 _) (kx.1.2 _) (kx.2.1 _).1 (kx.2.1 _).2
    exact (qrr_bijection hd hR hkx_inj hxR').symm
  let stepC :
      (Σ kx : {kx : (Fin m → Fin 3) × (Fin m → ℕ) // MixedStrictOrdered r kx.1 kx.2},
        {y : Fin (2 * d - 1) → ZMod p_secp //
          ∃ hy : ∀ j, (secpCurve (ZMod p_secp)).Equation (castFun kx j) (y j),
            (∑ j : Fin (2 * d - 1), Point.mk (hy j)) = Point.mk hR}) ≃
      MixedCosetDecomps r m hR :=
    { toFun := fun s =>
        let ksel := s.1.1.1
        let x := s.1.1.2
        let hord := s.1.2
        let y := s.2.1
        let y' : Fin m → ZMod p_secp := fun i => y (finCongr hm i)
        ⟨(ksel, x, y'), hord, by
          rcases s.2.2 with ⟨hy, hsum⟩
          have hy' : ∀ i : Fin m, (secpCurve (ZMod p_secp)).Equation (cosetPoint (ksel i) (x i)) (y' i) := by
            intro i
            have h0 := hy (finCongr hm i)
            change (secpCurve (ZMod p_secp)).Equation
              (cosetPoint (ksel (finCongr hm.symm (finCongr hm i)))
                (x (finCongr hm.symm (finCongr hm i)))) (y' i) at h0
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
        let ksel := s.1.1
        let x := s.1.2.1
        let hord := s.2.1
        let y := s.1.2.2
        let y0 : Fin (2 * d - 1) → ZMod p_secp := fun j => y (finCongr hm.symm j)
        ⟨⟨(ksel, x), hord⟩, ⟨y0, by
          rcases s.2.2 with ⟨hy, hsum⟩
          have hy0 : ∀ j : Fin (2 * d - 1),
              (secpCurve (ZMod p_secp)).Equation (castFun ⟨(ksel, x), hord⟩ j) (y0 j) :=
            fun j => hy (finCongr hm.symm j)
          refine ⟨hy0, ?_⟩
          have hs : (∑ j : Fin (2 * d - 1), Point.mk (hy0 j)) =
              ∑ i : Fin m, Point.mk (hy i) :=
            Fintype.sum_equiv (finCongr hm.symm) _ _ fun j => rfl
          exact hs.trans hsum⟩⟩
      left_inv := fun ⟨⟨⟨ksel, x⟩, hord⟩, ⟨y, _⟩⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext; ext j; exact congrArg y (Fin.ext rfl)
      right_inv := fun ⟨⟨ksel, x, y⟩, _⟩ => by
        apply Subtype.ext; apply Prod.ext; rfl; apply Prod.ext; rfl
        ext i; exact congrArg y (Fin.ext rfl) }
  exact (stepA.trans stepB).trans stepC

private theorem qrrMixedGLV_Z_helper {m d r B : ℕ}
    (hd : 2 ≤ d) (hm : m = 2 * d - 1) (hB_pos : 0 < B) (hB : B ≤ 24)
    (hr_norm : 3 * (2 ^ r) ^ 2 ≤ p_secp) (hr_p : 2 ^ r ≤ p_secp)
    (hr_lt_M : 2 ^ r < ∏ j : Fin 9, secpRnsModuli j)
    (etp : EisensteinTargetPowers p_secp) (_hval : etp.ValidOn beta_secp)
    (_hxR_b : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (_hyR_b : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ r → (etp.xR : ZMod p_secp) ≠ cosetPoint k x)
    (eC : (Fin m → ZMod p_secp) ≃ (Fin d → ZMod p_secp) × (Fin (d - 1) → ZMod p_secp))
    (L_eis : (Fin m → Fin 3) → (Fin m → ℤ) → (Fin m → ℤ) → Fin (m + 2) → ℤ)
    (hL_cong : ∀ (k : Fin m → Fin 3) (x₁ x₂ c₁ c₂ : Fin m → ℤ) (m_nat : ℕ),
      (∀ i, x₁ i ≡ x₂ i [ZMOD (m_nat : ℤ)]) → (∀ i, c₁ i ≡ c₂ i [ZMOD (m_nat : ℤ)]) →
      ∀ idx, L_eis k x₁ c₁ idx ≡ L_eis k x₂ c₂ idx [ZMOD (m_nat : ℤ)])
    (hL_abs : ∀ (ksel : Fin m → Fin 3) (x c : Fin m → ℤ),
      (∀ i, 0 ≤ x i ∧ x i < 2 ^ r) → (∀ i, 0 ≤ c i ∧ c i < p_secp_int) →
      ∀ idx, |L_eis ksel x c idx| < (B : ℤ) * p_secp_int ^ 2)
    (hcoeff : ∀ (ksel : Fin m → Fin 3) (x c : Fin m → ℕ),
      H1 (P_poly (eC (fun i => (c i : ZMod p_secp))).1)
          (Q_poly (eC (fun i => (c i : ZMod p_secp))).2)
          (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp) ∧
        H2 (P_poly (eC (fun i => (c i : ZMod p_secp))).1)
          (Q_poly (eC (fun i => (c i : ZMod p_secp))).2)
          (etp.xR : ZMod p_secp) (fun j : Fin (2 * d - 1) =>
            cosetPoint (ksel (finCongr hm.symm j)) (x (finCongr hm.symm j))) ↔
        ∀ idx : Fin (m + 2), p_secp_int ∣ L_eis ksel (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) idx) :
    (mkQRRMixedGLVBTN m r B L_eis).Z = Nat.card (MixedCosetDecomps r m hR) := by
  let e1 := validSigmaEquivMixedWitness m r B hr_lt_M hB L_eis hL_cong
  let e2 := rnsWitnessEquivMixedDvd hB_pos hB L_eis hL_abs
  let e3 := mixedRelationsCardEquiv hd hm hr_norm hr_p hR havoid eC
    (fun ksel x cm =>
      H1 (P_poly (eC cm).1) (Q_poly (eC cm).2) (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp) ∧
      H2 (P_poly (eC cm).1) (Q_poly (eC cm).2) (etp.xR : ZMod p_secp)
        (fun j : Fin (2 * d - 1) =>
          cosetPoint (ksel (finCongr hm.symm j)) (x (finCongr hm.symm j))))
    (fun _ _ _ => Iff.rfl)
  let e23 : {kxc : (Fin m → Fin 3) × (Fin m → ℕ) × (Fin m → ℕ) //
      MixedStrictOrdered r kxc.1 kxc.2.1 ∧ (∀ i, kxc.2.2 i < p_secp) ∧
      (∀ idx, p_secp_int ∣ L_eis kxc.1 (fun i => (kxc.2.1 i : ℤ)) (fun i => (kxc.2.2 i : ℤ)) idx)} ≃
      {kxc : (Fin m → Fin 3) × (Fin m → ℕ) × (Fin m → ℕ) //
        MixedStrictOrdered r kxc.1 kxc.2.1 ∧ (∀ i, kxc.2.2 i < p_secp) ∧
        (H1 (P_poly (eC (fun i => (kxc.2.2 i : ZMod p_secp))).1)
            (Q_poly (eC (fun i => (kxc.2.2 i : ZMod p_secp))).2)
            (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp) ∧
          H2 (P_poly (eC (fun i => (kxc.2.2 i : ZMod p_secp))).1)
            (Q_poly (eC (fun i => (kxc.2.2 i : ZMod p_secp))).2)
            (etp.xR : ZMod p_secp) (fun j : Fin (2 * d - 1) =>
              cosetPoint (kxc.1 (finCongr hm.symm j)) (kxc.2.1 (finCongr hm.symm j))))} :=
    Equiv.subtypeEquivRight fun ⟨ksel, x, c⟩ =>
      and_congr_right fun _ => and_congr_right fun _ => (hcoeff ksel x c).symm
  rw [BipartiteBTN.Z_eq_card_valid]
  exact Nat.card_congr ((e1.trans e2).trans (e23.trans e3))

private lemma pow_lt_prod_rns {r : ℕ} (hr : 2 ^ r ≤ p_secp) :
    2 ^ r < ∏ j : Fin 9, secpRnsModuli j := by
  have hp : p_secp < ∏ j : Fin 9, secpRnsModuli j := by
    have h48 := secpRnsModuli_prod_gt_48p2
    have hp1 : 1 ≤ p_secp := p_secp_pos
    nlinarith
  exact lt_of_le_of_lt hr hp

/-- **Exact `#P` Mixed-Coset Partition-Function Theorem (`m = 3, r = 86`).** -/
theorem qrrMixedGLV_3_Z_eq_card_relations (etp : EisensteinTargetPowers p_secp)
    (hval : etp.ValidOn beta_secp)
    (hxR_b : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR_b : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ 86 → (etp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (qrrMixedGLV_3 etp).Z = Nat.card (MixedCosetDecomps 86 3 hR) := by
  have hr_p : 2 ^ 86 ≤ p_secp := by unfold p_secp; norm_num
  have hr_norm : 3 * (2 ^ 86) ^ 2 ≤ p_secp := by unfold p_secp; norm_num
  refine qrrMixedGLV_Z_helper (d := 2) (by omega) rfl (by norm_num) (by norm_num) hr_norm hr_p
    (pow_lt_prod_rns hr_p) etp hval hxR_b hyR_b hR havoid abOfC_3
    (fun k x c => L3_eis k x c etp) (L3_eis_modEq etp)
    (fun k x c hx hc => abs_L3_eis_lt_86 hx hc hxR_b hyR_b hval)
    fun k x c => by
      have hc3 := coeff_equiv_eis_m3 beta_secp_cube k (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) etp hval
      simpa [cosetPoint, finCongr, p_secp_int] using hc3

/-- **Exact `#P` Mixed-Coset Partition-Function Theorem (`m = 3, r = 85`, 1-bit compressed).** -/
theorem qrrMixedGLV_3_85_Z_eq_card_relations (etp : EisensteinTargetPowers p_secp)
    (hval : etp.ValidOn beta_secp)
    (hxR_b : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR_b : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ 85 → (etp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (qrrMixedGLV_3_85 etp).Z = Nat.card (MixedCosetDecomps 85 3 hR) := by
  have hr_p : 2 ^ 85 ≤ p_secp := by unfold p_secp; norm_num
  have hr_norm : 3 * (2 ^ 85) ^ 2 ≤ p_secp := by unfold p_secp; norm_num
  refine qrrMixedGLV_Z_helper (d := 2) (by omega) rfl (by norm_num) (by norm_num) hr_norm hr_p
    (pow_lt_prod_rns hr_p) etp hval hxR_b hyR_b hR havoid abOfC_3
    (fun k x c => L3_eis k x c etp) (L3_eis_modEq etp)
    (fun k x c hx hc => abs_L3_eis_lt_85 hx hc hxR_b hyR_b hval)
    fun k x c => by
      have hc3 := coeff_equiv_eis_m3 beta_secp_cube k (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) etp hval
      simpa [cosetPoint, finCongr, p_secp_int] using hc3

/-- **Exact `#P` Mixed-Coset Partition-Function Theorem (`m = 5, r = 52`).** -/
theorem qrrMixedGLV_5_Z_eq_card_relations (etp : EisensteinTargetPowers p_secp)
    (hval : etp.ValidOn beta_secp)
    (hxR_b : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR_b : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ 52 → (etp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (qrrMixedGLV_5 etp).Z = Nat.card (MixedCosetDecomps 52 5 hR) := by
  have hr_p : 2 ^ 52 ≤ p_secp := by unfold p_secp; norm_num
  have hr_norm : 3 * (2 ^ 52) ^ 2 ≤ p_secp := by unfold p_secp; norm_num
  refine qrrMixedGLV_Z_helper (d := 3) (by omega) rfl (by norm_num) (by norm_num) hr_norm hr_p
    (pow_lt_prod_rns hr_p) etp hval hxR_b hyR_b hR havoid abOfC_5
    (fun k x c => L5_eis k x c etp) (L5_eis_modEq etp)
    (fun k x c hx hc => abs_L5_eis_lt_52 hx hc hxR_b hyR_b hval)
    fun k x c => by
      have hc5 := coeff_equiv_eis_m5 beta_secp_cube k (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) etp hval
      simpa [cosetPoint, finCongr, p_secp_int] using hc5

/-- **Exact `#P` Mixed-Coset Partition-Function Theorem (`m = 5, r = 51`, 1-bit compressed).** -/
theorem qrrMixedGLV_5_51_Z_eq_card_relations (etp : EisensteinTargetPowers p_secp)
    (hval : etp.ValidOn beta_secp)
    (hxR_b : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR_b : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ 51 → (etp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (qrrMixedGLV_5_51 etp).Z = Nat.card (MixedCosetDecomps 51 5 hR) := by
  have hr_p : 2 ^ 51 ≤ p_secp := by unfold p_secp; norm_num
  have hr_norm : 3 * (2 ^ 51) ^ 2 ≤ p_secp := by unfold p_secp; norm_num
  refine qrrMixedGLV_Z_helper (d := 3) (by omega) rfl (by norm_num) (by norm_num) hr_norm hr_p
    (pow_lt_prod_rns hr_p) etp hval hxR_b hyR_b hR havoid abOfC_5
    (fun k x c => L5_eis k x c etp) (L5_eis_modEq etp)
    (fun k x c hx hc => abs_L5_eis_lt_51 hx hc hxR_b hyR_b hval)
    fun k x c => by
      have hc5 := coeff_equiv_eis_m5 beta_secp_cube k (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) etp hval
      simpa [cosetPoint, finCongr, p_secp_int] using hc5

/-- **Exact `#P` Mixed-Coset Partition-Function Theorem (`m = 7, r = 37`).** -/
theorem qrrMixedGLV_7_Z_eq_card_relations (etp : EisensteinTargetPowers p_secp)
    (hval : etp.ValidOn beta_secp)
    (hxR_b : 0 ≤ etp.xR ∧ etp.xR < p_secp_int) (hyR_b : 0 ≤ etp.yR ∧ etp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (etp.xR : ZMod p_secp) (etp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ 37 → (etp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (qrrMixedGLV_7 etp).Z = Nat.card (MixedCosetDecomps 37 7 hR) := by
  have hr_p : 2 ^ 37 ≤ p_secp := by unfold p_secp; norm_num
  have hr_norm : 3 * (2 ^ 37) ^ 2 ≤ p_secp := by unfold p_secp; norm_num
  refine qrrMixedGLV_Z_helper (d := 4) (by omega) rfl (by norm_num) (by norm_num) hr_norm hr_p
    (pow_lt_prod_rns hr_p) etp hval hxR_b hyR_b hR havoid abOfC_7
    (fun k x c => L7_eis k x c etp) (L7_eis_modEq etp)
    (fun k x c hx hc => abs_L7_eis_lt_37 hx hc hxR_b hyR_b hval)
    fun k x c => by
      have hc7 := coeff_equiv_eis_m7 beta_secp_cube k (fun i => (x i : ℤ)) (fun i => (c i : ℤ)) etp hval
      simpa [cosetPoint, finCongr, p_secp_int] using hc7

end MixedCosetBTN

end QRR

