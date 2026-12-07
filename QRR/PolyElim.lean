import QRR.Soundness
import Mathlib.Data.ZMod.Basic

/-!
# Lemma 3.1: Explicit Quadratic Integer Equations for `m = 3, 5, 7`

This module defines the explicit integer coefficient systems `L3`, `L5`, `L7` (with pre-reduced
target powers `TargetPowers p`) and proves exact coefficient-wise equivalence (`coeff_equiv_m3`,
`coeff_equiv_m5`, `coeff_equiv_m7`): over `ZMod p`, conditions `(H1)` and `(H2)` hold for the
monic pair `(P, Q)` determined by `c_0, ..., c_{m-1}` if and only if `(p : ℤ) ∣ L_k` for every
`k ∈ {R, 0, ..., m}`.
-/

namespace QRR

open Polynomial

/-- Pre-reduced target powers modulo `p` for `R = (xR, yR)`. -/
structure TargetPowers (p : ℕ) where
  xR : ℤ
  yR : ℤ
  xR2 : ℤ := (xR ^ 2) % p
  xR3 : ℤ := (xR ^ 3) % p
  xR4 : ℤ := (xR ^ 4) % p
  xRyR : ℤ := (xR * yR) % p
  xR2yR : ℤ := (xR ^ 2 * yR) % p

namespace TargetPowers

def ofPoint (p : ℕ) (xR yR : ℤ) : TargetPowers p :=
  { xR := xR
    yR := yR
    xR2 := (xR ^ 2) % p
    xR3 := (xR ^ 3) % p
    xR4 := (xR ^ 4) % p
    xRyR := (xR * yR) % p
    xR2yR := (xR ^ 2 * yR) % p }

/-- Predicate asserting that `tp`'s pre-reduced fields match `(xR^j, xR^j * yR) mod p`. -/
def Valid {p : ℕ} (tp : TargetPowers p) : Prop :=
  tp.xR2 = (tp.xR ^ 2) % p ∧
  tp.xR3 = (tp.xR ^ 3) % p ∧
  tp.xR4 = (tp.xR ^ 4) % p ∧
  tp.xRyR = (tp.xR * tp.yR) % p ∧
  tp.xR2yR = (tp.xR ^ 2 * tp.yR) % p

lemma ofPoint_valid (p : ℕ) (xR yR : ℤ) : (TargetPowers.ofPoint p xR yR).Valid :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma xR2_cast {p : ℕ} (tp : TargetPowers p)
    (h2 : tp.xR2 = (tp.xR ^ 2) % p) : ((tp.xR2 : ℤ) : ZMod p) = (tp.xR : ZMod p) ^ 2 := by
  rw [h2, ZMod.intCast_mod]; push_cast; rfl

lemma xR3_cast {p : ℕ} (tp : TargetPowers p)
    (h3 : tp.xR3 = (tp.xR ^ 3) % p) : ((tp.xR3 : ℤ) : ZMod p) = (tp.xR : ZMod p) ^ 3 := by
  rw [h3, ZMod.intCast_mod]; push_cast; rfl

lemma xR4_cast {p : ℕ} (tp : TargetPowers p)
    (h4 : tp.xR4 = (tp.xR ^ 4) % p) : ((tp.xR4 : ℤ) : ZMod p) = (tp.xR : ZMod p) ^ 4 := by
  rw [h4, ZMod.intCast_mod]; push_cast; rfl

lemma xRyR_cast {p : ℕ} (tp : TargetPowers p)
    (hxy : tp.xRyR = (tp.xR * tp.yR) % p) :
    ((tp.xRyR : ℤ) : ZMod p) = (tp.xR : ZMod p) * (tp.yR : ZMod p) := by
  rw [hxy, ZMod.intCast_mod]; push_cast; rfl

lemma xR2yR_cast {p : ℕ} (tp : TargetPowers p)
    (hx2y : tp.xR2yR = (tp.xR ^ 2 * tp.yR) % p) :
    ((tp.xR2yR : ℤ) : ZMod p) = (tp.xR : ZMod p) ^ 2 * (tp.yR : ZMod p) := by
  rw [hx2y, ZMod.intCast_mod]; push_cast; rfl

end TargetPowers

/-! ## Elementary Symmetric Polynomials for `m = 3, 5, 7` -/

section ElemSym

variable {R : Type*} [CommRing R]

def esym3_1 (x : Fin 3 → R) : R := x 0 + x 1 + x 2
def esym3_2 (x : Fin 3 → R) : R := x 0 * x 1 + x 0 * x 2 + x 1 * x 2
def esym3_3 (x : Fin 3 → R) : R := x 0 * x 1 * x 2

lemma prod_X_sub_C_3 (x : Fin 3 → R) :
    (∏ i : Fin 3, (X - C (x i))) =
      X ^ 3 - C (esym3_1 x) * X ^ 2 + C (esym3_2 x) * X - C (esym3_3 x) := by
  rw [Fin.prod_univ_three]
  unfold esym3_1 esym3_2 esym3_3
  simp only [map_add, map_mul]
  ring

def esym5_1 (x : Fin 5 → R) : R :=
  x 0 + x 1 + x 2 + x 3 + x 4

def esym5_2 (x : Fin 5 → R) : R :=
  x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 0 * x 4 +
  x 1 * x 2 + x 1 * x 3 + x 1 * x 4 +
  x 2 * x 3 + x 2 * x 4 +
  x 3 * x 4

def esym5_3 (x : Fin 5 → R) : R :=
  x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3 + x 0 * x 2 * x 4 +
  x 0 * x 3 * x 4 + x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 + x 2 * x 3 * x 4

def esym5_4 (x : Fin 5 → R) : R :=
  x 0 * x 1 * x 2 * x 3 + x 0 * x 1 * x 2 * x 4 + x 0 * x 1 * x 3 * x 4 +
  x 0 * x 2 * x 3 * x 4 + x 1 * x 2 * x 3 * x 4

def esym5_5 (x : Fin 5 → R) : R :=
  x 0 * x 1 * x 2 * x 3 * x 4

lemma prod_X_sub_C_5 (x : Fin 5 → R) :
    (∏ i : Fin 5, (X - C (x i))) =
      X ^ 5 - C (esym5_1 x) * X ^ 4 + C (esym5_2 x) * X ^ 3 -
      C (esym5_3 x) * X ^ 2 + C (esym5_4 x) * X - C (esym5_5 x) := by
  rw [Fin.prod_univ_five]
  unfold esym5_1 esym5_2 esym5_3 esym5_4 esym5_5
  simp only [map_add, map_mul]
  ring

/-- 7-variable elementary symmetric polynomials defined explicitly over any `CommRing`. -/
def esym7_1 (x : Fin 7 → R) : R :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6

def esym7_2 (x : Fin 7 → R) : R :=
  (x 0 + x 1 + x 2) * (x 3 + x 4 + x 5 + x 6) +
  (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
  (x 3 * x 4 + x 3 * x 5 + x 3 * x 6 + x 4 * x 5 + x 4 * x 6 + x 5 * x 6)

def esym7_3 (x : Fin 7 → R) : R :=
  (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) * (x 3 + x 4 + x 5 + x 6) +
  (x 0 + x 1 + x 2) * (x 3 * x 4 + x 3 * x 5 + x 3 * x 6 + x 4 * x 5 + x 4 * x 6 + x 5 * x 6) +
  (x 0 * x 1 * x 2) +
  (x 3 * x 4 * x 5 + x 3 * x 4 * x 6 + x 3 * x 5 * x 6 + x 4 * x 5 * x 6)

def esym7_4 (x : Fin 7 → R) : R :=
  (x 0 * x 1 * x 2) * (x 3 + x 4 + x 5 + x 6) +
  (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) *
    (x 3 * x 4 + x 3 * x 5 + x 3 * x 6 + x 4 * x 5 + x 4 * x 6 + x 5 * x 6) +
  (x 0 + x 1 + x 2) * (x 3 * x 4 * x 5 + x 3 * x 4 * x 6 + x 3 * x 5 * x 6 + x 4 * x 5 * x 6) +
  (x 3 * x 4 * x 5 * x 6)

def esym7_5 (x : Fin 7 → R) : R :=
  (x 0 * x 1 * x 2) * (x 3 * x 4 + x 3 * x 5 + x 3 * x 6 + x 4 * x 5 + x 4 * x 6 + x 5 * x 6) +
  (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) *
    (x 3 * x 4 * x 5 + x 3 * x 4 * x 6 + x 3 * x 5 * x 6 + x 4 * x 5 * x 6) +
  (x 0 + x 1 + x 2) * (x 3 * x 4 * x 5 * x 6)

def esym7_6 (x : Fin 7 → R) : R :=
  (x 0 * x 1 * x 2) * (x 3 * x 4 * x 5 + x 3 * x 4 * x 6 + x 3 * x 5 * x 6 + x 4 * x 5 * x 6) +
  (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) * (x 3 * x 4 * x 5 * x 6)

def esym7_7 (x : Fin 7 → R) : R :=
  x 0 * x 1 * x 2 * x 3 * x 4 * x 5 * x 6

lemma prod_X_sub_C_7 (x : Fin 7 → R) :
    (∏ i : Fin 7, (X - C (x i))) =
      X ^ 7 - C (esym7_1 x) * X ^ 6 + C (esym7_2 x) * X ^ 5 -
      C (esym7_3 x) * X ^ 4 + C (esym7_4 x) * X ^ 3 -
      C (esym7_5 x) * X ^ 2 + C (esym7_6 x) * X - C (esym7_7 x) := by
  rw [Fin.prod_univ_seven]
  unfold esym7_1 esym7_2 esym7_3 esym7_4 esym7_5 esym7_6 esym7_7
  simp only [map_add, map_mul]
  ring

lemma map_esym3_1 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 3 → R) :
    f (esym3_1 x) = esym3_1 (fun i => f (x i)) := by
  unfold esym3_1; simp [map_add]

lemma map_esym3_2 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 3 → R) :
    f (esym3_2 x) = esym3_2 (fun i => f (x i)) := by
  unfold esym3_2; simp [map_add, map_mul]

lemma map_esym3_3 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 3 → R) :
    f (esym3_3 x) = esym3_3 (fun i => f (x i)) := by
  unfold esym3_3; simp [map_mul]

lemma map_esym5_1 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 5 → R) :
    f (esym5_1 x) = esym5_1 (fun i => f (x i)) := by
  unfold esym5_1; simp [map_add]

lemma map_esym5_2 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 5 → R) :
    f (esym5_2 x) = esym5_2 (fun i => f (x i)) := by
  unfold esym5_2; simp [map_add, map_mul]

lemma map_esym5_3 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 5 → R) :
    f (esym5_3 x) = esym5_3 (fun i => f (x i)) := by
  unfold esym5_3; simp [map_add, map_mul]

lemma map_esym5_4 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 5 → R) :
    f (esym5_4 x) = esym5_4 (fun i => f (x i)) := by
  unfold esym5_4; simp [map_add, map_mul]

lemma map_esym5_5 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 5 → R) :
    f (esym5_5 x) = esym5_5 (fun i => f (x i)) := by
  unfold esym5_5; simp [map_mul]

lemma map_esym7_1 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 7 → R) :
    f (esym7_1 x) = esym7_1 (fun i => f (x i)) := by
  unfold esym7_1; simp [map_add]

lemma map_esym7_2 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 7 → R) :
    f (esym7_2 x) = esym7_2 (fun i => f (x i)) := by
  unfold esym7_2; simp [map_add, map_mul]

lemma map_esym7_3 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 7 → R) :
    f (esym7_3 x) = esym7_3 (fun i => f (x i)) := by
  unfold esym7_3; simp [map_add, map_mul]

lemma map_esym7_4 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 7 → R) :
    f (esym7_4 x) = esym7_4 (fun i => f (x i)) := by
  unfold esym7_4; simp [map_add, map_mul]

lemma map_esym7_5 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 7 → R) :
    f (esym7_5 x) = esym7_5 (fun i => f (x i)) := by
  unfold esym7_5; simp [map_add, map_mul]

lemma map_esym7_6 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 7 → R) :
    f (esym7_6 x) = esym7_6 (fun i => f (x i)) := by
  unfold esym7_6; simp [map_add, map_mul]

lemma map_esym7_7 {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 7 → R) :
    f (esym7_7 x) = esym7_7 (fun i => f (x i)) := by
  unfold esym7_7; simp [map_mul]

lemma esym3_1_intCast {p : ℕ} (x : Fin 3 → ℤ) :
    ((esym3_1 x : ℤ) : ZMod p) = esym3_1 (fun i => (x i : ZMod p)) :=
  map_esym3_1 (Int.castRingHom (ZMod p)) x

lemma esym3_2_intCast {p : ℕ} (x : Fin 3 → ℤ) :
    ((esym3_2 x : ℤ) : ZMod p) = esym3_2 (fun i => (x i : ZMod p)) :=
  map_esym3_2 (Int.castRingHom (ZMod p)) x

lemma esym3_3_intCast {p : ℕ} (x : Fin 3 → ℤ) :
    ((esym3_3 x : ℤ) : ZMod p) = esym3_3 (fun i => (x i : ZMod p)) :=
  map_esym3_3 (Int.castRingHom (ZMod p)) x

lemma esym5_1_intCast {p : ℕ} (x : Fin 5 → ℤ) :
    ((esym5_1 x : ℤ) : ZMod p) = esym5_1 (fun i => (x i : ZMod p)) :=
  map_esym5_1 (Int.castRingHom (ZMod p)) x

lemma esym5_2_intCast {p : ℕ} (x : Fin 5 → ℤ) :
    ((esym5_2 x : ℤ) : ZMod p) = esym5_2 (fun i => (x i : ZMod p)) :=
  map_esym5_2 (Int.castRingHom (ZMod p)) x

lemma esym5_3_intCast {p : ℕ} (x : Fin 5 → ℤ) :
    ((esym5_3 x : ℤ) : ZMod p) = esym5_3 (fun i => (x i : ZMod p)) :=
  map_esym5_3 (Int.castRingHom (ZMod p)) x

lemma esym5_4_intCast {p : ℕ} (x : Fin 5 → ℤ) :
    ((esym5_4 x : ℤ) : ZMod p) = esym5_4 (fun i => (x i : ZMod p)) :=
  map_esym5_4 (Int.castRingHom (ZMod p)) x

lemma esym5_5_intCast {p : ℕ} (x : Fin 5 → ℤ) :
    ((esym5_5 x : ℤ) : ZMod p) = esym5_5 (fun i => (x i : ZMod p)) :=
  map_esym5_5 (Int.castRingHom (ZMod p)) x

lemma esym7_1_intCast {p : ℕ} (x : Fin 7 → ℤ) :
    ((esym7_1 x : ℤ) : ZMod p) = esym7_1 (fun i => (x i : ZMod p)) :=
  map_esym7_1 (Int.castRingHom (ZMod p)) x

lemma esym7_2_intCast {p : ℕ} (x : Fin 7 → ℤ) :
    ((esym7_2 x : ℤ) : ZMod p) = esym7_2 (fun i => (x i : ZMod p)) :=
  map_esym7_2 (Int.castRingHom (ZMod p)) x

lemma esym7_3_intCast {p : ℕ} (x : Fin 7 → ℤ) :
    ((esym7_3 x : ℤ) : ZMod p) = esym7_3 (fun i => (x i : ZMod p)) :=
  map_esym7_3 (Int.castRingHom (ZMod p)) x

lemma esym7_4_intCast {p : ℕ} (x : Fin 7 → ℤ) :
    ((esym7_4 x : ℤ) : ZMod p) = esym7_4 (fun i => (x i : ZMod p)) :=
  map_esym7_4 (Int.castRingHom (ZMod p)) x

lemma esym7_5_intCast {p : ℕ} (x : Fin 7 → ℤ) :
    ((esym7_5 x : ℤ) : ZMod p) = esym7_5 (fun i => (x i : ZMod p)) :=
  map_esym7_5 (Int.castRingHom (ZMod p)) x

lemma esym7_6_intCast {p : ℕ} (x : Fin 7 → ℤ) :
    ((esym7_6 x : ℤ) : ZMod p) = esym7_6 (fun i => (x i : ZMod p)) :=
  map_esym7_6 (Int.castRingHom (ZMod p)) x

lemma esym7_7_intCast {p : ℕ} (x : Fin 7 → ℤ) :
    ((esym7_7 x : ℤ) : ZMod p) = esym7_7 (fun i => (x i : ZMod p)) :=
  map_esym7_7 (Int.castRingHom (ZMod p)) x

end ElemSym

/-! ## Coefficient Bijections Between `c : Fin m → F` and `(a : Fin d → F, b : Fin (d-1) → F)` -/

section CoeffEquiv

def abOfC_3 {F : Type*} : (Fin 3 → F) ≃ (Fin 2 → F) × (Fin 1 → F) where
  toFun c := (![c 0, c 1], ![c 2])
  invFun ab := ![ab.1 0, ab.1 1, ab.2 0]
  left_inv c := by ext i; fin_cases i <;> rfl
  right_inv ab := by ext1 <;> (ext i; fin_cases i <;> rfl)

def abOfC_5 {F : Type*} : (Fin 5 → F) ≃ (Fin 3 → F) × (Fin 2 → F) where
  toFun c := (![c 0, c 1, c 3], ![c 2, c 4])
  invFun ab := ![ab.1 0, ab.1 1, ab.2 0, ab.1 2, ab.2 1]
  left_inv c := by ext i; fin_cases i <;> rfl
  right_inv ab := by ext1 <;> (ext i; fin_cases i <;> rfl)

def abOfC_7 {F : Type*} : (Fin 7 → F) ≃ (Fin 4 → F) × (Fin 3 → F) where
  toFun c := (![c 0, c 1, c 3, c 5], ![c 2, c 4, c 6])
  invFun ab := ![ab.1 0, ab.1 1, ab.2 0, ab.1 2, ab.2 1, ab.1 3, ab.2 2]
  left_inv c := by ext i; fin_cases i <;> rfl
  right_inv ab := by ext1 <;> (ext i; fin_cases i <;> rfl)

lemma P_poly_3 {R : Type*} [CommRing R] (c : Fin 3 → R) :
    P_poly (abOfC_3 c).1 = X ^ 2 + C (c 1) * X + C (c 0) := by
  unfold P_poly abOfC_3
  rw [Fin.sum_univ_two]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma Q_poly_3 {R : Type*} [CommRing R] (c : Fin 3 → R) :
    Q_poly (d := 2) (abOfC_3 c).2 = C (c 2) := by
  unfold Q_poly abOfC_3
  rw [Fin.sum_univ_one]
  simp

lemma P_poly_5 {R : Type*} [CommRing R] (c : Fin 5 → R) :
    P_poly (abOfC_5 c).1 = X ^ 3 + C (c 3) * X ^ 2 + C (c 1) * X + C (c 0) := by
  unfold P_poly abOfC_5
  rw [Fin.sum_univ_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma Q_poly_5 {R : Type*} [CommRing R] (c : Fin 5 → R) :
    Q_poly (d := 3) (abOfC_5 c).2 = C (c 4) * X + C (c 2) := by
  unfold Q_poly abOfC_5
  rw [Fin.sum_univ_two]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma P_poly_7 {R : Type*} [CommRing R] (c : Fin 7 → R) :
    P_poly (abOfC_7 c).1 = X ^ 4 + C (c 5) * X ^ 3 + C (c 3) * X ^ 2 + C (c 1) * X + C (c 0) := by
  unfold P_poly abOfC_7
  rw [Fin.sum_univ_four]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma Q_poly_7 {R : Type*} [CommRing R] (c : Fin 7 → R) :
    Q_poly (d := 4) (abOfC_7 c).2 = C (c 6) * X ^ 2 + C (c 4) * X + C (c 2) := by
  unfold Q_poly abOfC_7
  rw [Fin.sum_univ_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end CoeffEquiv

/-! ## Explicit Quadratic Integer Equations `L3`, `L5`, `L7` (Section 3) -/

/-- Case A (`m = 3`): 5 quadratic equations indexed by `Fin 5`:
`0 ↦ L_R, 1 ↦ L_3, 2 ↦ L_2, 3 ↦ L_1, 4 ↦ L_0`. -/
def L3 {p : ℕ} (x c : Fin 3 → ℤ) (tp : TargetPowers p) : Fin 5 → ℤ
  | 0 => c 0 + tp.xR * c 1 - tp.yR * c 2 + tp.xR2
  | 1 => 2 * c 1 - c 2 ^ 2 + esym3_1 x + tp.xR
  | 2 => c 1 ^ 2 + 2 * c 0 - esym3_2 x - tp.xR * esym3_1 x
  | 3 => 2 * c 1 * c 0 + esym3_3 x + tp.xR * esym3_2 x
  | 4 => c 0 ^ 2 - 7 * c 2 ^ 2 - tp.xR * esym3_3 x

/-- Case B (`m = 5`): 7 quadratic equations indexed by `Fin 7`:
`0 ↦ L_R, 1 ↦ L_5, 2 ↦ L_4, 3 ↦ L_3, 4 ↦ L_2, 5 ↦ L_1, 6 ↦ L_0`. -/
def L5 {p : ℕ} (x c : Fin 5 → ℤ) (tp : TargetPowers p) : Fin 7 → ℤ
  | 0 => c 0 + tp.xR * c 1 - tp.yR * c 2 + tp.xR2 * c 3 - tp.xRyR * c 4 + tp.xR3
  | 1 => 2 * c 3 - c 4 ^ 2 + esym5_1 x + tp.xR
  | 2 => c 3 ^ 2 + 2 * c 1 - 2 * c 4 * c 2 - esym5_2 x - tp.xR * esym5_1 x
  | 3 => 2 * c 3 * c 1 + 2 * c 0 - c 2 ^ 2 + esym5_3 x + tp.xR * esym5_2 x
  | 4 => c 1 ^ 2 + 2 * c 3 * c 0 - 7 * c 4 ^ 2 - esym5_4 x - tp.xR * esym5_3 x
  | 5 => 2 * c 1 * c 0 - 14 * c 4 * c 2 + esym5_5 x + tp.xR * esym5_4 x
  | 6 => c 0 ^ 2 - 7 * c 2 ^ 2 - tp.xR * esym5_5 x

/-- Case C (`m = 7`): 9 quadratic equations indexed by `Fin 9`:
`0 ↦ L_R, 1 ↦ L_7, 2 ↦ L_6, 3 ↦ L_5, 4 ↦ L_4, 5 ↦ L_3, 6 ↦ L_2, 7 ↦ L_1, 8 ↦ L_0`. -/
def L7 {p : ℕ} (x c : Fin 7 → ℤ) (tp : TargetPowers p) : Fin 9 → ℤ
  | 0 => c 0 + tp.xR * c 1 - tp.yR * c 2 + tp.xR2 * c 3 - tp.xRyR * c 4 +
      tp.xR3 * c 5 - tp.xR2yR * c 6 + tp.xR4
  | 1 => 2 * c 5 - c 6 ^ 2 + esym7_1 x + tp.xR
  | 2 => c 5 ^ 2 + 2 * c 3 - 2 * c 6 * c 4 - esym7_2 x - tp.xR * esym7_1 x
  | 3 => 2 * c 5 * c 3 + 2 * c 1 - c 4 ^ 2 - 2 * c 6 * c 2 + esym7_3 x + tp.xR * esym7_2 x
  | 4 => c 3 ^ 2 + 2 * c 5 * c 1 + 2 * c 0 - 2 * c 4 * c 2 - 7 * c 6 ^ 2 -
      esym7_4 x - tp.xR * esym7_3 x
  | 5 => 2 * c 3 * c 1 + 2 * c 5 * c 0 - c 2 ^ 2 - 14 * c 6 * c 4 + esym7_5 x + tp.xR * esym7_4 x
  | 6 => c 1 ^ 2 + 2 * c 3 * c 0 - 7 * c 4 ^ 2 - 14 * c 6 * c 2 - esym7_6 x - tp.xR * esym7_5 x
  | 7 => 2 * c 1 * c 0 - 14 * c 4 * c 2 + esym7_7 x + tp.xR * esym7_6 x
  | 8 => c 0 ^ 2 - 7 * c 2 ^ 2 - tp.xR * esym7_7 x

/-! ## Lemma 3.1 (Coefficient Equivalence in `ZMod p`) -/

private lemma zmod_poly_ext_3 {p : ℕ} (A0 A1 A2 A3 : ZMod p) :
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

private lemma zmod_poly_ext_5 {p : ℕ} (A0 A1 A2 A3 A4 A5 : ZMod p) :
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

private lemma zmod_poly_ext_7 {p : ℕ} (A0 A1 A2 A3 A4 A5 A6 A7 : ZMod p) :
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

/-- **Lemma 3.1 (`m = 3` Coefficient Equivalence).** -/
theorem coeff_equiv_m3 {p : ℕ} (x c : Fin 3 → ℤ) (tp : TargetPowers p) (hval : tp.Valid) :
    let xm : Fin 3 → ZMod p := fun i => (x i : ZMod p)
    let cm : Fin 3 → ZMod p := fun i => (c i : ZMod p)
    let ab := abOfC_3 cm
    H1 (P_poly ab.1) (Q_poly (d := 2) ab.2) (tp.xR : ZMod p) (tp.yR : ZMod p) ∧
      H2 (P_poly ab.1) (Q_poly (d := 2) ab.2) (tp.xR : ZMod p) xm ↔
      ∀ k : Fin 5, (p : ℤ) ∣ L3 x c tp k := by
  intro xm cm ab
  rcases hval with ⟨hx2, _hx3, _hx4, _hxy, _hx2y⟩
  have hH1_cast : H1 (P_poly ab.1) (Q_poly (d := 2) ab.2) (tp.xR : ZMod p) (tp.yR : ZMod p) ↔
      ((L3 x c tp 0 : ℤ) : ZMod p) = 0 := by
    unfold H1 L3
    rw [P_poly_3, Q_poly_3]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, cm]
    push_cast
    rw [tp.xR2_cast hx2]
    have heq : (c 0 : ZMod p) + (tp.xR : ZMod p) * (c 1 : ZMod p) -
        (tp.yR : ZMod p) * (c 2 : ZMod p) + (tp.xR : ZMod p) ^ 2 =
        ((tp.xR : ZMod p) ^ 2 + (c 1 : ZMod p) * (tp.xR : ZMod p) + (c 0 : ZMod p) -
          (c 2 : ZMod p) * (tp.yR : ZMod p)) := by ring
    rw [heq]
  have hH2_cast : H2 (P_poly ab.1) (Q_poly (d := 2) ab.2) (tp.xR : ZMod p) xm ↔
      ((L3 x c tp 1 : ℤ) : ZMod p) = 0 ∧
      ((L3 x c tp 2 : ℤ) : ZMod p) = 0 ∧
      ((L3 x c tp 3 : ℤ) : ZMod p) = 0 ∧
      ((L3 x c tp 4 : ℤ) : ZMod p) = 0 := by
    unfold H2 F_poly targetPoly
    rw [sub_eq_zero.symm, P_poly_3, Q_poly_3, prod_X_sub_C_3]
    have hpoly : (X ^ 2 + C (cm 1) * X + C (cm 0)) ^ 2 - (C (cm 2)) ^ 2 * (X ^ 3 + C 7) -
        (X - C (tp.xR : ZMod p)) *
          (X ^ 3 - C (esym3_1 xm) * X ^ 2 + C (esym3_2 xm) * X - C (esym3_3 xm)) =
        C ((L3 x c tp 1 : ℤ) : ZMod p) * X ^ 3 +
        C ((L3 x c tp 2 : ℤ) : ZMod p) * X ^ 2 +
        C ((L3 x c tp 3 : ℤ) : ZMod p) * X +
        C ((L3 x c tp 4 : ℤ) : ZMod p) := by
      unfold L3
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        esym3_1_intCast, esym3_2_intCast, esym3_3_intCast]
      dsimp only [cm, xm]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly, zmod_poly_ext_3]
  rw [hH1_cast, hH2_cast]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ k
    fin_cases k <;> assumption
  · intro hk
    exact ⟨hk 0, hk 1, hk 2, hk 3, hk 4⟩

/-- **Lemma 3.1 (`m = 5` Coefficient Equivalence).** -/
theorem coeff_equiv_m5 {p : ℕ} (x c : Fin 5 → ℤ) (tp : TargetPowers p) (hval : tp.Valid) :
    let xm : Fin 5 → ZMod p := fun i => (x i : ZMod p)
    let cm : Fin 5 → ZMod p := fun i => (c i : ZMod p)
    let ab := abOfC_5 cm
    H1 (P_poly ab.1) (Q_poly (d := 3) ab.2) (tp.xR : ZMod p) (tp.yR : ZMod p) ∧
      H2 (P_poly ab.1) (Q_poly (d := 3) ab.2) (tp.xR : ZMod p) xm ↔
      ∀ k : Fin 7, (p : ℤ) ∣ L5 x c tp k := by
  intro xm cm ab
  rcases hval with ⟨hx2, hx3, _hx4, hxy, _hx2y⟩
  have hH1_cast : H1 (P_poly ab.1) (Q_poly (d := 3) ab.2) (tp.xR : ZMod p) (tp.yR : ZMod p) ↔
      ((L5 x c tp 0 : ℤ) : ZMod p) = 0 := by
    unfold H1 L5
    rw [P_poly_5, Q_poly_5]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, cm]
    push_cast
    rw [tp.xR2_cast hx2, tp.xR3_cast hx3, tp.xRyR_cast hxy]
    have heq : (c 0 : ZMod p) + (tp.xR : ZMod p) * (c 1 : ZMod p) -
        (tp.yR : ZMod p) * (c 2 : ZMod p) + (tp.xR : ZMod p) ^ 2 * (c 3 : ZMod p) -
        (tp.xR : ZMod p) * (tp.yR : ZMod p) * (c 4 : ZMod p) + (tp.xR : ZMod p) ^ 3 =
        ((tp.xR : ZMod p) ^ 3 + (c 3 : ZMod p) * (tp.xR : ZMod p) ^ 2 +
          (c 1 : ZMod p) * (tp.xR : ZMod p) + (c 0 : ZMod p) -
          ((c 4 : ZMod p) * (tp.xR : ZMod p) + (c 2 : ZMod p)) * (tp.yR : ZMod p)) := by ring
    rw [heq]
  have hH2_cast : H2 (P_poly ab.1) (Q_poly (d := 3) ab.2) (tp.xR : ZMod p) xm ↔
      ((L5 x c tp 1 : ℤ) : ZMod p) = 0 ∧
      ((L5 x c tp 2 : ℤ) : ZMod p) = 0 ∧
      ((L5 x c tp 3 : ℤ) : ZMod p) = 0 ∧
      ((L5 x c tp 4 : ℤ) : ZMod p) = 0 ∧
      ((L5 x c tp 5 : ℤ) : ZMod p) = 0 ∧
      ((L5 x c tp 6 : ℤ) : ZMod p) = 0 := by
    unfold H2 F_poly targetPoly
    rw [sub_eq_zero.symm, P_poly_5, Q_poly_5, prod_X_sub_C_5]
    have hpoly : (X ^ 3 + C (cm 3) * X ^ 2 + C (cm 1) * X + C (cm 0)) ^ 2 -
        (C (cm 4) * X + C (cm 2)) ^ 2 * (X ^ 3 + C 7) -
        (X - C (tp.xR : ZMod p)) *
          (X ^ 5 - C (esym5_1 xm) * X ^ 4 + C (esym5_2 xm) * X ^ 3 -
            C (esym5_3 xm) * X ^ 2 + C (esym5_4 xm) * X - C (esym5_5 xm)) =
        C ((L5 x c tp 1 : ℤ) : ZMod p) * X ^ 5 +
        C ((L5 x c tp 2 : ℤ) : ZMod p) * X ^ 4 +
        C ((L5 x c tp 3 : ℤ) : ZMod p) * X ^ 3 +
        C ((L5 x c tp 4 : ℤ) : ZMod p) * X ^ 2 +
        C ((L5 x c tp 5 : ℤ) : ZMod p) * X +
        C ((L5 x c tp 6 : ℤ) : ZMod p) := by
      unfold L5
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        esym5_1_intCast, esym5_2_intCast, esym5_3_intCast, esym5_4_intCast, esym5_5_intCast]
      dsimp only [cm, xm]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly, zmod_poly_ext_5]
  rw [hH1_cast, hH2_cast]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ k
    fin_cases k <;> assumption
  · intro hk
    exact ⟨hk 0, hk 1, hk 2, hk 3, hk 4, hk 5, hk 6⟩

/-- **Lemma 3.1 (`m = 7` Coefficient Equivalence).** -/
theorem coeff_equiv_m7 {p : ℕ} (x c : Fin 7 → ℤ) (tp : TargetPowers p) (hval : tp.Valid) :
    let xm : Fin 7 → ZMod p := fun i => (x i : ZMod p)
    let cm : Fin 7 → ZMod p := fun i => (c i : ZMod p)
    let ab := abOfC_7 cm
    H1 (P_poly ab.1) (Q_poly (d := 4) ab.2) (tp.xR : ZMod p) (tp.yR : ZMod p) ∧
      H2 (P_poly ab.1) (Q_poly (d := 4) ab.2) (tp.xR : ZMod p) xm ↔
      ∀ k : Fin 9, (p : ℤ) ∣ L7 x c tp k := by
  intro xm cm ab
  rcases hval with ⟨hx2, hx3, hx4, hxy, hx2y⟩
  have hH1_cast : H1 (P_poly ab.1) (Q_poly (d := 4) ab.2) (tp.xR : ZMod p) (tp.yR : ZMod p) ↔
      ((L7 x c tp 0 : ℤ) : ZMod p) = 0 := by
    unfold H1 L7
    rw [P_poly_7, Q_poly_7]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, cm]
    push_cast
    rw [tp.xR2_cast hx2, tp.xR3_cast hx3, tp.xR4_cast hx4, tp.xRyR_cast hxy, tp.xR2yR_cast hx2y]
    have heq : (c 0 : ZMod p) + (tp.xR : ZMod p) * (c 1 : ZMod p) -
        (tp.yR : ZMod p) * (c 2 : ZMod p) + (tp.xR : ZMod p) ^ 2 * (c 3 : ZMod p) -
        (tp.xR : ZMod p) * (tp.yR : ZMod p) * (c 4 : ZMod p) + (tp.xR : ZMod p) ^ 3 * (c 5 : ZMod p) -
        (tp.xR : ZMod p) ^ 2 * (tp.yR : ZMod p) * (c 6 : ZMod p) + (tp.xR : ZMod p) ^ 4 =
        ((tp.xR : ZMod p) ^ 4 + (c 5 : ZMod p) * (tp.xR : ZMod p) ^ 3 +
          (c 3 : ZMod p) * (tp.xR : ZMod p) ^ 2 + (c 1 : ZMod p) * (tp.xR : ZMod p) + (c 0 : ZMod p) -
          ((c 6 : ZMod p) * (tp.xR : ZMod p) ^ 2 + (c 4 : ZMod p) * (tp.xR : ZMod p) +
            (c 2 : ZMod p)) * (tp.yR : ZMod p)) := by ring
    rw [heq]
  have hH2_cast : H2 (P_poly ab.1) (Q_poly (d := 4) ab.2) (tp.xR : ZMod p) xm ↔
      ((L7 x c tp 1 : ℤ) : ZMod p) = 0 ∧
      ((L7 x c tp 2 : ℤ) : ZMod p) = 0 ∧
      ((L7 x c tp 3 : ℤ) : ZMod p) = 0 ∧
      ((L7 x c tp 4 : ℤ) : ZMod p) = 0 ∧
      ((L7 x c tp 5 : ℤ) : ZMod p) = 0 ∧
      ((L7 x c tp 6 : ℤ) : ZMod p) = 0 ∧
      ((L7 x c tp 7 : ℤ) : ZMod p) = 0 ∧
      ((L7 x c tp 8 : ℤ) : ZMod p) = 0 := by
    unfold H2 F_poly targetPoly
    rw [sub_eq_zero.symm, P_poly_7, Q_poly_7, prod_X_sub_C_7]
    have hpoly : (X ^ 4 + C (cm 5) * X ^ 3 + C (cm 3) * X ^ 2 + C (cm 1) * X + C (cm 0)) ^ 2 -
        (C (cm 6) * X ^ 2 + C (cm 4) * X + C (cm 2)) ^ 2 * (X ^ 3 + C 7) -
        (X - C (tp.xR : ZMod p)) *
          (X ^ 7 - C (esym7_1 xm) * X ^ 6 + C (esym7_2 xm) * X ^ 5 -
            C (esym7_3 xm) * X ^ 4 + C (esym7_4 xm) * X ^ 3 -
            C (esym7_5 xm) * X ^ 2 + C (esym7_6 xm) * X - C (esym7_7 xm)) =
        C ((L7 x c tp 1 : ℤ) : ZMod p) * X ^ 7 +
        C ((L7 x c tp 2 : ℤ) : ZMod p) * X ^ 6 +
        C ((L7 x c tp 3 : ℤ) : ZMod p) * X ^ 5 +
        C ((L7 x c tp 4 : ℤ) : ZMod p) * X ^ 4 +
        C ((L7 x c tp 5 : ℤ) : ZMod p) * X ^ 3 +
        C ((L7 x c tp 6 : ℤ) : ZMod p) * X ^ 2 +
        C ((L7 x c tp 7 : ℤ) : ZMod p) * X +
        C ((L7 x c tp 8 : ℤ) : ZMod p) := by
      unfold L7
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        esym7_1_intCast, esym7_2_intCast, esym7_3_intCast, esym7_4_intCast, esym7_5_intCast,
        esym7_6_intCast, esym7_7_intCast]
      dsimp only [cm, xm]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly, zmod_poly_ext_7]
  rw [hH1_cast, hH2_cast]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ k
    fin_cases k <;> assumption
  · intro hk
    exact ⟨hk 0, hk 1, hk 2, hk 3, hk 4, hk 5, hk 6, hk 7, hk 8⟩

end QRR
