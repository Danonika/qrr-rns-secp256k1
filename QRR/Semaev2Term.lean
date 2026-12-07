import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 1: Curve Setup and Exact 2-Term Symmetric Semaev Identity (`m = 2`)

This module defines the short Weierstrass curve `secpCurve R : y^2 = x^3 + 7` over any commutative
ring `R`, proves its smoothness criterion (`2, 3, 7 ≠ 0`, satisfied in particular over `ZMod p` for
prime `p > 3, p ≠ 7`), establishes Lemma 1.1 (`S3_eq_symmetric`) via `ring`, and proves Theorem 1.2
(`S3_eq_zero_iff_collinear`): three pairwise distinct `x`-coordinates with on-curve `y_i^2 = x_i^3 + 7`
admit signs `ε_i ∈ {±1}` such that `(x₁, ε₁ y₁) + (x₂, ε₂ y₂) + (x₃, ε₃ y₃) = 0` in `E(F)` if and
only if `e₂^2 - 4 e₁ (e₃ + 7) = 0`.
-/

namespace QRR

open WeierstrassCurve WeierstrassCurve.Affine

/-- The short Weierstrass curve `y^2 = x^3 + 7` over a commutative ring `R`. -/
def secpCurve (R : Type*) [CommRing R] : WeierstrassCurve.Affine R :=
  ⟨0, 0, 0, 0, 7⟩

@[simp]
lemma secpCurve_a₁ (R : Type*) [CommRing R] : (secpCurve R).a₁ = 0 := rfl

@[simp]
lemma secpCurve_a₂ (R : Type*) [CommRing R] : (secpCurve R).a₂ = 0 := rfl

@[simp]
lemma secpCurve_a₃ (R : Type*) [CommRing R] : (secpCurve R).a₃ = 0 := rfl

@[simp]
lemma secpCurve_a₄ (R : Type*) [CommRing R] : (secpCurve R).a₄ = 0 := rfl

@[simp]
lemma secpCurve_a₆ (R : Type*) [CommRing R] : (secpCurve R).a₆ = 7 := rfl

lemma secpCurve_equation_iff {R : Type*} [CommRing R] (x y : R) :
    (secpCurve R).Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [secpCurve_a₁, secpCurve_a₂, secpCurve_a₃, secpCurve_a₄, secpCurve_a₆,
    zero_mul, add_zero]

lemma secpCurve_negY {R : Type*} [CommRing R] (x y : R) :
    (secpCurve R).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

lemma secpCurve_delta (R : Type*) [CommRing R] :
    (secpCurve R).Δ = -21168 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, secpCurve_a₁, secpCurve_a₂,
    secpCurve_a₃, secpCurve_a₄, secpCurve_a₆]
  ring

lemma secpCurve_isElliptic {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h7 : (7 : F) ≠ 0) :
    (secpCurve F).IsElliptic := by
  refine ⟨IsUnit.mk0 (secpCurve F).Δ ?_⟩
  rw [secpCurve_delta]
  have hfac : (-21168 : F) = -((2 : F) ^ 4 * (3 : F) ^ 3 * (7 : F) ^ 2) := by norm_num
  rw [hfac, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3)) (pow_ne_zero 2 h7)

lemma secpCurve_zmod_isElliptic {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp7 : p ≠ 7) :
    (secpCurve (ZMod p)).IsElliptic := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have hp3le : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
    omega
  have h7 : (7 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with rfl | rfl
    · exact Nat.not_prime_one (Fact.out : Nat.Prime 1)
    · exact hp7 rfl
  exact secpCurve_isElliptic (F := ZMod p) h2 h3 h7

/-- First elementary symmetric polynomial `e₁ = x₁ + x₂ + x₃`. -/
def e1_3 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) : R :=
  x₁ + x₂ + x₃

/-- Second elementary symmetric polynomial `e₂ = x₁ x₂ + x₂ x₃ + x₁ x₃`. -/
def e2_3 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) : R :=
  x₁ * x₂ + x₂ * x₃ + x₁ * x₃

/-- Third elementary symmetric polynomial `e₃ = x₁ x₂ x₃`. -/
def e3_3 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) : R :=
  x₁ * x₂ * x₃

/-- The 3-variable Semaev summation polynomial `S₃` for `y^2 = x^3 + 7`. -/
def S3 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * x₁ * x₂ + 14) * x₃ +
    (x₁ * x₂) ^ 2 - 28 * (x₁ + x₂)

/-- **Lemma 1.1 (Polynomial Identity).**
`S₃(x₁, x₂, x₃) = e₂^2 - 4 e₁ (e₃ + 7)` in any commutative ring. -/
theorem S3_eq_symmetric {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    S3 x₁ x₂ x₃ = (e2_3 x₁ x₂ x₃) ^ 2 - 4 * (e1_3 x₁ x₂ x₃) * (e3_3 x₁ x₂ x₃ + 7) := by
  unfold S3 e1_3 e2_3 e3_3
  ring

private lemma line_intersections_on_secp {F : Type*} [Field F] [DecidableEq F]
    {x₁ x₂ x₃ y₁ y₂ y₃ lam mu : F}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy1 : y₁ ^ 2 = x₁ ^ 3 + 7) (hy2 : y₂ ^ 2 = x₂ ^ 3 + 7) (hy3 : y₃ ^ 2 = x₃ ^ 3 + 7)
    (hl1 : y₁ = lam * x₁ + mu) (hl2 : y₂ = lam * x₂ + mu) (hl3 : y₃ = lam * x₃ + mu) :
    (e2_3 x₁ x₂ x₃) ^ 2 - 4 * (e1_3 x₁ x₂ x₃) * (e3_3 x₁ x₂ x₃ + 7) = 0 := by
  have h1 : x₁ ^ 3 + 7 - (lam * x₁ + mu) ^ 2 = 0 := by rw [← hl1, hy1, sub_self]
  have h2 : x₂ ^ 3 + 7 - (lam * x₂ + mu) ^ 2 = 0 := by rw [← hl2, hy2, sub_self]
  have h3 : x₃ ^ 3 + 7 - (lam * x₃ + mu) ^ 2 = 0 := by rw [← hl3, hy3, sub_self]
  have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have h13 : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr hx13
  have h23 : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr hx23
  -- Eliminate `lam^2`, `2*lam*mu`, `mu^2` using Vandermonde relations at x₁, x₂, x₃.
  have h_e1 : lam ^ 2 = e1_3 x₁ x₂ x₃ := by
    have hd12 : (x₁ ^ 3 + 7 - (lam * x₁ + mu) ^ 2) - (x₂ ^ 3 + 7 - (lam * x₂ + mu) ^ 2) = 0 := by
      rw [h1, h2, sub_zero]
    have hd13 : (x₁ ^ 3 + 7 - (lam * x₁ + mu) ^ 2) - (x₃ ^ 3 + 7 - (lam * x₃ + mu) ^ 2) = 0 := by
      rw [h1, h3, sub_zero]
    have q12 : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - lam ^ 2 * (x₁ + x₂) - 2 * lam * mu = 0 := by
      apply mul_left_cancel₀ h12
      linear_combination hd12
    have q13 : x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2 - lam ^ 2 * (x₁ + x₃) - 2 * lam * mu = 0 := by
      apply mul_left_cancel₀ h13
      linear_combination hd13
    have qdiff : (x₂ - x₃) * (x₁ + x₂ + x₃ - lam ^ 2) = 0 := by
      linear_combination q12 - q13
    rcases mul_eq_zero.mp qdiff with hzero | hlin
    · exact (h23 hzero).elim
    · unfold e1_3
      linear_combination -hlin
  have h_e2 : -2 * lam * mu = e2_3 x₁ x₂ x₃ := by
    have hd12 : (x₁ ^ 3 + 7 - (lam * x₁ + mu) ^ 2) - (x₂ ^ 3 + 7 - (lam * x₂ + mu) ^ 2) = 0 := by
      rw [h1, h2, sub_zero]
    have q12 : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - lam ^ 2 * (x₁ + x₂) - 2 * lam * mu = 0 := by
      apply mul_left_cancel₀ h12
      linear_combination hd12
    unfold e2_3
    unfold e1_3 at h_e1
    linear_combination q12 + (x₁ + x₂) * h_e1
  have h_e3 : mu ^ 2 = e3_3 x₁ x₂ x₃ + 7 := by
    unfold e3_3
    unfold e1_3 at h_e1
    unfold e2_3 at h_e2
    have hcub1 : x₁ ^ 3 = (x₁ + x₂ + x₃) * x₁ ^ 2 - (x₁ * x₂ + x₂ * x₃ + x₁ * x₃) * x₁ + x₁ * x₂ * x₃ := by ring
    linear_combination -h1 + hcub1 - x₁ ^ 2 * h_e1 + x₁ * h_e2
  calc
    (e2_3 x₁ x₂ x₃) ^ 2 - 4 * (e1_3 x₁ x₂ x₃) * (e3_3 x₁ x₂ x₃ + 7)
        = (-2 * lam * mu) ^ 2 - 4 * lam ^ 2 * mu ^ 2 := by rw [h_e1, h_e2, h_e3]
    _ = 0 := by ring

private lemma sum_three_points_zero_of_line {F : Type*} [Field F] [DecidableEq F]
    [(secpCurve F).IsElliptic] {x₁ x₂ x₃ y₁ y₂ y₃ lam mu : F}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy1 : y₁ ^ 2 = x₁ ^ 3 + 7) (hy2 : y₂ ^ 2 = x₂ ^ 3 + 7) (hy3 : y₃ ^ 2 = x₃ ^ 3 + 7)
    (hl1 : y₁ = lam * x₁ + mu) (hl2 : y₂ = lam * x₂ + mu) (hl3 : y₃ = lam * x₃ + mu) :
    Point.mk ((secpCurve_equation_iff x₁ y₁).mpr hy1) +
      Point.mk ((secpCurve_equation_iff x₂ y₂).mpr hy2) +
      Point.mk ((secpCurve_equation_iff x₃ y₃).mpr hy3) = 0 := by
  have heq1 : (secpCurve F).Equation x₁ y₁ := (secpCurve_equation_iff x₁ y₁).mpr hy1
  have heq2 : (secpCurve F).Equation x₂ y₂ := (secpCurve_equation_iff x₂ y₂).mpr hy2
  have heq3 : (secpCurve F).Equation x₃ y₃ := (secpCurve_equation_iff x₃ y₃).mpr hy3
  have hns1 : (secpCurve F).Nonsingular x₁ y₁ := equation_iff_nonsingular.mp heq1
  have hns2 : (secpCurve F).Nonsingular x₂ y₂ := equation_iff_nonsingular.mp heq2
  have hns3 : (secpCurve F).Nonsingular x₃ y₃ := equation_iff_nonsingular.mp heq3
  have hslope : (secpCurve F).slope x₁ x₂ y₁ y₂ = lam := by
    rw [slope_of_X_ne hx12, hl1, hl2]
    have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
    field_simp [hne]
    ring
  have hcub : x₃ ^ 3 + 7 - (lam * x₃ + mu) ^ 2 = 0 := by rw [← hl3, hy3, sub_self]
  have hcub1 : x₁ ^ 3 + 7 - (lam * x₁ + mu) ^ 2 = 0 := by rw [← hl1, hy1, sub_self]
  have hcub2 : x₂ ^ 3 + 7 - (lam * x₂ + mu) ^ 2 = 0 := by rw [← hl2, hy2, sub_self]
  have haddX : (secpCurve F).addX x₁ x₂ ((secpCurve F).slope x₁ x₂ y₁ y₂) = x₃ := by
    rw [hslope, WeierstrassCurve.Affine.addX]
    simp only [secpCurve_a₁, secpCurve_a₂, zero_mul, add_zero, sub_zero]
    have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
    have h13 : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr hx13
    have h23 : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr hx23
    have q12 : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - lam ^ 2 * (x₁ + x₂) - 2 * lam * mu = 0 := by
      apply mul_left_cancel₀ h12
      linear_combination hcub1 - hcub2
    have q13 : x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2 - lam ^ 2 * (x₁ + x₃) - 2 * lam * mu = 0 := by
      apply mul_left_cancel₀ h13
      linear_combination hcub1 - hcub
    have qdiff : (x₂ - x₃) * (x₁ + x₂ + x₃ - lam ^ 2) = 0 := by
      linear_combination q12 - q13
    rcases mul_eq_zero.mp qdiff with hzero | hlin
    · exact (h23 hzero).elim
    · linear_combination -hlin
  have haddY : (secpCurve F).addY x₁ x₂ y₁ ((secpCurve F).slope x₁ x₂ y₁ y₂) = -y₃ := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, haddX, hslope, hl1, hl3,
      secpCurve_negY]
    ring
  -- Rewrite Point.mk to Point.some and use add_of_X_ne + add_of_Y_eq.
  change Point.some x₁ y₁ hns1 + Point.some x₂ y₂ hns2 + Point.some x₃ y₃ hns3 = 0
  rw [Point.add_of_X_ne hx12]
  apply Point.add_of_Y_eq
  · exact haddX
  · rw [haddY, secpCurve_negY]

/-- **Theorem 1.2 (Collinearity Characterization for `S₃`).**
Let `x₁, x₂, x₃ ∈ F` be pairwise distinct with `y_i^2 = x_i^3 + 7` on the elliptic curve `secpCurve F`
over a field `F` of characteristic `≠ 2`. There exist signs `ε₁, ε₂, ε₃ ∈ {1, -1}` such that
`(x₁, ε₁ y₁) + (x₂, ε₂ y₂) + (x₃, ε₃ y₃) = 0` in `E(F)` if and only if `S₃(x₁, x₂, x₃) = 0`. -/
theorem S3_eq_zero_iff_collinear {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) [(secpCurve F).IsElliptic]
    {x₁ x₂ x₃ y₁ y₂ y₃ : F}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy1 : y₁ ^ 2 = x₁ ^ 3 + 7) (hy2 : y₂ ^ 2 = x₂ ^ 3 + 7) (hy3 : y₃ ^ 2 = x₃ ^ 3 + 7) :
    (∃ ε₁ ε₂ ε₃ : F,
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ (ε₃ = 1 ∨ ε₃ = -1) ∧
      ∃ (h₁' : (secpCurve F).Equation x₁ (ε₁ * y₁))
        (h₂' : (secpCurve F).Equation x₂ (ε₂ * y₂))
        (h₃' : (secpCurve F).Equation x₃ (ε₃ * y₃)),
        Point.mk h₁' + Point.mk h₂' + Point.mk h₃' = 0) ↔
    S3 x₁ x₂ x₃ = 0 := by
  constructor
  · rintro ⟨ε₁, ε₂, ε₃, hε1, hε2, hε3, h₁', h₂', h₃', hsum⟩
    have hsq1 : (ε₁ * y₁) ^ 2 = x₁ ^ 3 + 7 := (secpCurve_equation_iff _ _).mp h₁'
    have hsq2 : (ε₂ * y₂) ^ 2 = x₂ ^ 3 + 7 := (secpCurve_equation_iff _ _).mp h₂'
    have hsq3 : (ε₃ * y₃) ^ 2 = x₃ ^ 3 + 7 := (secpCurve_equation_iff _ _).mp h₃'
    let P₁ := Point.mk h₁'
    let P₂ := Point.mk h₂'
    let P₃ := Point.mk h₃'
    have hP12 : P₁ + P₂ = -P₃ := eq_neg_of_add_eq_zero_left hsum
    have hns1 : (secpCurve F).Nonsingular x₁ (ε₁ * y₁) := equation_iff_nonsingular.mp h₁'
    have hns2 : (secpCurve F).Nonsingular x₂ (ε₂ * y₂) := equation_iff_nonsingular.mp h₂'
    have hns3 : (secpCurve F).Nonsingular x₃ (ε₃ * y₃) := equation_iff_nonsingular.mp h₃'
    change Point.some x₁ (ε₁ * y₁) hns1 + Point.some x₂ (ε₂ * y₂) hns2 =
      -Point.some x₃ (ε₃ * y₃) hns3 at hP12
    rw [Point.add_of_X_ne hx12, Point.neg_some, Point.some.injEq] at hP12
    rcases hP12 with ⟨hx_eq, hy_eq⟩
    let lam := (secpCurve F).slope x₁ x₂ (ε₁ * y₁) (ε₂ * y₂)
    let mu := (ε₁ * y₁) - lam * x₁
    have hl1 : ε₁ * y₁ = lam * x₁ + mu := by dsimp [mu]; ring
    have hl2 : ε₂ * y₂ = lam * x₂ + mu := by
      dsimp [lam, mu]
      rw [slope_of_X_ne hx12]
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
      field_simp [hne]
      ring
    have hl3 : ε₃ * y₃ = lam * x₃ + mu := by
      rw [secpCurve_negY] at hy_eq
      have haddY : (secpCurve F).addY x₁ x₂ (ε₁ * y₁) lam = -(lam * x₃ + mu) := by
        rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx_eq,
          secpCurve_negY]
        dsimp [mu]
        ring
      have hneg : -(ε₃ * y₃) = -(lam * x₃ + mu) := by
        calc
          -(ε₃ * y₃) = (secpCurve F).addY x₁ x₂ (ε₁ * y₁) lam := hy_eq.symm
          _ = -(lam * x₃ + mu) := haddY
      exact neg_inj.mp hneg
    rw [S3_eq_symmetric]
    exact line_intersections_on_secp hx12 hx13 hx23 hsq1 hsq2 hsq3 hl1 hl2 hl3
  · intro hS3
    rw [S3_eq_symmetric] at hS3
    have hline : ∃ lam mu : F,
        (lam * x₁ + mu) ^ 2 = y₁ ^ 2 ∧
        (lam * x₂ + mu) ^ 2 = y₂ ^ 2 ∧
        (lam * x₃ + mu) ^ 2 = y₃ ^ 2 := by
      by_cases he1 : e1_3 x₁ x₂ x₃ = 0
      · have he2 : e2_3 x₁ x₂ x₃ = 0 := by
          rw [he1, mul_zero, zero_mul, sub_zero] at hS3
          exact sq_eq_zero_iff.mp hS3
        have hc1 : x₁ ^ 3 = e3_3 x₁ x₂ x₃ := by
          unfold e1_3 at he1; unfold e2_3 at he2; unfold e3_3
          linear_combination x₁ ^ 2 * he1 - x₁ * he2
        have hc2 : x₂ ^ 3 = e3_3 x₁ x₂ x₃ := by
          unfold e1_3 at he1; unfold e2_3 at he2; unfold e3_3
          linear_combination x₂ ^ 2 * he1 - x₂ * he2
        have hc3 : x₃ ^ 3 = e3_3 x₁ x₂ x₃ := by
          unfold e1_3 at he1; unfold e2_3 at he2; unfold e3_3
          linear_combination x₃ ^ 2 * he1 - x₃ * he2
        refine ⟨0, y₁, ?_, ?_, ?_⟩
        · ring
        · rw [zero_mul, zero_add, hy1, hy2, hc1, hc2]
        · rw [zero_mul, zero_add, hy1, hy3, hc1, hc3]
      · have he3_eq : e3_3 x₁ x₂ x₃ + 7 = (e2_3 x₁ x₂ x₃) ^ 2 / (4 * e1_3 x₁ x₂ x₃) := by
          have h4e1 : 4 * e1_3 x₁ x₂ x₃ ≠ 0 := mul_ne_zero (by
            have : (4 : F) = 2 * 2 := by norm_num
            rw [this]
            exact mul_ne_zero h2 h2) he1
          apply eq_div_of_mul_eq h4e1
          linear_combination -hS3
        have h_sq : ∀ x y : F, (x - x₁) * (x - x₂) * (x - x₃) = 0 → y ^ 2 = x ^ 3 + 7 →
            y ^ 2 = e1_3 x₁ x₂ x₃ * (x - e2_3 x₁ x₂ x₃ / (2 * e1_3 x₁ x₂ x₃)) ^ 2 := by
          intro x y hroot hy
          have hcub : x ^ 3 = e1_3 x₁ x₂ x₃ * x ^ 2 - e2_3 x₁ x₂ x₃ * x + e3_3 x₁ x₂ x₃ := by
            unfold e1_3 e2_3 e3_3
            linear_combination hroot
          have h2e1 : 2 * e1_3 x₁ x₂ x₃ ≠ 0 := mul_ne_zero h2 he1
          have h4e1 : 4 * e1_3 x₁ x₂ x₃ ≠ 0 := mul_ne_zero (by
            have : (4 : F) = 2 * 2 := by norm_num
            rw [this]
            exact mul_ne_zero h2 h2) he1
          rw [hy, hcub, show e1_3 x₁ x₂ x₃ * x ^ 2 - e2_3 x₁ x₂ x₃ * x + e3_3 x₁ x₂ x₃ + 7 =
            e1_3 x₁ x₂ x₃ * x ^ 2 - e2_3 x₁ x₂ x₃ * x + (e3_3 x₁ x₂ x₃ + 7) by ring, he3_eq]
          have hd_sq : (2 * e1_3 x₁ x₂ x₃) ^ 2 ≠ 0 := pow_ne_zero 2 h2e1
          apply mul_right_cancel₀ hd_sq
          have h_lhs : (e1_3 x₁ x₂ x₃ * x ^ 2 - e2_3 x₁ x₂ x₃ * x +
              e2_3 x₁ x₂ x₃ ^ 2 / (4 * e1_3 x₁ x₂ x₃)) * (2 * e1_3 x₁ x₂ x₃) ^ 2 =
              (2 * e1_3 x₁ x₂ x₃ * x - e2_3 x₁ x₂ x₃) ^ 2 * e1_3 x₁ x₂ x₃ := by
            have h4eq : e2_3 x₁ x₂ x₃ ^ 2 / (4 * e1_3 x₁ x₂ x₃) * (2 * e1_3 x₁ x₂ x₃) ^ 2 =
                e2_3 x₁ x₂ x₃ ^ 2 * e1_3 x₁ x₂ x₃ := by
              rw [show (2 * e1_3 x₁ x₂ x₃) ^ 2 = (4 * e1_3 x₁ x₂ x₃) * e1_3 x₁ x₂ x₃ by ring]
              rw [← mul_assoc, div_mul_cancel₀ _ h4e1]
            linear_combination h4eq
          have h_rhs : e1_3 x₁ x₂ x₃ * (x - e2_3 x₁ x₂ x₃ / (2 * e1_3 x₁ x₂ x₃)) ^ 2 *
              (2 * e1_3 x₁ x₂ x₃) ^ 2 =
              (2 * e1_3 x₁ x₂ x₃ * x - e2_3 x₁ x₂ x₃) ^ 2 * e1_3 x₁ x₂ x₃ := by
            rw [mul_assoc, ← mul_pow, sub_mul, div_mul_cancel₀ _ h2e1]
            ring
          exact h_lhs.trans h_rhs.symm
        have hsq1 := h_sq x₁ y₁ (by ring) hy1
        have hsq2 := h_sq x₂ y₂ (by ring) hy2
        have hsq3 := h_sq x₃ y₃ (by ring) hy3
        let shift := e2_3 x₁ x₂ x₃ / (2 * e1_3 x₁ x₂ x₃)
        have hnonzero_diff : x₁ ≠ shift ∨ x₂ ≠ shift := by
          by_contra hcon
          push Not at hcon
          exact hx12 (hcon.1.trans hcon.2.symm)
        have hex_lam : ∃ lam : F, lam ^ 2 = e1_3 x₁ x₂ x₃ ∧ lam ≠ 0 := by
          rcases hnonzero_diff with hne1 | hne2
          · have hd : x₁ - shift ≠ 0 := sub_ne_zero.mpr hne1
            refine ⟨y₁ / (x₁ - shift), ?_, ?_⟩
            · rw [div_pow, hsq1, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)]
            · intro hlam0
              have hdiv0 : (y₁ / (x₁ - shift)) ^ 2 = 0 := by rw [hlam0]; ring
              rw [div_pow, hsq1, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)] at hdiv0
              exact he1 hdiv0
          · have hd : x₂ - shift ≠ 0 := sub_ne_zero.mpr hne2
            refine ⟨y₂ / (x₂ - shift), ?_, ?_⟩
            · rw [div_pow, hsq2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)]
            · intro hlam0
              have hdiv0 : (y₂ / (x₂ - shift)) ^ 2 = 0 := by rw [hlam0]; ring
              rw [div_pow, hsq2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)] at hdiv0
              exact he1 hdiv0
        rcases hex_lam with ⟨lam, hlam_sq, hlam_ne⟩
        let mu := -(e2_3 x₁ x₂ x₃) / (2 * lam)
        refine ⟨lam, mu, ?_, ?_, ?_⟩
        · rw [hsq1]
          have h2lam : 2 * lam ≠ 0 := mul_ne_zero h2 hlam_ne
          dsimp [mu, shift]
          rw [← hlam_sq]
          field_simp [h2lam, hlam_ne]
          ring
        · rw [hsq2]
          have h2lam : 2 * lam ≠ 0 := mul_ne_zero h2 hlam_ne
          dsimp [mu, shift]
          rw [← hlam_sq]
          field_simp [h2lam, hlam_ne]
          ring
        · rw [hsq3]
          have h2lam : 2 * lam ≠ 0 := mul_ne_zero h2 hlam_ne
          dsimp [mu, shift]
          rw [← hlam_sq]
          field_simp [h2lam, hlam_ne]
          ring
    rcases hline with ⟨lam, mu, hq1, hq2, hq3⟩
    have extract_sign : ∀ x y : F, (lam * x + mu) ^ 2 = y ^ 2 →
        ∃ ε : F, (ε = 1 ∨ ε = -1) ∧ ε * y = lam * x + mu := by
      intro x y hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact ⟨1, Or.inl rfl, by rw [one_mul, hpos]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, hneg]⟩
    rcases extract_sign x₁ y₁ hq1 with ⟨ε₁, hε1, hl1⟩
    rcases extract_sign x₂ y₂ hq2 with ⟨ε₂, hε2, hl2⟩
    rcases extract_sign x₃ y₃ hq3 with ⟨ε₃, hε3, hl3⟩
    have hy1' : (ε₁ * y₁) ^ 2 = x₁ ^ 3 + 7 := by
      rcases hε1 with rfl | rfl <;> simp [hy1]
    have hy2' : (ε₂ * y₂) ^ 2 = x₂ ^ 3 + 7 := by
      rcases hε2 with rfl | rfl <;> simp [hy2]
    have hy3' : (ε₃ * y₃) ^ 2 = x₃ ^ 3 + 7 := by
      rcases hε3 with rfl | rfl <;> simp [hy3]
    refine ⟨ε₁, ε₂, ε₃, hε1, hε2, hε3,
      (secpCurve_equation_iff _ _).mpr hy1',
      (secpCurve_equation_iff _ _).mpr hy2',
      (secpCurve_equation_iff _ _).mpr hy3', ?_⟩
    exact sum_three_points_zero_of_line hx12 hx13 hx23 hy1' hy2' hy3' hl1 hl2 hl3

end QRR
