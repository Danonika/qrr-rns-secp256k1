import QRR.Semaev2Term
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Theorem 2: Exact Quadratic Riemann–Roch Bijection for Any Odd `m = 2d - 1 ≥ 3`

This module formalizes Theorem 2.1 (Soundness, Automatic On-Curve Membership, Completeness,
Uniqueness, and Exact Bijection) for `secpCurve F` (`y^2 = x^3 + 7`) over any field `F` where
`secpCurve F` is elliptic:

Given target affine point `R = (xR, yR) ∈ E(F)` and pairwise distinct `x_1, ..., x_m ∈ F` with
`xR ∉ {x_1, ..., x_m}`, monic pairs `(P, Q)` with `P` monic of degree `d` and `deg Q ≤ d - 2`
satisfying:
  `(H1) P(xR) - Q(xR) * yR = 0`
  `(H2) P(X)^2 - Q(X)^2 * (X^3 + 7) = (X - xR) * ∏ i, (X - x_i)`
are in exact 1-to-1 bijection (`qrr_bijection`) with tuples `(y_1, ..., y_m) ∈ F^m` satisfying
`y_i^2 = x_i^3 + 7` and `∑ i, (x_i, y_i) = R` in `E(F)`, with automatic non-vanishing `Q(x_i) ≠ 0`,
`Q(xR) ≠ 0`, and automatic recovery `y_i = -P(x_i) / Q(x_i)`.
-/

namespace QRR

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Function
open scoped Polynomial.Bivariate nonZeroDivisors

section PolyDefs

variable {R : Type*} [CommRing R]

/-- `P(X) = X^d + ∑_{k < d} a_k X^k` (monic polynomial of degree `d`). -/
noncomputable def P_poly {d : ℕ} (a : Fin d → R) : R[X] :=
  X ^ d + ∑ k : Fin d, C (a k) * X ^ (k : ℕ)

/-- `Q(X) = ∑_{k < d - 1} b_k X^k` (polynomial of degree `≤ d - 2`). -/
noncomputable def Q_poly {d : ℕ} (b : Fin (d - 1) → R) : R[X] :=
  ∑ k : Fin (d - 1), C (b k) * X ^ (k : ℕ)

/-- The quadratic norm polynomial `F(X) = P(X)^2 - Q(X)^2 (X^3 + 7)`. -/
noncomputable def F_poly (P Q : R[X]) : R[X] :=
  P ^ 2 - Q ^ 2 * (X ^ 3 + C 7)

/-- Target root polynomial `(X - xR) * ∏ i, (X - x_i)`. -/
noncomputable def targetPoly {m : ℕ} (xR : R) (x : Fin m → R) : R[X] :=
  (X - C xR) * ∏ i : Fin m, (X - C (x i))

/-- Condition `(H1)`: `P(xR) - Q(xR) * yR = 0`. -/
def H1 (P Q : R[X]) (xR yR : R) : Prop :=
  P.eval xR - Q.eval xR * yR = 0

/-- Condition `(H2)`: `P(X)^2 - Q(X)^2 (X^3 + 7) = (X - xR) * ∏ i, (X - x_i)`. -/
def H2 {m : ℕ} (P Q : R[X]) (xR : R) (x : Fin m → R) : Prop :=
  F_poly P Q = targetPoly xR x

lemma P_poly_coeff_lt {d : ℕ} (a : Fin d → R) {k : ℕ} (hk : k < d) :
    (P_poly a).coeff k = a ⟨k, hk⟩ := by
  rw [P_poly, coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    intro hval
    exact hj (Fin.ext hval.symm)
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

lemma P_poly_coeff_ge {d : ℕ} (a : Fin d → R) {k : ℕ} (hk : d ≤ k) :
    (P_poly a).coeff k = if k = d then 1 else 0 := by
  rw [P_poly, coeff_add, coeff_X_pow, finsetSum_coeff]
  have hzero : (∑ j : Fin d, (C (a j) * X ^ (j : ℕ)).coeff k) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_C_mul_X_pow, ite_eq_right]
    omega
  rw [hzero, add_zero]

lemma P_poly_monic [Nontrivial R] {d : ℕ} (a : Fin d → R) : (P_poly a).Monic := by
  rw [Monic.def, leadingCoeff]
  have hnat : (P_poly a).natDegree = d := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [P_poly_coeff_ge a (Nat.le_of_lt hn), ite_eq_right (Nat.ne_of_gt hn)]
    · apply le_natDegree_of_ne_zero
      rw [P_poly_coeff_ge a le_rfl, ite_eq_left rfl]
      exact one_ne_zero
  rw [hnat, P_poly_coeff_ge a le_rfl, ite_eq_left rfl]

lemma P_poly_natDegree [Nontrivial R] {d : ℕ} (a : Fin d → R) : (P_poly a).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [P_poly_coeff_ge a (Nat.le_of_lt hn), ite_eq_right (Nat.ne_of_gt hn)]
  · apply le_natDegree_of_ne_zero
    rw [P_poly_coeff_ge a le_rfl, ite_eq_left rfl]
    exact one_ne_zero

lemma Q_poly_coeff_lt {d : ℕ} (b : Fin (d - 1) → R) {k : ℕ} (hk : k < d - 1) :
    (Q_poly b).coeff k = b ⟨k, hk⟩ := by
  rw [Q_poly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    intro hval
    exact hj (Fin.ext hval.symm)
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

lemma Q_poly_coeff_ge {d : ℕ} (b : Fin (d - 1) → R) {k : ℕ} (hk : d - 1 ≤ k) :
    (Q_poly b).coeff k = 0 := by
  rw [Q_poly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul_X_pow, ite_eq_right]
  omega

lemma Q_poly_degree_le {d : ℕ} (hd : 2 ≤ d) (b : Fin (d - 1) → R) :
    (Q_poly b).degree ≤ (d - 2 : ℕ) := by
  rw [degree_le_iff_coeff_zero]
  intro k hk
  have hk' : d - 2 < k := WithBot.coe_lt_coe.mp hk
  apply Q_poly_coeff_ge b
  omega

lemma eq_P_poly_of_monic_natDegree [Nontrivial R] {d : ℕ} {P : R[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = d) :
    P = P_poly (fun k : Fin d => P.coeff k.1) := by
  ext n
  by_cases hn : n < d
  · rw [P_poly_coeff_lt _ hn]
  · have hge : d ≤ n := Nat.le_of_not_lt hn
    rw [P_poly_coeff_ge _ hge]
    split_ifs with heq
    · subst heq; rw [← hdeg]; exact hmon.leadingCoeff
    · apply coeff_eq_zero_of_natDegree_lt
      omega

lemma eq_Q_poly_of_degree_le {d : ℕ} (hd : 2 ≤ d) {Q : R[X]}
    (hdeg : Q.degree ≤ (d - 2 : ℕ)) :
    Q = Q_poly (fun k : Fin (d - 1) => Q.coeff k.1) := by
  ext n
  by_cases hn : n < d - 1
  · rw [Q_poly_coeff_lt _ hn]
  · have hge : d - 1 ≤ n := Nat.le_of_not_lt hn
    rw [Q_poly_coeff_ge _ hge]
    apply coeff_eq_zero_of_degree_lt
    have hlt : d - 2 < n := by omega
    exact lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr hlt)

lemma targetPoly_monic {m : ℕ} (xR : R) (x : Fin m → R) : (targetPoly xR x).Monic := by
  unfold targetPoly
  exact (monic_X_sub_C xR).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)

lemma targetPoly_natDegree [Nontrivial R] {m : ℕ} (xR : R) (x : Fin m → R) :
    (targetPoly xR x).natDegree = m + 1 := by
  unfold targetPoly
  rw [natDegree_mul' (by
    rw [Monic.leadingCoeff (monic_X_sub_C xR),
      Monic.leadingCoeff (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _), mul_one]
    exact one_ne_zero)]
  rw [natDegree_X_sub_C, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  omega

end PolyDefs

section CoordinateRingHelpers

open Ideal

variable {F : Type*} [Field F]

lemma secpCurve_norm_smul_basis (P Q : F[X]) :
    Algebra.norm F[X] (P • (1 : (secpCurve F).CoordinateRing) + Q • CoordinateRing.mk (secpCurve F) Y) =
      F_poly P Q := by
  rw [CoordinateRing.norm_smul_basis]
  simp only [secpCurve_a₁, secpCurve_a₂, secpCurve_a₃, secpCurve_a₄, secpCurve_a₆,
    map_zero, zero_mul, mul_zero, add_zero, sub_zero]
  unfold F_poly
  ring

lemma mem_XYIdeal_iff {z w : F} (h : (secpCurve F).Equation z w) (p q : F[X]) :
    p • (1 : (secpCurve F).CoordinateRing) + q • CoordinateRing.mk (secpCurve F) Y ∈
        CoordinateRing.XYIdeal (secpCurve F) z (C w) ↔
      p.eval z + q.eval z * w = 0 := by
  let W := secpCurve F
  obtain ⟨p₁, hp₁⟩ : (X - C z) ∣ (p - C (p.eval z)) := dvd_iff_isRoot.mpr (by simp)
  obtain ⟨q₁, hq₁⟩ : (X - C z) ∣ (q - C (q.eval z)) := dvd_iff_isRoot.mpr (by simp)
  have hsub : p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y -
      C (p.eval z + q.eval z * w) • (1 : W.CoordinateRing) =
      (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) * CoordinateRing.XClass W z +
      C (q.eval z) • CoordinateRing.YClass W (C w) := by
    simp only [CoordinateRing.smul, CoordinateRing.XClass, CoordinateRing.YClass,
      mul_one, ← map_mul, ← map_add, ← map_sub]
    apply congr_arg (CoordinateRing.mk W)
    have h1 : C p = C (C (p.eval z)) + C (X - C z) * C p₁ := by
      have := congr_arg C (eq_add_of_sub_eq' hp₁)
      simpa [map_add, map_mul] using this
    have h2 : C q = C (C (q.eval z)) + C (X - C z) * C q₁ := by
      have := congr_arg C (eq_add_of_sub_eq' hq₁)
      simpa [map_add, map_mul] using this
    rw [h1, h2]
    simp only [map_add, map_mul]
    ring
  have hdiff_mem : p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y -
      C (p.eval z + q.eval z * w) • (1 : W.CoordinateRing) ∈
      CoordinateRing.XYIdeal W z (C w) := by
    rw [hsub]
    refine Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) ?_
    rw [CoordinateRing.smul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  constructor
  · intro hg
    have hc_mem : C (p.eval z + q.eval z * w) • (1 : W.CoordinateRing) ∈
        CoordinateRing.XYIdeal W z (C w) := by
      have hsub2 := Ideal.sub_mem _ hg hdiff_mem
      have heq_sub : (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) -
          (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y -
            C (p.eval z + q.eval z * w) • (1 : W.CoordinateRing)) =
          C (p.eval z + q.eval z * w) • (1 : W.CoordinateRing) := by ring
      rwa [heq_sub] at hsub2
    by_contra hc_ne
    have h1_mem : (1 : W.CoordinateRing) ∈ CoordinateRing.XYIdeal W z (C w) := by
      have hm := Ideal.mul_mem_left (CoordinateRing.XYIdeal W z (C w))
        (C ((p.eval z + q.eval z * w)⁻¹) • (1 : W.CoordinateRing)) hc_mem
      have heq1 : C ((p.eval z + q.eval z * w)⁻¹) • (1 : W.CoordinateRing) *
          (C (p.eval z + q.eval z * w) • (1 : W.CoordinateRing)) = 1 := by
        simp only [CoordinateRing.smul, mul_one, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
      rwa [heq1] at hm
    have hq1 : Ideal.Quotient.mk (CoordinateRing.XYIdeal W z (C w)) 1 = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr h1_mem
    have heq_f : (1 : F) = 0 := by
      simpa only [map_one, map_zero] using congr_arg (CoordinateRing.quotientXYIdealEquiv h) hq1
    exact one_ne_zero heq_f
  · intro heval
    rw [heval, C_0, zero_smul, sub_zero] at hdiff_mem
    exact hdiff_mem

lemma XYIdeal_isCoprime_of_ne {z₁ z₂ w₁ w₂ : F} (hz : z₁ ≠ z₂) :
    IsCoprime (CoordinateRing.XYIdeal (secpCurve F) z₁ (C w₁))
      (CoordinateRing.XYIdeal (secpCurve F) z₂ (C w₂)) := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup]
  let inv := (z₂ - z₁)⁻¹
  have hne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz.symm
  refine ⟨CoordinateRing.mk (secpCurve F) (C (C inv)) *
      CoordinateRing.XClass (secpCurve F) z₁,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
    CoordinateRing.mk (secpCurve F) (C (C (-inv))) *
      CoordinateRing.XClass (secpCurve F) z₂,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), ?_⟩
  simp only [CoordinateRing.XClass, ← map_mul, ← map_add]
  rw [← map_one (CoordinateRing.mk (secpCurve F))]
  apply congr_arg (CoordinateRing.mk (secpCurve F))
  have hpoly : C inv * (X - C z₁) + C (-inv) * (X - C z₂) = (1 : F[X]) := by
    rw [C_neg]
    calc
      C inv * (X - C z₁) + -C inv * (X - C z₂) = C inv * (C z₂ - C z₁) := by ring
      _ = C inv * C (z₂ - z₁) := by rw [C_sub]
      _ = C (inv * (z₂ - z₁)) := by rw [C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hne, C_1]
  rw [hpoly, C_1]

lemma finrank_quotient_prod_XYIdeal {n : ℕ} {z w : Fin n → F}
    (hz : Function.Injective z) (heq : ∀ k, (secpCurve F).Equation (z k) (w k)) :
    Module.finrank F ((secpCurve F).CoordinateRing ⧸
        ∏ k : Fin n, CoordinateRing.XYIdeal (secpCurve F) (z k) (C (w k))) = n := by
  let J : Fin n → Ideal (secpCurve F).CoordinateRing :=
    fun k => CoordinateRing.XYIdeal (secpCurve F) (z k) (C (w k))
  have hpair : Pairwise (IsCoprime on J) := fun i j hij =>
    XYIdeal_isCoprime_of_ne (fun h => hij (hz h))
  have hprod : (∏ k : Fin n, J k) = ⨅ k : Fin n, J k := by
    simpa only [Finset.mem_univ, iInf_pos] using
      Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := J)
        fun i _ j _ hij => hpair hij
  rw [hprod]
  let e1 : ((secpCurve F).CoordinateRing ⧸ ⨅ k : Fin n, J k) ≃+*
      ∀ k : Fin n, (secpCurve F).CoordinateRing ⧸ J k :=
    Ideal.quotientInfRingEquivPiQuotient J hpair
  have he1_F : ∀ c : F, ∀ q, e1 (c • q) = c • e1 q := by
    intro c q
    induction q using Quotient.inductionOn' with
    | _ r =>
      ext k
      simp only [e1, Pi.smul_apply]
      show Ideal.Quotient.mk (J k) (c • r) = c • Ideal.Quotient.mk (J k) r
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
  let l1 : ((secpCurve F).CoordinateRing ⧸ ⨅ k : Fin n, J k) ≃ₗ[F]
      ∀ k : Fin n, (secpCurve F).CoordinateRing ⧸ J k :=
    { e1 with map_smul' := he1_F }
  let l2 : (∀ k : Fin n, (secpCurve F).CoordinateRing ⧸ J k) ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.piCongrRight fun k =>
      (CoordinateRing.quotientXYIdealEquiv (heq k)).toLinearEquiv
  rw [(l1.trans l2).finrank_eq, Module.finrank_fin_fun]

lemma toClass_sum_points [DecidableEq F] [(secpCurve F).IsElliptic]
    {ι : Type*} (s : Finset ι) {z w : ι → F}
    (heq : ∀ k, (secpCurve F).Equation (z k) (w k)) :
    Point.toClass (∑ k ∈ s, Point.mk (heq k)) =
      Additive.ofMul (ClassGroup.mk (secpCurve F).FunctionField
        (∏ k ∈ s, CoordinateRing.XYIdeal' (equation_iff_nonsingular.mp (heq k)))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, map_add, ih, Point.mk, Point.toClass_some,
      map_mul]
    rfl

lemma coordinateRing_isUnit_iff (u : (secpCurve F).CoordinateRing) (hu : IsUnit u) :
    ∃ c : F, c ≠ 0 ∧ u = (C c) • (1 : (secpCurve F).CoordinateRing) := by
  rcases hu with ⟨u_unit, rfl⟩
  rcases CoordinateRing.exists_smul_basis_eq (u_unit : (secpCurve F).CoordinateRing) with ⟨p, q, hpq⟩
  let v : (secpCurve F).CoordinateRing :=
    ((u_unit⁻¹ : (secpCurve F).CoordinateRingˣ) : (secpCurve F).CoordinateRing)
  have huv : (p • (1 : (secpCurve F).CoordinateRing) + q • CoordinateRing.mk (secpCurve F) Y) * v = 1 := by
    rw [hpq]; exact Units.mul_inv u_unit
  have hnorm : Algebra.norm F[X] (p • (1 : (secpCurve F).CoordinateRing) +
      q • CoordinateRing.mk (secpCurve F) Y) * Algebra.norm F[X] v = 1 := by
    rw [← map_mul, huv, map_one]
  have hne : Algebra.norm F[X] (p • 1 + q • CoordinateRing.mk (secpCurve F) Y) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hnorm; exact zero_ne_one hnorm
  have hvne : Algebra.norm F[X] v ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hnorm; exact zero_ne_one hnorm
  have hnat0 : (Algebra.norm F[X] (p • 1 + q • CoordinateRing.mk (secpCurve F) Y)).natDegree = 0 := by
    have hmul := natDegree_mul hne hvne
    rw [hnorm, natDegree_one] at hmul
    omega
  have hdeg0 : (Algebra.norm F[X] (p • 1 + q • CoordinateRing.mk (secpCurve F) Y)).degree = 0 := by
    rw [degree_eq_natDegree hne, hnat0]; rfl
  rw [CoordinateRing.degree_norm_smul_basis] at hdeg0
  have hq0 : q = 0 := by
    by_contra hqne
    have hlt : (0 : WithBot ℕ) < 2 • q.degree + 3 := by
      rw [degree_eq_natDegree hqne, two_nsmul]
      exact_mod_cast (by omega : 0 < q.natDegree + q.natDegree + 3)
    have hge := hlt.trans_le (le_max_right (2 • p.degree) _)
    rw [hdeg0] at hge
    exact lt_irrefl _ hge
  subst hq0
  rw [degree_zero] at hdeg0
  have hpdeg0 : p.degree = 0 := by
    have hzero : 2 • (⊥ : WithBot ℕ) + 3 = ⊥ := by rw [two_nsmul]; rfl
    have hmax : max (2 • p.degree) (2 • (⊥ : WithBot ℕ) + 3) = 2 • p.degree := by
      rw [hzero, max_bot_right]
    rw [hmax] at hdeg0
    have hpne : p ≠ 0 := by
      intro hp0
      rw [hp0, degree_zero, two_nsmul] at hdeg0
      change (⊥ : WithBot ℕ) = (0 : WithBot ℕ) at hdeg0
      exact WithBot.bot_ne_coe hdeg0
    rw [degree_eq_natDegree hpne, two_nsmul] at hdeg0
    have h2n : p.natDegree + p.natDegree = 0 := by exact_mod_cast hdeg0
    rw [degree_eq_natDegree hpne, show p.natDegree = 0 by omega]; rfl
  have hp_eq : p = C (p.coeff 0) := eq_C_of_degree_le_zero hpdeg0.le
  refine ⟨p.coeff 0, ?_, ?_⟩
  · intro hc0
    rw [hc0, C_0] at hp_eq
    rw [hp_eq] at huv
    simp only [zero_smul, add_zero, zero_mul] at huv
    exact zero_ne_one huv
  · calc
      (u_unit : (secpCurve F).CoordinateRing) =
          p • (1 : (secpCurve F).CoordinateRing) + 0 • CoordinateRing.mk (secpCurve F) Y := hpq.symm
      _ = C (p.coeff 0) • (1 : (secpCurve F).CoordinateRing) := by
        nth_rw 1 [hp_eq]
        rw [zero_smul, add_zero]

end CoordinateRingHelpers

private lemma zAll_injective {α : Type*} {m : ℕ} {xR : α} {x : Fin m → α}
    (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i) :
    Function.Injective (Fin.cons xR x) := by
  intro a b hab
  refine Fin.cases (fun b hab => ?_) (fun a' b hab => ?_) a b hab
  · refine Fin.cases (fun _ => rfl) (fun b' h => (hxR b' h).elim) b hab
  · refine Fin.cases (fun h => (hxR a' h.symm).elim)
      (fun b' h => congr_arg Fin.succ (hx_inj h)) b hab

section Theorem2

variable {F : Type*} [Field F]

/-- **Theorem 2.1 (Part 1a: Automatic Non-Vanishing of `Q(x_i)`).**
Under `(H2)`, if `x_1, ..., x_m` are pairwise distinct and `xR ∉ {x_1, ..., x_m}`,
then `Q(x_i) ≠ 0` for every `i`. -/
theorem Q_eval_ne_zero_of_H2 {m : ℕ} {P Q : F[X]} {xR : F} {x : Fin m → F}
    (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i)
    (hH2 : H2 P Q xR x) (i : Fin m) : Q.eval (x i) ≠ 0 := by
  intro hQi
  have hFi : (F_poly P Q).eval (x i) = 0 := by
    rw [hH2, targetPoly, eval_mul, eval_prod]
    have hprod : (∏ j : Fin m, (X - C (x j)).eval (x i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    rw [hprod, mul_zero]
  have hPi_sq : (P.eval (x i)) ^ 2 = 0 := by
    have hfeval : (F_poly P Q).eval (x i) = (P.eval (x i)) ^ 2 -
        (Q.eval (x i)) ^ 2 * ((x i) ^ 3 + 7) := by
      unfold F_poly
      simp [eval_sub, eval_pow, eval_mul, eval_add]
    rw [hQi, zero_pow two_ne_zero, zero_mul, sub_zero] at hfeval
    rw [← hfeval, hFi]
  have hPi : P.eval (x i) = 0 := sq_eq_zero_iff.mp hPi_sq
  have hdP : (X - C (x i)) ∣ P := dvd_iff_isRoot.mpr hPi
  have hdQ : (X - C (x i)) ∣ Q := dvd_iff_isRoot.mpr hQi
  have hdF : (X - C (x i)) ^ 2 ∣ F_poly P Q := by
    rcases hdP with ⟨P', rfl⟩
    rcases hdQ with ⟨Q', rfl⟩
    refine ⟨P' ^ 2 - Q' ^ 2 * (X ^ 3 + C 7), ?_⟩
    unfold F_poly
    ring
  rw [hH2, targetPoly] at hdF
  have hsq : (X - C (x i)) * (X - C (x i)) ∣
      (X - C xR) * ∏ j : Fin m, (X - C (x j)) := by
    rwa [← sq]
  have hsplit : (∏ j : Fin m, (X - C (x j))) =
      (X - C (x i)) * ∏ j ∈ Finset.univ.erase i, (X - C (x j)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [hsplit] at hsq
  have hmul : (X - C (x i)) * (X - C (x i)) ∣
      (X - C (x i)) * ((X - C xR) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))) := by
    rwa [show (X - C xR) * ((X - C (x i)) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))) =
      (X - C (x i)) * ((X - C xR) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))) by ring] at hsq
  have hdiv : (X - C (x i)) ∣
      (X - C xR) * ∏ j ∈ Finset.univ.erase i, (X - C (x j)) :=
    (mul_dvd_mul_iff_left (X_sub_C_ne_zero (x i))).mp hmul
  have hroot := dvd_iff_isRoot.mp hdiv
  rw [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, eval_prod] at hroot
  rcases mul_eq_zero.mp hroot with hx_eq | hprod0
  · exact hxR i (sub_eq_zero.mp hx_eq).symm
  · rw [Finset.prod_eq_zero_iff] at hprod0
    rcases hprod0 with ⟨j, hj, hj0⟩
    simp only [eval_sub, eval_X, eval_C] at hj0
    exact (Finset.ne_of_mem_erase hj) (hx_inj (sub_eq_zero.mp hj0).symm)

/-- **Theorem 2.1 (Part 1b: Automatic Non-Vanishing of `Q(xR)`).**
Under `(H1)` and `(H2)`, if `xR ∉ {x_1, ..., x_m}`, then `Q(xR) ≠ 0`. -/
theorem Q_eval_xR_ne_zero_of_H1_H2 {m : ℕ} {P Q : F[X]} {xR yR : F} {x : Fin m → F}
    (hxR : ∀ i, xR ≠ x i) (hH1 : H1 P Q xR yR) (hH2 : H2 P Q xR x) : Q.eval xR ≠ 0 := by
  intro hQR
  have hPR : P.eval xR = 0 := by
    unfold H1 at hH1
    rw [hQR, zero_mul, sub_zero] at hH1
    exact hH1
  have hdP : (X - C xR) ∣ P := dvd_iff_isRoot.mpr hPR
  have hdQ : (X - C xR) ∣ Q := dvd_iff_isRoot.mpr hQR
  have hdF : (X - C xR) ^ 2 ∣ F_poly P Q := by
    rcases hdP with ⟨P', rfl⟩
    rcases hdQ with ⟨Q', rfl⟩
    refine ⟨P' ^ 2 - Q' ^ 2 * (X ^ 3 + C 7), ?_⟩
    unfold F_poly; ring
  rw [hH2, targetPoly, sq] at hdF
  have hdiv : (X - C xR) ∣ ∏ j : Fin m, (X - C (x j)) :=
    (mul_dvd_mul_iff_left (X_sub_C_ne_zero xR)).mp hdF
  have hroot := dvd_iff_isRoot.mp hdiv
  rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hroot
  rcases hroot with ⟨j, _, hj0⟩
  simp only [eval_sub, eval_X, eval_C] at hj0
  exact hxR j (sub_eq_zero.mp hj0)

/-- **Theorem 2.1 (Part 2: Automatic On-Curve Membership).**
For `y_i := -P(x_i) / Q(x_i)`, `(H2)` automatically implies `y_i^2 = x_i^3 + 7`. -/
theorem onCurve_of_H2 {m : ℕ} {P Q : F[X]} {xR : F} {x : Fin m → F}
    (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i)
    (hH2 : H2 P Q xR x) (i : Fin m) :
    (secpCurve F).Equation (x i) (-P.eval (x i) / Q.eval (x i)) := by
  rw [secpCurve_equation_iff]
  have hQ : Q.eval (x i) ≠ 0 := Q_eval_ne_zero_of_H2 hx_inj hxR hH2 i
  have hFi : (F_poly P Q).eval (x i) = 0 := by
    rw [hH2, targetPoly, eval_mul, eval_prod]
    have hprod : (∏ j : Fin m, (X - C (x j)).eval (x i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    rw [hprod, mul_zero]
  have hfeval : (P.eval (x i)) ^ 2 - (Q.eval (x i)) ^ 2 * ((x i) ^ 3 + 7) = 0 := by
    have : (F_poly P Q).eval (x i) = (P.eval (x i)) ^ 2 - (Q.eval (x i)) ^ 2 * ((x i) ^ 3 + 7) := by
      unfold F_poly
      simp [eval_sub, eval_pow, eval_mul, eval_add]
    rwa [← this]
  field_simp [hQ]
  linear_combination hfeval

private lemma coeIdeal_prod_XYIdeal {ι : Type*} (s : Finset ι)
    {W : Affine F} {z w : ι → F} (hns : ∀ k, W.Nonsingular (z k) (w k)) :
    ((∏ k ∈ s, CoordinateRing.XYIdeal' (hns k) :
        (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) :
        FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      ↑(∏ k ∈ s, CoordinateRing.XYIdeal W (z k) (C (w k))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih,
      FractionalIdeal.coeIdeal_mul]
    rfl

private lemma span_eq_prod_XYIdeal_of_H1_H2 {d : ℕ} (_hd : 2 ≤ d)
    {P Q : F[X]} (hP_mon : P.Monic)
    {xR yR : F} (hR : (secpCurve F).Equation xR yR)
    {x : Fin (2 * d - 1) → F} (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i)
    (hH1 : H1 P Q xR yR) (hH2 : H2 P Q xR x) :
    Ideal.span {P • (1 : (secpCurve F).CoordinateRing) + Q • CoordinateRing.mk (secpCurve F) Y} =
      CoordinateRing.XYIdeal (secpCurve F) xR (C (-yR)) *
        ∏ i : Fin (2 * d - 1),
          CoordinateRing.XYIdeal (secpCurve F) (x i) (C (-P.eval (x i) / Q.eval (x i))) := by
  let m := 2 * d - 1
  let W := secpCurve F
  let g : W.CoordinateRing := P • 1 + Q • CoordinateRing.mk W Y
  let y : Fin m → F := fun i => -P.eval (x i) / Q.eval (x i)
  have hy_eq : ∀ i, W.Equation (x i) (y i) := fun i => onCurve_of_H2 hx_inj hxR hH2 i
  have hR_neg : W.Equation xR (-yR) := by
    rw [← secpCurve_negY]
    exact (equation_neg xR yR).mpr hR
  let zAll : Fin (m + 1) → F := Fin.cons xR x
  let wAll : Fin (m + 1) → F := Fin.cons (-yR) y
  have hzAll_inj : Function.Injective zAll := zAll_injective hx_inj hxR
  have hwAll_eq : ∀ k, W.Equation (zAll k) (wAll k) := fun k => Fin.cases hR_neg hy_eq k
  let I : Ideal W.CoordinateRing := ∏ k : Fin (m + 1), CoordinateRing.XYIdeal W (zAll k) (C (wAll k))
  have hI_eq : CoordinateRing.XYIdeal W xR (C (-yR)) *
      ∏ i : Fin m, CoordinateRing.XYIdeal W (x i) (C (y i)) = I := by
    dsimp [I]
    rw [Fin.prod_univ_succ]
    rfl
  rw [hI_eq]
  have hmem_k : ∀ k : Fin (m + 1), g ∈ CoordinateRing.XYIdeal W (zAll k) (C (wAll k)) := by
    intro k
    rw [mem_XYIdeal_iff (hwAll_eq k)]
    refine Fin.cases ?_ (fun i => ?_) k
    · dsimp only [zAll, wAll]
      rw [Fin.cons_zero, Fin.cons_zero]
      unfold H1 at hH1
      linear_combination hH1
    · dsimp only [zAll, wAll]
      rw [Fin.cons_succ, Fin.cons_succ]
      have hQ : Q.eval (x i) ≠ 0 := Q_eval_ne_zero_of_H2 hx_inj hxR hH2 i
      dsimp [y]
      field_simp [hQ]
      ring
  have hle : Ideal.span {g} ≤ I := by
    rw [Ideal.span_singleton_le_iff_mem]
    let J : Fin (m + 1) → Ideal W.CoordinateRing :=
      fun k => CoordinateRing.XYIdeal W (zAll k) (C (wAll k))
    have hpair : Pairwise (IsCoprime on J) := fun a b hab =>
      XYIdeal_isCoprime_of_ne (fun h => hab (hzAll_inj h))
    have hprod : I = ⨅ k : Fin (m + 1), J k := by
      simpa only [Finset.mem_univ, iInf_pos] using
        Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := J)
          fun a _ b _ hab => hpair hab
    rw [hprod]
    exact Ideal.mem_iInf.mpr hmem_k
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hP0 : P = 0 := (CoordinateRing.smul_basis_eq_zero hg0).1
    rw [hP0, Monic.def, leadingCoeff_zero] at hP_mon
    exact zero_ne_one hP_mon
  have hfin_lhs : Module.finrank F (W.CoordinateRing ⧸ Ideal.span {g}) = m + 1 := by
    rw [finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hg_ne,
      secpCurve_norm_smul_basis, hH2, targetPoly_natDegree]
  have hfin_rhs : Module.finrank F (W.CoordinateRing ⧸ I) = m + 1 :=
    finrank_quotient_prod_XYIdeal hzAll_inj hwAll_eq
  have hfin_eq : Module.finrank F (W.CoordinateRing ⧸ Ideal.span {g}) =
      Module.finrank F (W.CoordinateRing ⧸ I) := hfin_lhs.trans hfin_rhs.symm
  let f : (W.CoordinateRing ⧸ Ideal.span {g}) →ₗ[F] (W.CoordinateRing ⧸ I) :=
    { Ideal.Quotient.factor hle with
      map_smul' := fun c q => by
        induction q using Quotient.inductionOn' with
        | _ r =>
          show Ideal.Quotient.mk I (c • r) = c • Ideal.Quotient.mk I r
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl }
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have : Module.Finite F (W.CoordinateRing ⧸ Ideal.span {g}) :=
    Module.finite_of_finrank_pos (hfin_lhs.symm ▸ Nat.succ_pos m)
  have : Module.Finite F (W.CoordinateRing ⧸ I) :=
    Module.finite_of_finrank_pos (hfin_rhs.symm ▸ Nat.succ_pos m)
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj
  apply le_antisymm hle
  intro r hr
  have hmk : f (Ideal.Quotient.mk (Ideal.span {g}) r) = 0 := by
    change Ideal.Quotient.mk I r = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr
  rw [← map_zero f] at hmk
  exact (Ideal.Quotient.eq_zero_iff_mem).mp (hinj hmk)

/-- **Theorem 2.1 (Part 3: Soundness — Points Sum to Target `R` in `E(F)`).** -/
theorem sum_eq_target_of_H1_H2 [DecidableEq F] [(secpCurve F).IsElliptic] {d : ℕ} (hd : 2 ≤ d)
    {P Q : F[X]} (hP_mon : P.Monic) (_hP_deg : P.natDegree = d)
    (_hQ_deg : Q.degree ≤ (d - 2 : ℕ))
    {xR yR : F} (hR : (secpCurve F).Equation xR yR)
    {x : Fin (2 * d - 1) → F} (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i)
    (hH1 : H1 P Q xR yR) (hH2 : H2 P Q xR x) :
    (∑ i : Fin (2 * d - 1), Point.mk (onCurve_of_H2 hx_inj hxR hH2 i)) = Point.mk hR := by
  let m := 2 * d - 1
  let W := secpCurve F
  let g : W.CoordinateRing := P • 1 + Q • CoordinateRing.mk W Y
  let y : Fin m → F := fun i => -P.eval (x i) / Q.eval (x i)
  have hy_eq : ∀ i, W.Equation (x i) (y i) := fun i => onCurve_of_H2 hx_inj hxR hH2 i
  have hR_neg : W.Equation xR (-yR) := by
    rw [← secpCurve_negY]
    exact (equation_neg xR yR).mpr hR
  let zAll : Fin (m + 1) → F := Fin.cons xR x
  let wAll : Fin (m + 1) → F := Fin.cons (-yR) y
  have hwAll_eq : ∀ k, W.Equation (zAll k) (wAll k) := fun k => Fin.cases hR_neg hy_eq k
  have hspan : Ideal.span {g} =
      ∏ k : Fin (m + 1), CoordinateRing.XYIdeal W (zAll k) (C (wAll k)) := by
    rw [Fin.prod_univ_succ]
    exact span_eq_prod_XYIdeal_of_H1_H2 hd hP_mon hR hx_inj hxR hH1 hH2
  let prodXY' : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ :=
    ∏ k : Fin (m + 1), CoordinateRing.XYIdeal' (equation_iff_nonsingular.mp (hwAll_eq k))
  have hcoe : (prodXY' : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      ↑(∏ k : Fin (m + 1), CoordinateRing.XYIdeal W (zAll k) (C (wAll k))) :=
    coeIdeal_prod_XYIdeal Finset.univ (fun k => equation_iff_nonsingular.mp (hwAll_eq k))
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hP0 : P = 0 := (CoordinateRing.smul_basis_eq_zero hg0).1
    rw [hP0, Monic.def, leadingCoeff_zero] at hP_mon
    exact zero_ne_one hP_mon
  have hclass_one : ClassGroup.mk W.FunctionField prodXY' = 1 := by
    rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
    exact ⟨g, hg_ne, hspan.symm⟩
  have htoClass0 : Point.toClass (∑ k : Fin (m + 1), Point.mk (hwAll_eq k)) = 0 := by
    rw [toClass_sum_points Finset.univ hwAll_eq, hclass_one]
    rfl
  have hsum0 : (∑ k : Fin (m + 1), Point.mk (hwAll_eq k)) = 0 :=
    (Point.toClass_eq_zero _).mp htoClass0
  rw [Fin.sum_univ_succ] at hsum0
  have hnegR : Point.mk (hwAll_eq 0) = -Point.mk hR := by
    simp only [Point.mk, Point.neg_some, secpCurve_negY]
    rfl
  have hsum_tail : (∑ i : Fin m, Point.mk (hy_eq i)) = ∑ i : Fin m, Point.mk (hwAll_eq i.succ) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [hnegR, ← hsum_tail] at hsum0
  exact (neg_add_eq_zero.mp hsum0).symm

private lemma monic_unique_of_span_eq {F : Type*} [Field F] {P Q P' Q' : F[X]}
    (hP : P.Monic) (hP' : P'.Monic)
    (hspan : Ideal.span {P' • (1 : (secpCurve F).CoordinateRing) +
        Q' • CoordinateRing.mk (secpCurve F) Y} =
      Ideal.span {P • (1 : (secpCurve F).CoordinateRing) +
        Q • CoordinateRing.mk (secpCurve F) Y}) :
    P' = P ∧ Q' = Q := by
  let W := secpCurve F
  let g : W.CoordinateRing := P • 1 + Q • CoordinateRing.mk W Y
  let g' : W.CoordinateRing := P' • 1 + Q' • CoordinateRing.mk W Y
  change Ideal.span {g'} = Ideal.span {g} at hspan
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hspan).symm
  rcases coordinateRing_isUnit_iff (u : W.CoordinateRing) u.isUnit with ⟨u₀, _, hu₀⟩
  have hg'_eq : g' = (C u₀ * P) • 1 + (C u₀ * Q) • CoordinateRing.mk W Y := by
    have hmul : (u : W.CoordinateRing) * g = g' := (mul_comm _ _).trans hu
    rw [← hmul, hu₀]
    dsimp only [g]
    simp only [CoordinateRing.smul, mul_add, map_mul, mul_one]
    ring
  have hPQ_eq := CoordinateRing.smul_basis_eq_zero (by
    have hsub : g' - ((C u₀ * P) • 1 + (C u₀ * Q) • CoordinateRing.mk W Y) = 0 :=
      sub_eq_zero.mpr hg'_eq
    have hrw : (P' - C u₀ * P) • (1 : W.CoordinateRing) +
        (Q' - C u₀ * Q) • CoordinateRing.mk W Y =
        g' - ((C u₀ * P) • 1 + (C u₀ * Q) • CoordinateRing.mk W Y) := by
      dsimp only [g']
      simp only [sub_smul]
      abel
    rw [hrw, hsub])
  have hP'_eq : P' = C u₀ * P := sub_eq_zero.mp hPQ_eq.1
  have hQ'_eq : Q' = C u₀ * Q := sub_eq_zero.mp hPQ_eq.2
  have hu₀_one : u₀ = 1 := by
    have hlead := congr_arg leadingCoeff hP'_eq
    rw [hP'.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hP.leadingCoeff, mul_one] at hlead
    exact hlead.symm
  rw [hu₀_one, C_1, one_mul] at hP'_eq hQ'_eq
  exact ⟨hP'_eq, hQ'_eq⟩

/-- **Theorem 2.1 (Part 4: Completeness & Uniqueness).**
For every tuple `y : Fin (2d - 1) → F` with `y_i^2 = x_i^3 + 7` and `∑ i, (x_i, y_i) = R`,
there exists a unique monic pair `(P, Q)` (`P` monic of degree `d`, `deg Q ≤ d - 2`)
satisfying `(H1)`, `(H2)`, and `y_i = -P(x_i) / Q(x_i)` for all `i`. -/
theorem exists_unique_monic_of_sum_eq_target [DecidableEq F] [(secpCurve F).IsElliptic]
    {d : ℕ} (hd : 2 ≤ d)
    {xR yR : F} (hR : (secpCurve F).Equation xR yR)
    {x : Fin (2 * d - 1) → F} (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i)
    {y : Fin (2 * d - 1) → F} (hy_eq : ∀ i, (secpCurve F).Equation (x i) (y i))
    (hsum : (∑ i : Fin (2 * d - 1), Point.mk (hy_eq i)) = Point.mk hR) :
    ∃! ab : (Fin d → F) × (Fin (d - 1) → F),
      H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧
      H2 (P_poly ab.1) (Q_poly ab.2) xR x ∧
      (∀ i, (Q_poly ab.2).eval (x i) ≠ 0 ∧ y i = -(P_poly ab.1).eval (x i) / (Q_poly ab.2).eval (x i)) := by
  let m := 2 * d - 1
  let W := secpCurve F
  have hR_neg : W.Equation xR (-yR) := by
    rw [← secpCurve_negY]
    exact (equation_neg xR yR).mpr hR
  let zAll : Fin (m + 1) → F := Fin.cons xR x
  let wAll : Fin (m + 1) → F := Fin.cons (-yR) y
  have hzAll_inj : Function.Injective zAll := zAll_injective hx_inj hxR
  have hwAll_eq : ∀ k, W.Equation (zAll k) (wAll k) := fun k => Fin.cases hR_neg hy_eq k
  let I : Ideal W.CoordinateRing :=
    ∏ k : Fin (m + 1), CoordinateRing.XYIdeal W (zAll k) (C (wAll k))
  let prodXY' : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ :=
    ∏ k : Fin (m + 1), CoordinateRing.XYIdeal' (equation_iff_nonsingular.mp (hwAll_eq k))
  have hcoe : (prodXY' : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = ↑I :=
    coeIdeal_prod_XYIdeal Finset.univ (fun k => equation_iff_nonsingular.mp (hwAll_eq k))
  have hsum_all : (∑ k : Fin (m + 1), Point.mk (hwAll_eq k)) = 0 := by
    rw [Fin.sum_univ_succ]
    have hnegR : Point.mk (hwAll_eq 0) = -Point.mk hR := by
      simp only [Point.mk, Point.neg_some, secpCurve_negY]; rfl
    have htail : (∑ i : Fin m, Point.mk (hwAll_eq i.succ)) = ∑ i : Fin m, Point.mk (hy_eq i) := rfl
    rw [hnegR, htail, hsum, neg_add_cancel]
  have hclass_one : ClassGroup.mk W.FunctionField prodXY' = 1 := by
    have hto := toClass_sum_points Finset.univ hwAll_eq
    rw [hsum_all, map_zero] at hto
    exact (Additive.ofMul.injective hto).symm
  rcases (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mp hclass_one with ⟨g_tilde, hg_ne, hI_span⟩
  rcases CoordinateRing.exists_smul_basis_eq g_tilde with ⟨P_t, Q_t, rfl⟩
  have hfin_I : Module.finrank F (W.CoordinateRing ⧸ I) = m + 1 :=
    finrank_quotient_prod_XYIdeal hzAll_inj hwAll_eq
  have hfin_g : Module.finrank F (W.CoordinateRing ⧸ Ideal.span {P_t • 1 + Q_t • CoordinateRing.mk W Y}) =
      (Algebra.norm F[X] (P_t • 1 + Q_t • CoordinateRing.mk W Y)).natDegree :=
    finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hg_ne
  have hnat_norm : (Algebra.norm F[X] (P_t • 1 + Q_t • CoordinateRing.mk W Y)).natDegree = m + 1 := by
    rw [← hfin_g, ← hI_span, hfin_I]
  have hnorm_ne : Algebra.norm F[X] (P_t • 1 + Q_t • CoordinateRing.mk W Y) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hnat_norm
    omega
  have hdeg_norm : (Algebra.norm F[X] (P_t • 1 + Q_t • CoordinateRing.mk W Y)).degree = (2 * d : ℕ) := by
    rw [degree_eq_natDegree hnorm_ne, hnat_norm, show m + 1 = 2 * d by dsimp [m]; omega]
  rw [CoordinateRing.degree_norm_smul_basis] at hdeg_norm
  have hQ_odd : 2 • Q_t.degree + 3 ≠ (2 * d : ℕ) := by
    by_cases hQ0 : Q_t = 0
    · rw [hQ0, degree_zero, two_nsmul]
      change (⊥ : WithBot ℕ) ≠ (2 * d : ℕ)
      exact WithBot.bot_ne_coe
    · rw [degree_eq_natDegree hQ0, two_nsmul]
      intro h
      have heq : Q_t.natDegree + Q_t.natDegree + 3 = 2 * d := by exact_mod_cast h
      omega
  have hP_deg_eq : 2 • P_t.degree = (2 * d : ℕ) := by
    rcases max_choice (2 • P_t.degree) (2 • Q_t.degree + 3) with hm | hm
    · exact hm.symm.trans hdeg_norm
    · exact (hQ_odd (hm.symm.trans hdeg_norm)).elim
  have hP_ne : P_t ≠ 0 := by
    intro h0
    rw [h0, degree_zero, two_nsmul] at hP_deg_eq
    change (⊥ : WithBot ℕ) = (2 * d : ℕ) at hP_deg_eq
    exact WithBot.bot_ne_coe hP_deg_eq
  have hP_deg_d : P_t.degree = (d : ℕ) := by
    rw [degree_eq_natDegree hP_ne, two_nsmul] at hP_deg_eq
    have hdp : P_t.natDegree + P_t.natDegree = 2 * d := by exact_mod_cast hP_deg_eq
    rw [degree_eq_natDegree hP_ne, show P_t.natDegree = d by omega]
  have hP_natDeg : P_t.natDegree = d := natDegree_eq_of_degree_eq_some hP_deg_d
  have hQ_deg_le : Q_t.degree ≤ (d - 2 : ℕ) := by
    have hle : 2 • Q_t.degree + 3 ≤ (2 * d : ℕ) := by
      rw [← hdeg_norm]; exact le_max_right _ _
    by_cases hQ0 : Q_t = 0
    · rw [hQ0, degree_zero]; exact bot_le
    · rw [degree_eq_natDegree hQ0, two_nsmul] at hle
      have hdq : Q_t.natDegree + Q_t.natDegree + 3 ≤ 2 * d := by exact_mod_cast hle
      rw [degree_eq_natDegree hQ0]
      exact_mod_cast (by omega : Q_t.natDegree ≤ d - 2)
  let c : F := P_t.leadingCoeff⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hP_ne)
  let P : F[X] := C c * P_t
  let Q : F[X] := C c * Q_t
  have hP_mon : P.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C,
      show c * P_t.leadingCoeff = 1 from inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP_ne)]
  have hP_nat : P.natDegree = d := by
    rw [natDegree_C_mul hc_ne, hP_natDeg]
  have hQ_deg : Q.degree ≤ (d - 2 : ℕ) := by
    calc
      Q.degree = (C c * Q_t).degree := rfl
      _ ≤ (C c).degree + Q_t.degree := degree_mul_le _ _
      _ ≤ 0 + (d - 2 : ℕ) := add_le_add degree_C_le hQ_deg_le
      _ = (d - 2 : ℕ) := zero_add _
  let g : W.CoordinateRing := P • 1 + Q • CoordinateRing.mk W Y
  have hg_eq : g = (C c • (1 : W.CoordinateRing)) * (P_t • 1 + Q_t • CoordinateRing.mk W Y) := by
    dsimp only [g, P, Q]
    simp only [CoordinateRing.smul, mul_add, map_mul, mul_one]
    ring
  have hspan_g : Ideal.span {g} = I := by
    rw [hI_span, hg_eq]
    have hunit : IsUnit (C c • (1 : W.CoordinateRing)) := by
      refine ⟨⟨C c • 1, C c⁻¹ • 1, ?_, ?_⟩, rfl⟩
      · simp only [CoordinateRing.smul, mul_one, ← map_mul, mul_inv_cancel₀ hc_ne, map_one]
      · simp only [CoordinateRing.smul, mul_one, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
    exact Ideal.span_singleton_mul_left_unit hunit _
  have hg_mem_k : ∀ k : Fin (m + 1), g ∈ CoordinateRing.XYIdeal W (zAll k) (C (wAll k)) := by
    intro k
    have hmemI : g ∈ I := hspan_g ▸ Ideal.subset_span (Set.mem_singleton g)
    have hIle : I ≤ CoordinateRing.XYIdeal W (zAll k) (C (wAll k)) := by
      dsimp [I]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      exact Ideal.mul_le_left
    exact hIle hmemI
  have hH1 : H1 P Q xR yR := by
    have hk := (mem_XYIdeal_iff (hwAll_eq 0) P Q).mp (hg_mem_k 0)
    dsimp only [zAll, wAll] at hk
    rw [Fin.cons_zero, Fin.cons_zero] at hk
    unfold H1
    linear_combination hk
  have hF_mon : (F_poly P Q).Monic := by
    unfold F_poly
    have hP2_mon : (P ^ 2).Monic := hP_mon.pow 2
    have hdegP2 : (P ^ 2).degree = ((2 * d : ℕ) : WithBot ℕ) := by
      rw [degree_pow, degree_eq_natDegree hP_mon.ne_zero, hP_nat]; rfl
    have hdeg_lt : (Q ^ 2 * (X ^ 3 + C 7)).degree < (P ^ 2).degree := by
      rw [hdegP2]
      calc
        (Q ^ 2 * (X ^ 3 + C 7)).degree ≤ (Q ^ 2).degree + (X ^ 3 + C 7 : F[X]).degree :=
          degree_mul_le (Q ^ 2) (X ^ 3 + C 7 : F[X])
        _ ≤ 2 • Q.degree + 3 := by
          refine add_le_add (degree_pow_le Q 2) ?_
          exact (degree_add_le _ _).trans (max_le (degree_X_pow_le 3) (degree_C_le.trans (by decide)))
        _ ≤ 2 • ((d - 2 : ℕ) : WithBot ℕ) + 3 := by gcongr
        _ < ((2 * d : ℕ) : WithBot ℕ) := by
          rw [two_nsmul]
          exact_mod_cast (by omega : (d - 2) + (d - 2) + 3 < 2 * d)
    exact hP2_mon.sub_of_left hdeg_lt
  have hF_natDeg : (F_poly P Q).natDegree = m + 1 := by
    unfold F_poly
    have hm1 : 2 * d = m + 1 := by dsimp [m]; omega
    have hdegP2 : (P ^ 2).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_pow, degree_eq_natDegree hP_mon.ne_zero, hP_nat, ← hm1]; rfl
    have hdegQ2 : (Q ^ 2 * (X ^ 3 + C 7)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      calc
        (Q ^ 2 * (X ^ 3 + C 7)).degree ≤ (Q ^ 2).degree + (X ^ 3 + C 7 : F[X]).degree :=
          degree_mul_le (Q ^ 2) (X ^ 3 + C 7 : F[X])
        _ ≤ 2 • Q.degree + 3 := by
          refine add_le_add (degree_pow_le Q 2) ?_
          exact (degree_add_le _ _).trans (max_le (degree_X_pow_le 3) (degree_C_le.trans (by decide)))
        _ ≤ 2 • ((d - 2 : ℕ) : WithBot ℕ) + 3 := by gcongr
        _ < ((m + 1 : ℕ) : WithBot ℕ) := by
          rw [two_nsmul]
          exact_mod_cast (by dsimp [m]; omega : (d - 2) + (d - 2) + 3 < m + 1)
    have hdeg_lt2 : (Q ^ 2 * (X ^ 3 + C 7)).degree < (P ^ 2).degree := hdegP2.symm ▸ hdegQ2
    have hdegF : (P ^ 2 - Q ^ 2 * (X ^ 3 + C 7)).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt hdeg_lt2, hdegP2]
    exact natDegree_eq_of_degree_eq_some hdegF
  have hF_roots : ∀ k : Fin (m + 1), (X - C (zAll k)) ∣ F_poly P Q := by
    intro k
    rw [dvd_iff_isRoot, IsRoot.def]
    have hk := (mem_XYIdeal_iff (hwAll_eq k) P Q).mp (hg_mem_k k)
    have hFeval : (F_poly P Q).eval (zAll k) = (P.eval (zAll k)) ^ 2 -
        (Q.eval (zAll k)) ^ 2 * ((zAll k) ^ 3 + 7) := by
      unfold F_poly; simp [eval_sub, eval_pow, eval_mul, eval_add]
    have hw_eq : (wAll k) ^ 2 = (zAll k) ^ 3 + 7 := (secpCurve_equation_iff _ _).mp (hwAll_eq k)
    have hPk : P.eval (zAll k) = -(Q.eval (zAll k) * wAll k) := eq_neg_of_add_eq_zero_left hk
    rw [hFeval, hPk, ← hw_eq]
    ring
  have htarget_dvd_F : targetPoly xR x ∣ F_poly P Q := by
    unfold targetPoly
    have hprod_eq : (X - C xR) * ∏ i : Fin m, (X - C (x i)) =
        ∏ k : Fin (m + 1), (X - C (zAll k)) := by
      rw [Fin.prod_univ_succ]; rfl
    rw [hprod_eq]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      refine isCoprime_X_sub_C_of_isUnit_sub ?_
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hab (hzAll_inj h)))
    · intro k _; exact hF_roots k
  have hH2 : H2 P Q xR x := by
    unfold H2
    rcases htarget_dvd_F with ⟨q_rem, hF_eq⟩
    have hq_ne : q_rem ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hF_eq
      rw [hF_eq, natDegree_zero] at hF_natDeg
      omega
    have hq_deg : q_rem.natDegree = 0 := by
      have hmul := natDegree_mul (targetPoly_monic xR x).ne_zero hq_ne
      rw [← hF_eq, hF_natDeg, targetPoly_natDegree] at hmul
      omega
    obtain ⟨c_rem, rfl⟩ := natDegree_eq_zero.mp hq_deg
    have hlead : (F_poly P Q).leadingCoeff = (targetPoly xR x * C c_rem).leadingCoeff :=
      congr_arg leadingCoeff hF_eq
    rw [hF_mon.leadingCoeff, leadingCoeff_mul, leadingCoeff_C,
      (targetPoly_monic xR x).leadingCoeff, one_mul] at hlead
    rw [hF_eq, ← hlead, C_1, mul_one]
  let a : Fin d → F := fun k => P.coeff k.1
  let b : Fin (d - 1) → F := fun k => Q.coeff k.1
  have ha_eq : P_poly a = P := (eq_P_poly_of_monic_natDegree hP_mon hP_nat).symm
  have hb_eq : Q_poly b = Q := (eq_Q_poly_of_degree_le hd hQ_deg).symm
  refine ⟨(a, b), ⟨?_, ?_, ?_⟩, ?_⟩
  · rwa [ha_eq, hb_eq]
  · rwa [ha_eq, hb_eq]
  · intro i
    rw [ha_eq, hb_eq]
    have hQi : Q.eval (x i) ≠ 0 := Q_eval_ne_zero_of_H2 hx_inj hxR hH2 i
    refine ⟨hQi, ?_⟩
    have hk := (mem_XYIdeal_iff (hwAll_eq i.succ) P Q).mp (hg_mem_k i.succ)
    dsimp only [zAll, wAll] at hk
    rw [Fin.cons_succ, Fin.cons_succ] at hk
    have hadd0 : P.eval (x i) + Q.eval (x i) * y i = 0 := hk
    rw [eq_div_iff hQi]
    linear_combination hadd0
  · rintro ⟨a', b'⟩ ⟨hH1', hH2', hy'⟩
    let P' := P_poly a'
    let Q' := Q_poly b'
    have hP'_mon : P'.Monic := P_poly_monic a'
    let g' : W.CoordinateRing := P' • 1 + Q' • CoordinateRing.mk W Y
    have hspan_g' : Ideal.span {g'} = I := by
      have hs := span_eq_prod_XYIdeal_of_H1_H2 hd hP'_mon hR hx_inj hxR hH1' hH2'
      have hprod_y : (∏ i : Fin (2 * d - 1),
          CoordinateRing.XYIdeal W (x i) (C (-P'.eval (x i) / Q'.eval (x i)))) =
          ∏ i : Fin m, CoordinateRing.XYIdeal W (x i) (C (y i)) :=
        Finset.prod_congr rfl fun i _ => by rw [← (hy' i).2]
      have hI_eq : I = CoordinateRing.XYIdeal W xR (C (-yR)) *
          ∏ i : Fin m, CoordinateRing.XYIdeal W (x i) (C (y i)) := by
        dsimp [I]
        rw [Fin.prod_univ_succ]
        rfl
      exact hs.trans (by rw [hprod_y, ← hI_eq])
    have hspan_eq : Ideal.span {g'} = Ideal.span {g} := hspan_g'.trans hspan_g.symm
    obtain ⟨hP'_eq, hQ'_eq⟩ := monic_unique_of_span_eq hP_mon hP'_mon hspan_eq
    have ha_inj : a' = a := by
      ext k
      have hcoeff := congr_arg (fun p : F[X] => p.coeff k.1) hP'_eq
      simpa [P', ← ha_eq, P_poly_coeff_lt _ k.2] using hcoeff
    have hb_inj : b' = b := by
      ext k
      have hcoeff := congr_arg (fun p : F[X] => p.coeff k.1) hQ'_eq
      simpa [Q', ← hb_eq, Q_poly_coeff_lt _ k.2] using hcoeff
    exact Prod.ext ha_inj hb_inj

/-- **Theorem 2.1 (Part 5: Exact Bijection `qrr_bijection`).**
Canonical equivalence between valid tuple roots `y : Fin (2d - 1) → F` on `secpCurve F` summing
to `R` and monic coefficient pairs `(a, b) ∈ F^d × F^(d-1)` satisfying `(H1)` and `(H2)`. -/
noncomputable def qrr_bijection [DecidableEq F] [(secpCurve F).IsElliptic] {d : ℕ} (hd : 2 ≤ d)
    {xR yR : F} (hR : (secpCurve F).Equation xR yR)
    {x : Fin (2 * d - 1) → F} (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i) :
    { y : Fin (2 * d - 1) → F //
        ∃ hy : ∀ i, (secpCurve F).Equation (x i) (y i),
          (∑ i : Fin (2 * d - 1), Point.mk (hy i)) = Point.mk hR } ≃
      { ab : (Fin d → F) × (Fin (d - 1) → F) //
        H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧ H2 (P_poly ab.1) (Q_poly ab.2) xR x } where
  toFun s :=
    let h := exists_unique_monic_of_sum_eq_target hd hR hx_inj hxR s.2.choose s.2.choose_spec
    ⟨h.choose, h.choose_spec.1.1, h.choose_spec.1.2.1⟩
  invFun ab :=
    let y : Fin (2 * d - 1) → F := fun i =>
      -(P_poly ab.1.1).eval (x i) / (Q_poly ab.1.2).eval (x i)
    ⟨y, fun i => onCurve_of_H2 hx_inj hxR ab.2.2 i,
      sum_eq_target_of_H1_H2 hd (P_poly_monic ab.1.1) (P_poly_natDegree ab.1.1)
        (Q_poly_degree_le hd ab.1.2) hR hx_inj hxR ab.2.1 ab.2.2⟩
  left_inv s := by
    ext i
    let h := exists_unique_monic_of_sum_eq_target hd hR hx_inj hxR s.2.choose s.2.choose_spec
    exact (h.choose_spec.1.2.2 i).2.symm
  right_inv ab := by
    ext1
    let y : Fin (2 * d - 1) → F := fun i =>
      -(P_poly ab.1.1).eval (x i) / (Q_poly ab.1.2).eval (x i)
    let hy : ∀ i, (secpCurve F).Equation (x i) (y i) :=
      fun i => onCurve_of_H2 hx_inj hxR ab.2.2 i
    let hsum : (∑ i : Fin (2 * d - 1), Point.mk (hy i)) = Point.mk hR :=
      sum_eq_target_of_H1_H2 hd (P_poly_monic ab.1.1) (P_poly_natDegree ab.1.1)
        (Q_poly_degree_le hd ab.1.2) hR hx_inj hxR ab.2.1 ab.2.2
    let h := exists_unique_monic_of_sum_eq_target hd hR hx_inj hxR hy hsum
    exact (h.choose_spec.2 ab.1 ⟨ab.2.1, ab.2.2,
      fun i => ⟨Q_eval_ne_zero_of_H2 hx_inj hxR ab.2.2 i, rfl⟩⟩).symm

end Theorem2

end QRR
