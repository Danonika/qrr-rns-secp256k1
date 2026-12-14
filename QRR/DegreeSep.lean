import QRR.PolyElim
import QRR.RNSLift
import QRR.SecpPrimeCerts
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FinCases

/-!
# Formal Degree Separation: General Approximate-Square-Root Recursion vs. `(H1)`-Assisted `m = 3`

This module formally separates the three elimination regimes of QRR over any field `F` with
`(2 : F) ≠ 0` (instantiated concretely over `ℚ` and `ZMod p_secp`):

1. **Uncollapsed system `L_R, L_0, ..., L_m` (`section UncollapsedDegrees`):**
   - For fixed abscissae `x₁, ..., x_m`, every residual `L_k` has `totalDegree ≤ 2` in `c`
     (`≤ 1` for `L_R`).
   - Jointly in unknown `(x, c)`, the elementary symmetric product `e_m = ∏ x_i` raises total
     degree to `m` (`3, 5, 7`), while `c`-monomials stay quadratic.
2. **General approximate-square-root recursion `approxSqrtRing d` (`section ApproxSqrtRing`):**
   - Weighted-degree invariant for arbitrary `d ≥ 2`: every eliminated coefficient `a_k` has
     `totalDegree(a_k) ≤ 2 * (d - k)` in `(b₀, ..., b_{d-2})`, so every residual
     `[(approxSqrt)^2 - G]_k` has `totalDegree ≤ 4 * d - 2 * k ≤ 4 * d`.
   - Exact tightness (`= 4 * d` realized) at `m ∈ {3, 5, 7}` (`d ∈ {2, 3, 4}`): setting
     `Q = T * X^{d-2}` gives constant residual `r₀` of exact `T`-degree `8, 12, 16`, proving
     `deg = 4 * d ≠ 2^d` at `d = 3` (`12 ≠ 8`).
3. **`(H1)`-assisted `m = 3` elimination (`section H1AssistedM3`):**
   Recovering `a₁` linearly from `[X^3]` (`deg = 2`) and `a₀` from **`(H1)`** (`deg ≤ 2`) keeps
   all three remaining residuals `{L₂, L₁, L₀}` of univariate `T`-degree **`≤ 4`**
   (`m3H1_eq2.natDegree = 4`), strictly separating `4 < 8`.
-/

namespace QRR

open Polynomial

/-! ## 1. General Approximate-Square-Root Recursion & `4d - 2k ≤ 4d` Theorem -/

section ApproxSqrtRing

variable {A : Type*} [CommRing A]

/-- Downward coefficient-matching recursion for `P(X) = X^d + ∑_{k < d} a_k X^k` matching
`[X^{2d-1}..X^d]` of `G` over any commutative ring `A` with `2 * inv2 = 1`. -/
noncomputable def approxSqrtAuxRing (inv2 : A) (d : ℕ) (G : A[X]) : ℕ → A[X]
  | 0 => X ^ d
  | t + 1 =>
    let P := approxSqrtAuxRing inv2 d G t
    let k := d - 1 - t
    P + C (inv2 * (G - P ^ 2).coeff (d + k)) * X ^ k

/-- Full `d`-step approximate square root eliminating `[X^{2d-1}..X^d]`. -/
noncomputable def approxSqrtRing (inv2 : A) (d : ℕ) (G : A[X]) : A[X] :=
  approxSqrtAuxRing inv2 d G d

lemma approxSqrtAuxRing_coeff_stable (inv2 : A) (d : ℕ) (G : A[X]) :
    ∀ t : ℕ, t ≤ d →
      (approxSqrtAuxRing inv2 d G t).coeff d = 1 ∧
      (∀ k, d < k → (approxSqrtAuxRing inv2 d G t).coeff k = 0) ∧
      (∀ k, k < d - t → (approxSqrtAuxRing inv2 d G t).coeff k = 0) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [approxSqrtAuxRing]
    · intro k hk
      simp [approxSqrtAuxRing, coeff_X_pow, Nat.ne_of_gt hk]
    · intro k hk
      simp [approxSqrtAuxRing, coeff_X_pow, show k ≠ d by omega]
  | succ t ih =>
    rcases ih (by omega) with ⟨ih_d, ih_gt, ih_lt⟩
    dsimp only [approxSqrtAuxRing]
    set k₀ := d - 1 - t
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero, ih_d]
    · intro k hk
      rw [coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero, ih_gt k hk]
    · intro k hk
      have hne : k ≠ k₀ := by omega
      have hlt' : k < d - t := by omega
      rw [coeff_add, coeff_C_mul_X_pow, ite_eq_right hne, add_zero, ih_lt k hlt']

lemma approxSqrtRing_monic (inv2 : A) (d : ℕ) (G : A[X]) :
    (approxSqrtRing inv2 d G).Monic := by
  unfold approxSqrtRing
  have hst := approxSqrtAuxRing_coeff_stable inv2 d G d (le_refl d)
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  by_cases h10 : (1 : A) = 0
  · have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ 1
  · have hnd : (approxSqrtAuxRing inv2 d G d).natDegree = d := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hst.2.1
      · rw [hst.1]; exact h10
    rw [hnd, hst.1]

/-- **General Weighted-Degree Invariant in `MvPolynomial σ F`.**
If every low-degree coefficient of `G` (`j < 2d`) has `totalDegree ≤ 2` and `j ≥ 2d` has
`totalDegree = 0` (as holds for `G = Q^2 (X^3 + 7) + target`), then every step satisfies
`totalDegree(P.coeff k) ≤ 2 * (d - k)`. -/
theorem approxSqrtAuxRing_coeff_totalDegree_le {σ F : Type*} [Field F]
    (inv2 : F) (d : ℕ) (G : (MvPolynomial σ F)[X])
    (hG_lt : ∀ j, j < 2 * d → (G.coeff j).totalDegree ≤ 2)
    (_hG_ge : ∀ j, 2 * d ≤ j → (G.coeff j).totalDegree = 0) :
    ∀ t : ℕ, t ≤ d → ∀ k : ℕ,
      ((approxSqrtAuxRing (MvPolynomial.C inv2) d G t).coeff k).totalDegree ≤ 2 * (d - k) := by
  intro t ht
  induction t with
  | zero =>
    intro k
    dsimp only [approxSqrtAuxRing]
    rw [coeff_X_pow]
    split_ifs <;> simp [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_zero]
  | succ t ih =>
    intro k
    have ih' := ih (by omega)
    dsimp only [approxSqrtAuxRing]
    set P := approxSqrtAuxRing (MvPolynomial.C inv2) d G t
    set k₀ := d - 1 - t
    have hgt := (approxSqrtAuxRing_coeff_stable (MvPolynomial.C inv2) d G t (by omega)).2.1
    have hcoeff_sum :
        ((G - P ^ 2).coeff (d + k₀)).totalDegree ≤ 2 * (d - k₀) := by
      rw [coeff_sub]
      apply le_trans (MvPolynomial.totalDegree_sub _ _)
      refine max_le ?_ ?_
      · have hlt : d + k₀ < 2 * d := by omega
        refine le_trans (hG_lt (d + k₀) hlt) ?_
        omega
      · rw [sq, coeff_mul]
        apply MvPolynomial.totalDegree_finsetSum_le
        rintro ⟨u, v⟩ huv
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu : d < u
        · have hPu : P.coeff u = 0 := hgt u hu
          rw [hPu, zero_mul, MvPolynomial.totalDegree_zero]
          exact Nat.zero_le _
        by_cases hv : d < v
        · have hPv : P.coeff v = 0 := hgt v hv
          rw [hPv, mul_zero, MvPolynomial.totalDegree_zero]
          exact Nat.zero_le _
        apply le_trans (MvPolynomial.totalDegree_mul _ _)
        have hsum : (d - u) + (d - v) = d - k₀ := by omega
        calc
          (P.coeff u).totalDegree + (P.coeff v).totalDegree
              ≤ 2 * (d - u) + 2 * (d - v) := add_le_add (ih' u) (ih' v)
          _ = 2 * (d - k₀) := by omega
    rw [coeff_add, coeff_C_mul_X_pow]
    apply le_trans (MvPolynomial.totalDegree_add _ _)
    refine max_le (ih' k) ?_
    split_ifs with heq
    · subst heq
      calc
        ((MvPolynomial.C inv2 : MvPolynomial σ F) * (G - P ^ 2).coeff (d + k₀)).totalDegree
            ≤ (MvPolynomial.C inv2 : MvPolynomial σ F).totalDegree +
                ((G - P ^ 2).coeff (d + k₀)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = ((G - P ^ 2).coeff (d + k₀)).totalDegree := by simp [MvPolynomial.totalDegree_C]
        _ ≤ 2 * (d - k₀) := hcoeff_sum
    · simp [MvPolynomial.totalDegree_zero]

/-- **General `4d - 2k ≤ 4d` Residual Degree Bound for Arbitrary `d ≥ 2`.**
Every eliminated coefficient `a_k` satisfies `totalDegree ≤ 2 * (d - k) ≤ 2 * d`,
and every residual `[(approxSqrt)^2 - G]_k` satisfies `totalDegree ≤ 4 * d - 2 * k ≤ 4 * d`. -/
theorem approxSqrtRing_residual_totalDegree_le {σ F : Type*} [Field F]
    (inv2 : F) (d : ℕ) (G : (MvPolynomial σ F)[X])
    (hG_lt : ∀ j, j < 2 * d → (G.coeff j).totalDegree ≤ 2)
    (hG_ge : ∀ j, 2 * d ≤ j → (G.coeff j).totalDegree = 0) :
    let P := approxSqrtRing (MvPolynomial.C inv2) d G
    (∀ k : ℕ, (P.coeff k).totalDegree ≤ 2 * (d - k)) ∧
    (∀ k : ℕ, ((P ^ 2 - G).coeff k).totalDegree ≤ 4 * d - 2 * k) := by
  intro P
  have hP := approxSqrtAuxRing_coeff_totalDegree_le inv2 d G hG_lt hG_ge d (le_refl d)
  have hgt := (approxSqrtAuxRing_coeff_stable (MvPolynomial.C inv2) d G d (le_refl d)).2.1
  refine ⟨hP, fun k => ?_⟩
  rw [coeff_sub]
  apply le_trans (MvPolynomial.totalDegree_sub _ _)
  refine max_le ?_ ?_
  · rw [sq, coeff_mul]
    apply MvPolynomial.totalDegree_finsetSum_le
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : d < u
    · have hPu : P.coeff u = 0 := hgt u hu
      rw [hPu, zero_mul, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    by_cases hv : d < v
    · have hPv : P.coeff v = 0 := hgt v hv
      rw [hPv, mul_zero, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    have hsum : (d - u) + (d - v) = 2 * d - k := by omega
    calc
      (P.coeff u).totalDegree + (P.coeff v).totalDegree
          ≤ 2 * (d - u) + 2 * (d - v) := add_le_add (hP u) (hP v)
      _ = 4 * d - 2 * k := by omega
  · by_cases hk : k < 2 * d
    · exact le_trans (hG_lt k hk) (by omega)
    · rw [hG_ge k (by omega)]; exact Nat.zero_le _

/-- Canonical multivariate polynomial package `G_mv` for `b₀, ..., b_{d-2}` and fixed `target`. -/
noncomputable def G_mv {F : Type*} [Field F] (d : ℕ) (target : F[X]) :
    (MvPolynomial (Fin (d - 1)) F)[X] :=
  (Q_poly (fun j : Fin (d - 1) => (MvPolynomial.X j : MvPolynomial (Fin (d - 1)) F))) ^ 2 *
      (Polynomial.X ^ 3 + Polynomial.C 7) +
    target.map MvPolynomial.C

theorem G_mv_degree_bounds {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d) (target : F[X])
    (_htarg : target.natDegree ≤ 2 * d) :
    (∀ j, j < 2 * d → ((G_mv d target).coeff j).totalDegree ≤ 2) ∧
    (∀ j, 2 * d ≤ j → ((G_mv d target).coeff j).totalDegree = 0) := by
  let Qm : (MvPolynomial (Fin (d - 1)) F)[X] :=
    Q_poly (fun j : Fin (d - 1) => (MvPolynomial.X j : MvPolynomial (Fin (d - 1)) F))
  have hQ_coeff : ∀ k, (Qm.coeff k).totalDegree ≤ 1 := by
    intro k
    by_cases hk : k < d - 1
    · dsimp [Qm]
      rw [Q_poly_coeff_lt _ hk]
      exact (MvPolynomial.totalDegree_X _).le
    · dsimp [Qm]
      rw [Q_poly_coeff_ge _ (Nat.le_of_not_lt hk)]
      simp [MvPolynomial.totalDegree_zero]
  have hQ_deg : Qm.degree ≤ ((d - 2 : ℕ) : WithBot ℕ) :=
    Q_poly_degree_le hd _
  have hprod_deg : (Qm ^ 2 * (Polynomial.X ^ 3 + Polynomial.C 7)).degree ≤
      ((2 * d - 1 : ℕ) : WithBot ℕ) := by
    calc
      (Qm ^ 2 * (Polynomial.X ^ 3 + Polynomial.C 7)).degree
          ≤ (Qm ^ 2).degree + (Polynomial.X ^ 3 + Polynomial.C 7 :
              (MvPolynomial (Fin (d - 1)) F)[X]).degree := degree_mul_le _ _
      _ ≤ 2 • Qm.degree + 3 := add_le_add (degree_pow_le _ 2)
            ((degree_add_le _ _).trans (max_le (degree_X_pow_le 3) (degree_C_le.trans (by decide))))
      _ ≤ 2 • ((d - 2 : ℕ) : WithBot ℕ) + 3 := by gcongr
      _ = ((2 * d - 1 : ℕ) : WithBot ℕ) := by
            rw [two_nsmul]
            exact_mod_cast (by omega : (d - 2) + (d - 2) + 3 = 2 * d - 1)
  have hprod_coeff_lt : ∀ j,
      ((Qm ^ 2 * (Polynomial.X ^ 3 + Polynomial.C 7)).coeff j).totalDegree ≤ 2 := by
    intro j
    rw [coeff_mul]
    apply MvPolynomial.totalDegree_finsetSum_le
    rintro ⟨u, v⟩ huv
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    have hv_zero : (((Polynomial.X ^ 3 + Polynomial.C 7 :
        (MvPolynomial (Fin (d - 1)) F)[X]).coeff v)).totalDegree = 0 := by
      simp only [coeff_add, coeff_X_pow, coeff_C]
      split_ifs
      · rw [← map_one (MvPolynomial.C : F →+* MvPolynomial (Fin (d - 1)) F),
          ← map_ofNat (MvPolynomial.C : F →+* MvPolynomial (Fin (d - 1)) F) 7,
          ← map_add, MvPolynomial.totalDegree_C]
      · rw [add_zero, MvPolynomial.totalDegree_one]
      · rw [zero_add, ← map_ofNat (MvPolynomial.C : F →+* MvPolynomial (Fin (d - 1)) F) 7,
          MvPolynomial.totalDegree_C]
      · rw [add_zero, MvPolynomial.totalDegree_zero]
    rw [hv_zero, add_zero, sq, coeff_mul]
    apply MvPolynomial.totalDegree_finsetSum_le
    rintro ⟨u₁, u₂⟩ hu
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    exact add_le_add (hQ_coeff u₁) (hQ_coeff u₂)
  refine ⟨fun j _ => ?_, fun j hj => ?_⟩
  · unfold G_mv
    change ((Qm ^ 2 * (Polynomial.X ^ 3 + Polynomial.C 7) +
      target.map MvPolynomial.C).coeff j).totalDegree ≤ 2
    rw [coeff_add]
    apply le_trans (MvPolynomial.totalDegree_add _ _)
    refine max_le (hprod_coeff_lt j) ?_
    rw [coeff_map, MvPolynomial.totalDegree_C]
    exact Nat.zero_le 2
  · unfold G_mv
    change ((Qm ^ 2 * (Polynomial.X ^ 3 + Polynomial.C 7) +
      target.map MvPolynomial.C).coeff j).totalDegree = 0
    rw [coeff_add]
    have hq0 : (Qm ^ 2 * (Polynomial.X ^ 3 + Polynomial.C 7)).coeff j = 0 :=
      coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt hprod_deg (by exact_mod_cast (by omega : 2 * d - 1 < j)))
    rw [hq0, zero_add, coeff_map, MvPolynomial.totalDegree_C]

end ApproxSqrtRing

/-! ## 2. Exact Tightness (`= 4 * d`) at `d = 2, 3, 4` (`m = 3, 5, 7`) -/

section TightDegrees

variable {F : Type*} [Field F]

/-- Single scalar variable `T` over `F`, realizing `b_{d-2} = T` and `b_j = 0` (`j < d - 2`). -/
noncomputable def uniG (d : ℕ) (f₀ : F[X]) : (F[X])[X] :=
  (Polynomial.C (Polynomial.X : F[X]) * Polynomial.X ^ (d - 2)) ^ 2 *
    (Polynomial.X ^ 3 + Polynomial.C 7) + f₀.map Polynomial.C

private lemma coeff_map_C_natDegree (f₀ : F[X]) (j : ℕ) :
    ((f₀.map (Polynomial.C : F →+* F[X])).coeff j).natDegree = 0 := by
  rw [coeff_map, natDegree_C]

private lemma approxSqrt_uni_coeff_le (inv2 : F) (d : ℕ) (f₀ : F[X]) :
    ∀ t : ℕ, t ≤ d → ∀ k : ℕ,
      ((approxSqrtAuxRing (Polynomial.C inv2) d (uniG d f₀) t).coeff k).natDegree ≤ 2 * (d - k) := by
  intro t ht
  induction t with
  | zero =>
    intro k
    dsimp only [approxSqrtAuxRing]
    rw [coeff_X_pow]
    split_ifs <;> simp
  | succ t ih =>
    intro k
    have ih' := ih (by omega)
    dsimp only [approxSqrtAuxRing]
    set P := approxSqrtAuxRing (Polynomial.C inv2) d (uniG d f₀) t
    set k₀ := d - 1 - t
    have hgt := (approxSqrtAuxRing_coeff_stable (Polynomial.C inv2) d (uniG d f₀) t (by omega)).2.1
    have hG_deg : ∀ j, ((uniG d f₀).coeff j).natDegree ≤ 2 := by
      intro j
      unfold uniG
      rw [coeff_add]
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (by rw [coeff_map_C_natDegree]; omega))
      have hu : ∀ u, (((Polynomial.C (Polynomial.X : F[X]) * Polynomial.X ^ (d - 2)) ^ 2).coeff u).natDegree ≤ 2 := by
        intro u
        rw [sq, coeff_mul]
        apply natDegree_sum_le_of_forall_le
        rintro x _
        rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        split_ifs <;> simp
      have hv : ∀ v, ((Polynomial.X ^ 3 + Polynomial.C 7 : (F[X])[X]).coeff v).natDegree = 0 := by
        intro v
        simp only [coeff_add, coeff_X_pow, coeff_C]
        split_ifs <;> simp
      rw [coeff_mul]
      apply natDegree_sum_le_of_forall_le
      rintro x _
      exact le_trans natDegree_mul_le (by have := hu x.1; have := hv x.2; omega)
    have hdiff_deg : (((uniG d f₀) - P ^ 2).coeff (d + k₀)).natDegree ≤ 2 * (d - k₀) := by
      rw [coeff_sub]
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (hG_deg _) (by omega)
      · rw [sq, coeff_mul]
        apply natDegree_sum_le_of_forall_le
        rintro ⟨u, v⟩ huv
        dsimp only at huv ⊢
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu : d < u
        · have hPu : P.coeff u = 0 := hgt u hu
          rw [hPu, zero_mul, natDegree_zero]
          exact Nat.zero_le _
        by_cases hv : d < v
        · have hPv : P.coeff v = 0 := hgt v hv
          rw [hPv, mul_zero, natDegree_zero]
          exact Nat.zero_le _
        refine le_trans natDegree_mul_le ?_
        have h1 := ih' u
        have h2 := ih' v
        omega
    rw [coeff_add, coeff_C_mul_X_pow]
    refine le_trans (natDegree_add_le _ _) (max_le (ih' k) ?_)
    split_ifs with heq
    · subst heq
      exact le_trans natDegree_mul_le (by simpa [natDegree_C] using hdiff_deg)
    · simp

-- Helper to evaluate `uniG d f₀` polynomial coefficients explicitly by `ring`!
private lemma uniG_d2_eq (f₀ : F[X]) :
    uniG 2 f₀ =
      Polynomial.C ((Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 3 +
      Polynomial.C (7 * (Polynomial.X : F[X]) ^ 2) +
      f₀.map Polynomial.C := by
  unfold uniG
  simp only [Nat.sub_self, pow_zero, mul_one, map_mul, map_pow, map_ofNat]
  ring

private lemma uniG_d3_eq (f₀ : F[X]) :
    uniG 3 f₀ =
      Polynomial.C ((Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 5 +
      Polynomial.C (7 * (Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 2 +
      f₀.map Polynomial.C := by
  unfold uniG
  simp only [show 3 - 2 = 1 from rfl, pow_one, map_mul, map_pow, map_ofNat]
  ring

private lemma uniG_d4_eq (f₀ : F[X]) :
    uniG 4 f₀ =
      Polynomial.C ((Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 7 +
      Polynomial.C (7 * (Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 4 +
      f₀.map Polynomial.C := by
  unfold uniG
  simp only [show 4 - 2 = 2 from rfl, map_mul, map_pow, map_ofNat]
  ring

/-- **Tightness at `d = 2` (`m = 3`):**
For ANY target polynomial `f₀` and ANY field `F` with `2 ≠ 0`, `approxSqrtRing` produces
eliminated coefficients `a₁, a₀` of exact `T`-degrees `2` and `4`, and constant residual `r₀`
of exact `T`-degree **`8 = 4 * 2`**. -/
theorem approxSqrtRing_d2_tight (h2 : (2 : F) ≠ 0) (f₀ : F[X]) :
    let inv2 := (2 : F)⁻¹
    let P := approxSqrtRing (Polynomial.C inv2) 2 (uniG 2 f₀)
    (P.coeff 1).natDegree = 2 ∧
    (P.coeff 0).natDegree = 4 ∧
    ((P ^ 2 - uniG 2 f₀).coeff 0).natDegree = 8 := by
  intro inv2 P
  have h12 : (2 : F) * inv2 = 1 := mul_inv_cancel₀ h2
  have hG : uniG 2 f₀ =
      Polynomial.C ((Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 3 +
      Polynomial.C (7 * (Polynomial.X : F[X]) ^ 2) + f₀.map Polynomial.C := uniG_d2_eq f₀
  let a₁ : F[X] := Polynomial.C inv2 * ((Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 3))
  let a₀ : F[X] := Polynomial.C inv2 * (Polynomial.C (f₀.coeff 2) - a₁ ^ 2)
  have hP_eq : P = Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
    dsimp [P, approxSqrtRing, approxSqrtAuxRing]
    have ha₁_coeff : (uniG 2 f₀ - (Polynomial.X ^ 2) ^ 2).coeff 3 =
        (Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 3) := by
      rw [hG, ← pow_mul]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_X_pow, coeff_map]
      norm_num
    rw [ha₁_coeff]
    have hfold1 : Polynomial.C inv2 * ((Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 3)) = a₁ := rfl
    rw [hfold1]
    have hexp2 : (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X ^ 1) ^ 2 =
        Polynomial.X ^ 4 + Polynomial.C (2 * a₁) * Polynomial.X ^ 3 +
        Polynomial.C (a₁ ^ 2) * Polynomial.X ^ 2 := by
      simp only [pow_one, map_mul, map_pow, map_ofNat]; ring
    have ha₀_coeff : (uniG 2 f₀ - (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X ^ 1) ^ 2).coeff 2 =
        Polynomial.C (f₀.coeff 2) - a₁ ^ 2 := by
      rw [hexp2, hG]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_X_pow, coeff_map]
      norm_num
    rw [ha₀_coeff]
    have hfold0 : Polynomial.C inv2 * (Polynomial.C (f₀.coeff 2) - a₁ ^ 2) = a₀ := rfl
    rw [hfold0, pow_zero, pow_one, mul_one]
  have ha₁_deg : a₁.natDegree = 2 := by
    dsimp [a₁]
    have hinv_ne : inv2 ≠ 0 := inv_ne_zero h2
    rw [natDegree_C_mul hinv_ne]
    compute_degree!
  have ha₀_deg : a₀.natDegree = 4 := by
    dsimp [a₀]
    have hinv_ne : inv2 ≠ 0 := inv_ne_zero h2
    rw [natDegree_C_mul hinv_ne, sub_eq_add_neg]
    have hlt : (Polynomial.C (f₀.coeff 2) : F[X]).natDegree < (-(a₁ ^ 2)).natDegree := by
      rw [natDegree_C, natDegree_neg, natDegree_pow, ha₁_deg]; norm_num
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_neg, natDegree_pow, ha₁_deg]
  have hr₀_eq : (P ^ 2 - uniG 2 f₀).coeff 0 =
      a₀ ^ 2 - (7 * (Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 0)) := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_pow, hP_eq, hG]
    simp
    rw [coeff_zero_eq_eval_zero]
  have hr₀_deg : ((P ^ 2 - uniG 2 f₀).coeff 0).natDegree = 8 := by
    rw [hr₀_eq, sub_eq_add_neg]
    have hlt : (-(7 * (Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 0))).natDegree <
        (a₀ ^ 2).natDegree := by
      rw [natDegree_neg, natDegree_pow, ha₀_deg]
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [natDegree_C]; norm_num))
      exact lt_of_le_of_lt natDegree_mul_le (by simp)
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow, ha₀_deg]
  have hc1 : P.coeff 1 = a₁ := by
    rw [hP_eq]; simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have hc0 : P.coeff 0 = a₀ := by
    rw [hP_eq, coeff_zero_eq_eval_zero]; simp
  exact ⟨hc1 ▸ ha₁_deg, hc0 ▸ ha₀_deg, hr₀_deg⟩

/-- **Tightness at `d = 3` (`m = 5`):**
For ANY target `f₀` and ANY field `F` with `2 ≠ 0`, `approxSqrtRing` produces constant residual `r₀`
of exact `T`-degree **`12 = 4 * 3`** (distinct from `2^3 = 8`). -/
theorem approxSqrtRing_d3_tight (h2 : (2 : F) ≠ 0) (f₀ : F[X]) :
    let inv2 := (2 : F)⁻¹
    let P := approxSqrtRing (Polynomial.C inv2) 3 (uniG 3 f₀)
    (P.coeff 2).natDegree = 2 ∧
    (P.coeff 1).natDegree = 4 ∧
    (P.coeff 0).natDegree = 6 ∧
    ((P ^ 2 - uniG 3 f₀).coeff 0).natDegree = 12 := by
  intro inv2 P
  have hinv_ne : inv2 ≠ 0 := inv_ne_zero h2
  have hG : uniG 3 f₀ =
      Polynomial.C ((Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 5 +
      Polynomial.C (7 * (Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 2 +
      f₀.map Polynomial.C := uniG_d3_eq f₀
  let a₂ : F[X] := Polynomial.C inv2 * ((Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 5))
  let a₁ : F[X] := Polynomial.C inv2 * (Polynomial.C (f₀.coeff 4) - a₂ ^ 2)
  let a₀ : F[X] := Polynomial.C inv2 * (Polynomial.C (f₀.coeff 3) - 2 * a₂ * a₁)
  have hP_eq : P = Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
    dsimp [P, approxSqrtRing, approxSqrtAuxRing]
    have hc5 : (uniG 3 f₀ - (Polynomial.X ^ 3) ^ 2).coeff 5 =
        (Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 5) := by
      rw [hG, ← pow_mul]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_map]
      norm_num
    rw [hc5]
    have hfold2 : Polynomial.C inv2 * ((Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 5)) = a₂ := rfl
    rw [hfold2]
    have hexp4 : (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2) ^ 2 =
        Polynomial.X ^ 6 + Polynomial.C (2 * a₂) * Polynomial.X ^ 5 +
        Polynomial.C (a₂ ^ 2) * Polynomial.X ^ 4 := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    have hc4 : (uniG 3 f₀ - (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2) ^ 2).coeff 4 =
        Polynomial.C (f₀.coeff 4) - a₂ ^ 2 := by
      rw [hexp4, hG]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_map]
      norm_num
    rw [hc4]
    have hfold1 : Polynomial.C inv2 * (Polynomial.C (f₀.coeff 4) - a₂ ^ 2) = a₁ := rfl
    rw [hfold1]
    have hexp3 : (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X ^ 1) ^ 2 =
        Polynomial.X ^ 6 + Polynomial.C (2 * a₂) * Polynomial.X ^ 5 +
        Polynomial.C (a₂ ^ 2 + 2 * a₁) * Polynomial.X ^ 4 +
        Polynomial.C (2 * a₂ * a₁) * Polynomial.X ^ 3 +
        Polynomial.C (a₁ ^ 2) * Polynomial.X ^ 2 := by
      simp only [pow_one, map_add, map_mul, map_pow, map_ofNat]; ring
    have hc3 : (uniG 3 f₀ - (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X ^ 1) ^ 2).coeff 3 =
        Polynomial.C (f₀.coeff 3) - 2 * a₂ * a₁ := by
      rw [hexp3, hG]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_map]
      norm_num
    rw [hc3]
    have hfold0 : Polynomial.C inv2 * (Polynomial.C (f₀.coeff 3) - 2 * a₂ * a₁) = a₀ := rfl
    rw [hfold0, pow_zero, pow_one, mul_one]
  have ha₂_deg : a₂.natDegree = 2 := by
    dsimp [a₂]; rw [natDegree_C_mul hinv_ne]; compute_degree!
  have ha₁_deg : a₁.natDegree = 4 := by
    dsimp [a₁]; rw [natDegree_C_mul hinv_ne, sub_eq_add_neg]
    have hlt : (Polynomial.C (f₀.coeff 4) : F[X]).natDegree < (-(a₂ ^ 2)).natDegree := by
      rw [natDegree_C, natDegree_neg, natDegree_pow, ha₂_deg]; norm_num
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_neg, natDegree_pow, ha₂_deg]
  have ha₀_deg : a₀.natDegree = 6 := by
    dsimp [a₀]; rw [natDegree_C_mul hinv_ne, sub_eq_add_neg]
    have hmul_deg : (2 * a₂ * a₁).natDegree = 6 := by
      have h2a_deg : (2 * a₂).natDegree = 2 := by
        rw [show (2 : F[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
          natDegree_C_mul h2, ha₂_deg]
      have h2a_ne : 2 * a₂ ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at h2a_deg; norm_num at h2a_deg
      have ha₁_ne : a₁ ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at ha₁_deg; norm_num at ha₁_deg
      rw [natDegree_mul h2a_ne ha₁_ne, h2a_deg, ha₁_deg]
    have hlt : (Polynomial.C (f₀.coeff 3) : F[X]).natDegree < (-(2 * a₂ * a₁)).natDegree := by
      rw [natDegree_C, natDegree_neg, hmul_deg]; norm_num
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_neg, hmul_deg]
  have hr₀_eq : (P ^ 2 - uniG 3 f₀).coeff 0 = a₀ ^ 2 - Polynomial.C (f₀.coeff 0) := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_pow, hP_eq, hG]; simp; rw [coeff_zero_eq_eval_zero]
  have hr₀_deg : ((P ^ 2 - uniG 3 f₀).coeff 0).natDegree = 12 := by
    rw [hr₀_eq, sub_eq_add_neg]
    have hlt : (-(Polynomial.C (f₀.coeff 0) : F[X])).natDegree < (a₀ ^ 2).natDegree := by
      rw [natDegree_neg, natDegree_C, natDegree_pow, ha₀_deg]; norm_num
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow, ha₀_deg]
  have hc2 : P.coeff 2 = a₂ := by
    rw [hP_eq]; simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have hc1 : P.coeff 1 = a₁ := by
    rw [hP_eq]; simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have hc0 : P.coeff 0 = a₀ := by
    rw [hP_eq, coeff_zero_eq_eval_zero]; simp
  exact ⟨hc2 ▸ ha₂_deg, hc1 ▸ ha₁_deg, hc0 ▸ ha₀_deg, hr₀_deg⟩

/-- **Tightness at `d = 4` (`m = 7`):**
For ANY target `f₀` and ANY field `F` with `2 ≠ 0` and `5 ≠ 0`, `approxSqrtRing` produces
constant residual `r₀` of exact `T`-degree **`16 = 4 * 4`**. -/
theorem approxSqrtRing_d4_tight (h2 : (2 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (f₀ : F[X]) :
    let inv2 := (2 : F)⁻¹
    let P := approxSqrtRing (Polynomial.C inv2) 4 (uniG 4 f₀)
    (P.coeff 0).natDegree = 8 ∧
    ((P ^ 2 - uniG 4 f₀).coeff 0).natDegree = 16 := by
  intro inv2 P
  have hinv_ne : inv2 ≠ 0 := inv_ne_zero h2
  have hG : uniG 4 f₀ =
      Polynomial.C ((Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 7 +
      Polynomial.C (7 * (Polynomial.X : F[X]) ^ 2) * Polynomial.X ^ 4 +
      f₀.map Polynomial.C := uniG_d4_eq f₀
  let a₃ : F[X] := Polynomial.C inv2 * ((Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 7))
  let a₂ : F[X] := Polynomial.C inv2 * (Polynomial.C (f₀.coeff 6) - a₃ ^ 2)
  let a₁ : F[X] := Polynomial.C inv2 * (Polynomial.C (f₀.coeff 5) - 2 * a₃ * a₂)
  let a₀ : F[X] := Polynomial.C inv2 *
    (7 * (Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 4) - (2 * a₃ * a₁ + a₂ ^ 2))
  have hP_eq : P = Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
      Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
    dsimp [P, approxSqrtRing, approxSqrtAuxRing]
    have hc7 : (uniG 4 f₀ - (Polynomial.X ^ 4) ^ 2).coeff 7 =
        (Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 7) := by
      rw [hG, ← pow_mul]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_map]
      norm_num
    rw [hc7]
    have hfold3 : Polynomial.C inv2 * ((Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 7)) = a₃ := rfl
    rw [hfold3]
    have hexp6 : (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3) ^ 2 =
        Polynomial.X ^ 8 + Polynomial.C (2 * a₃) * Polynomial.X ^ 7 +
        Polynomial.C (a₃ ^ 2) * Polynomial.X ^ 6 := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    have hc6 : (uniG 4 f₀ - (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3) ^ 2).coeff 6 =
        Polynomial.C (f₀.coeff 6) - a₃ ^ 2 := by
      rw [hexp6, hG]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_map]
      norm_num
    rw [hc6]
    have hfold2 : Polynomial.C inv2 * (Polynomial.C (f₀.coeff 6) - a₃ ^ 2) = a₂ := rfl
    rw [hfold2]
    have hexp5 : (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2) ^ 2 =
        Polynomial.X ^ 8 + Polynomial.C (2 * a₃) * Polynomial.X ^ 7 +
        Polynomial.C (a₃ ^ 2 + 2 * a₂) * Polynomial.X ^ 6 +
        Polynomial.C (2 * a₃ * a₂) * Polynomial.X ^ 5 +
        Polynomial.C (a₂ ^ 2) * Polynomial.X ^ 4 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    have hc5 : (uniG 4 f₀ - (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2) ^ 2).coeff 5 =
        Polynomial.C (f₀.coeff 5) - 2 * a₃ * a₂ := by
      rw [hexp5, hG]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_map]
      norm_num
    rw [hc5]
    have hfold1 : Polynomial.C inv2 * (Polynomial.C (f₀.coeff 5) - 2 * a₃ * a₂) = a₁ := rfl
    rw [hfold1]
    have hexp4 : (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X ^ 1) ^ 2 =
        Polynomial.X ^ 8 + Polynomial.C (2 * a₃) * Polynomial.X ^ 7 +
        Polynomial.C (a₃ ^ 2 + 2 * a₂) * Polynomial.X ^ 6 +
        Polynomial.C (2 * a₃ * a₂ + 2 * a₁) * Polynomial.X ^ 5 +
        Polynomial.C (2 * a₃ * a₁ + a₂ ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (2 * a₂ * a₁) * Polynomial.X ^ 3 +
        Polynomial.C (a₁ ^ 2) * Polynomial.X ^ 2 := by
      simp only [pow_one, map_add, map_mul, map_pow, map_ofNat]; ring
    have hc4 : (uniG 4 f₀ - (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X ^ 1) ^ 2).coeff 4 =
        7 * (Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 4) - (2 * a₃ * a₁ + a₂ ^ 2) := by
      rw [hexp4, hG]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_map]
      norm_num
    rw [hc4]
    have hfold0 : Polynomial.C inv2 *
        (7 * (Polynomial.X : F[X]) ^ 2 + Polynomial.C (f₀.coeff 4) - (2 * a₃ * a₁ + a₂ ^ 2)) = a₀ := rfl
    rw [hfold0, pow_zero, pow_one, mul_one]
  have hc0 : P.coeff 0 = a₀ := by
    rw [hP_eq, coeff_zero_eq_eval_zero]; simp
  have ha₀_le : a₀.natDegree ≤ 8 := by
    rw [← hc0]
    simpa [P, approxSqrtRing] using approxSqrt_uni_coeff_le inv2 4 f₀ 4 (le_refl 4) 0
  have ha₀_c8 : a₀.coeff 8 = -5 * inv2 ^ 7 := by
    have h21 : 2 * inv2 = 1 := mul_inv_cancel₀ h2
    have ha₃_c2 : a₃.coeff 2 = inv2 := by
      dsimp [a₃]; rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_C]; simp
    have ha₃_gt : ∀ k, 2 < k → a₃.coeff k = 0 := by
      intro k hk; dsimp [a₃]
      rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_C, ite_eq_right (by omega),
        ite_eq_right (by omega), add_zero, mul_zero]
    have ha₂_c4 : a₂.coeff 4 = -inv2 ^ 3 := by
      dsimp [a₂]
      rw [coeff_C_mul, coeff_sub, coeff_C, ite_eq_right (by norm_num), zero_sub,
        sq, coeff_mul, Finset.sum_eq_single (2, 2)]
      · rw [ha₃_c2]; ring
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        dsimp only at huv
        have hne' : u ≠ 2 ∨ v ≠ 2 :=
          if hu0 : u = 2 then Or.inr fun hv0 => hne (Prod.ext hu0 hv0) else Or.inl hu0
        by_cases hu : 2 < u
        · rw [ha₃_gt u hu, zero_mul]
        · have hv : 2 < v := by omega
          rw [ha₃_gt v hv, mul_zero]
      · simp
    have ha₂_gt : ∀ k, 4 < k → a₂.coeff k = 0 := by
      intro k hk
      dsimp [a₂]
      rw [coeff_C_mul, coeff_sub, coeff_C, ite_eq_right (by omega), zero_sub,
        sq, coeff_mul, Finset.sum_eq_zero, neg_zero, mul_zero]
      rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      dsimp only at huv
      by_cases hu : 2 < u
      · rw [ha₃_gt u hu, zero_mul]
      · have hv : 2 < v := by omega
        rw [ha₃_gt v hv, mul_zero]
    have ha₁_c6 : a₁.coeff 6 = inv2 ^ 4 := by
      dsimp [a₁]
      rw [coeff_C_mul, coeff_sub, coeff_C, ite_eq_right (by norm_num), zero_sub]
      have hterm : ((2 : F[X]) * a₃ * a₂).coeff 6 = 2 * (inv2 * (-inv2 ^ 3)) := by
        rw [mul_assoc, show (2 : F[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
          coeff_C_mul, coeff_mul, Finset.sum_eq_single (2, 4)]
        · rw [ha₃_c2, ha₂_c4]
        · rintro ⟨u, v⟩ huv hne
          rw [Finset.mem_antidiagonal] at huv
          dsimp only at huv
          have hne' : u ≠ 2 ∨ v ≠ 4 :=
            if hu0 : u = 2 then Or.inr fun hv0 => hne (Prod.ext hu0 hv0) else Or.inl hu0
          by_cases hu : 2 < u
          · rw [ha₃_gt u hu, zero_mul]
          · have hv : 4 < v := by omega
            rw [ha₂_gt v hv, mul_zero]
        · simp
      rw [hterm]
      calc inv2 * -(2 * (inv2 * -inv2 ^ 3)) = (2 * inv2) * inv2 ^ 4 := by ring
        _ = inv2 ^ 4 := by rw [h21, one_mul]
    have ha₁_gt : ∀ k, 6 < k → a₁.coeff k = 0 := by
      intro k hk
      dsimp [a₁]
      rw [coeff_C_mul, coeff_sub, coeff_C, ite_eq_right (by omega), zero_sub,
        mul_assoc, show (2 : F[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
        coeff_C_mul, coeff_mul, Finset.sum_eq_zero, mul_zero, neg_zero, mul_zero]
      rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      dsimp only at huv
      by_cases hu : 2 < u
      · rw [ha₃_gt u hu, zero_mul]
      · have hv : 4 < v := by omega
        rw [ha₂_gt v hv, mul_zero]
    dsimp [a₀]
    rw [coeff_C_mul, coeff_sub, coeff_add, coeff_C, ite_eq_right (by norm_num), add_zero]
    have h7 : ((7 : F[X]) * Polynomial.X ^ 2).coeff 8 = 0 := by
      rw [show (7 : F[X]) = Polynomial.C 7 from (map_ofNat Polynomial.C 7).symm,
        coeff_C_mul_X_pow]
      simp
    have ht1 : (2 * a₃ * a₁).coeff 8 = 2 * inv2 ^ 5 := by
      rw [mul_assoc, show (2 : F[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
        coeff_C_mul, coeff_mul, Finset.sum_eq_single (2, 6)]
      · rw [ha₃_c2, ha₁_c6]; ring
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        dsimp only at huv
        have hne' : u ≠ 2 ∨ v ≠ 6 :=
          if hu0 : u = 2 then Or.inr fun hv0 => hne (Prod.ext hu0 hv0) else Or.inl hu0
        by_cases hu : 2 < u
        · rw [ha₃_gt u hu, zero_mul]
        · have hv : 6 < v := by omega
          rw [ha₁_gt v hv, mul_zero]
      · simp
    have ht2 : (a₂ ^ 2).coeff 8 = inv2 ^ 6 := by
      rw [sq, coeff_mul, Finset.sum_eq_single (4, 4)]
      · rw [ha₂_c4]; ring
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        dsimp only at huv
        have hne' : u ≠ 4 ∨ v ≠ 4 :=
          if hu0 : u = 4 then Or.inr fun hv0 => hne (Prod.ext hu0 hv0) else Or.inl hu0
        by_cases hu : 4 < u
        · rw [ha₂_gt u hu, zero_mul]
        · have hv : 4 < v := by omega
          rw [ha₂_gt v hv, mul_zero]
      · simp
    rw [h7, zero_sub, coeff_add, ht1, ht2]
    calc inv2 * -(2 * inv2 ^ 5 + inv2 ^ 6) = -(2 * inv2) * inv2 ^ 5 - inv2 ^ 7 := by ring
      _ = -1 * inv2 ^ 5 - inv2 ^ 7 := by rw [h21]
      _ = -(2 * inv2) ^ 2 * inv2 ^ 5 - inv2 ^ 7 := by rw [h21, one_pow]
      _ = -5 * inv2 ^ 7 := by ring
  have ha₀_c8_ne : a₀.coeff 8 ≠ 0 := by
    rw [ha₀_c8]
    exact mul_ne_zero (neg_ne_zero.mpr h5) (pow_ne_zero 7 hinv_ne)
  have ha₀_deg : a₀.natDegree = 8 := natDegree_eq_of_le_of_coeff_ne_zero ha₀_le ha₀_c8_ne
  have hr₀_eq : (P ^ 2 - uniG 4 f₀).coeff 0 = a₀ ^ 2 - Polynomial.C (f₀.coeff 0) := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_pow, hP_eq, hG]; simp; rw [coeff_zero_eq_eval_zero]
  have hr₀_deg : ((P ^ 2 - uniG 4 f₀).coeff 0).natDegree = 16 := by
    rw [hr₀_eq, sub_eq_add_neg]
    have hlt : (-(Polynomial.C (f₀.coeff 0) : F[X])).natDegree < (a₀ ^ 2).natDegree := by
      rw [natDegree_neg, natDegree_C, natDegree_pow, ha₀_deg]; norm_num
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow, ha₀_deg]
  exact ⟨hc0 ▸ ha₀_deg, hr₀_deg⟩

end TightDegrees

/-! ## 3. `(H1)`-Assisted `m = 3` Elimination (`deg ≤ 4`) & Separation Theorem (`4 < 8`) -/

section H1AssistedM3

variable {F : Type*} [Field F]

/-- Linear elimination of `a₁` from `L₃ = 0` (`deg_T = 2`). -/
noncomputable def m3H1_a1 (e₁ xR : F) : F[X] :=
  Polynomial.C (2 : F)⁻¹ * (Polynomial.X ^ 2 - Polynomial.C (e₁ + xR))

/-- Linear elimination of `a₀` from `(H1)` (`deg_T ≤ 2`), avoiding the degree-4 squaring step. -/
noncomputable def m3H1_a0 (xR yR e₁ : F) : F[X] :=
  Polynomial.C yR * Polynomial.X - Polynomial.C xR * m3H1_a1 e₁ xR - Polynomial.C (xR ^ 2)

/-- Remaining `L₂` residual under `(H1)`-assisted elimination (exact degree `4`). -/
noncomputable def m3H1_eq2 (xR yR e₁ e₂ : F) : F[X] :=
  (m3H1_a1 e₁ xR) ^ 2 + 2 * m3H1_a0 xR yR e₁ - Polynomial.C (e₂ + xR * e₁)

/-- Remaining `L₁` residual under `(H1)`-assisted elimination (degree `≤ 4`). -/
noncomputable def m3H1_eq1 (xR yR e₁ e₂ e₃ : F) : F[X] :=
  2 * m3H1_a1 e₁ xR * m3H1_a0 xR yR e₁ + Polynomial.C (e₃ + xR * e₂)

/-- Remaining `L₀` residual under `(H1)`-assisted elimination (degree `≤ 4`). -/
noncomputable def m3H1_eq0 (xR yR e₁ e₃ : F) : F[X] :=
  (m3H1_a0 xR yR e₁) ^ 2 - 7 * Polynomial.X ^ 2 - Polynomial.C (xR * e₃)

theorem m3H1_degrees_le_4 (h2 : (2 : F) ≠ 0) (xR yR e₁ e₂ e₃ : F) :
    (m3H1_a1 e₁ xR).natDegree = 2 ∧
    (m3H1_a0 xR yR e₁).natDegree ≤ 2 ∧
    (m3H1_eq2 xR yR e₁ e₂).natDegree = 4 ∧
    (m3H1_eq1 xR yR e₁ e₂ e₃).natDegree ≤ 4 ∧
    (m3H1_eq0 xR yR e₁ e₃).natDegree ≤ 4 := by
  have hinv_ne : (2 : F)⁻¹ ≠ 0 := inv_ne_zero h2
  have ha1 : (m3H1_a1 e₁ xR).natDegree = 2 := by
    dsimp [m3H1_a1]; rw [natDegree_C_mul hinv_ne]; compute_degree!
  have ha0 : (m3H1_a0 xR yR e₁).natDegree ≤ 2 := by
    dsimp [m3H1_a0]
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le 2))
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_mul_le) (by rw [natDegree_C, natDegree_X]; omega)
    · exact le_trans (natDegree_mul_le) (by rw [natDegree_C, ha1])
  have heq2 : (m3H1_eq2 xR yR e₁ e₂).natDegree = 4 := by
    dsimp [m3H1_eq2]
    have h4 : ((m3H1_a1 e₁ xR) ^ 2).natDegree = 4 := by rw [natDegree_pow, ha1]
    have h2m : (2 * m3H1_a0 xR yR e₁).natDegree ≤ 2 := by
      rw [show (2 : F[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
      exact le_trans natDegree_mul_le (by rw [natDegree_C]; omega)
    have hadd : ((m3H1_a1 e₁ xR) ^ 2 + 2 * m3H1_a0 xR yR e₁).natDegree = 4 :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h4
    have hlt : (Polynomial.C (e₂ + xR * e₁) : F[X]).natDegree <
        ((m3H1_a1 e₁ xR) ^ 2 + 2 * m3H1_a0 xR yR e₁).natDegree := by
      rw [natDegree_C, hadd]; norm_num
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; exact hlt),
      hadd]
  have heq1 : (m3H1_eq1 xR yR e₁ e₂ e₃).natDegree ≤ 4 := by
    dsimp [m3H1_eq1]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le 4))
    refine le_trans natDegree_mul_le ?_
    have h2a1 : (2 * m3H1_a1 e₁ xR).natDegree ≤ 2 := by
      rw [show (2 : F[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
      exact le_trans natDegree_mul_le (by rw [natDegree_C]; omega)
    omega
  have heq0 : (m3H1_eq0 xR yR e₁ e₃).natDegree ≤ 4 := by
    dsimp [m3H1_eq0]
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le 4))
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [natDegree_pow]; omega
    · rw [show (7 : F[X]) = Polynomial.C 7 from (map_ofNat Polynomial.C 7).symm]
      exact le_trans natDegree_mul_le (by simp)
  exact ⟨ha1, ha0, heq2, heq1, heq0⟩

/-- Exact correspondence between `(H1)`-assisted evaluation at `b₀` and the integer/field
residuals `L3`. -/
theorem m3H1_equiv_L3 (h2 : (2 : F) ≠ 0) (yR xR : F) (xvec : Fin 3 → F)
    (b₀ : F) :
    let e₁ := esym3_1 xvec
    let e₂ := esym3_2 xvec
    let e₃ := esym3_3 xvec
    let a₁ := (m3H1_a1 e₁ xR).eval b₀
    let a₀ := (m3H1_a0 xR yR e₁).eval b₀
    (a₀ + xR * a₁ - yR * b₀ + xR ^ 2 = 0) ∧
    (2 * a₁ - b₀ ^ 2 + e₁ + xR = 0) ∧
    (m3H1_eq2 xR yR e₁ e₂).eval b₀ = a₁ ^ 2 + 2 * a₀ - e₂ - xR * e₁ ∧
    (m3H1_eq1 xR yR e₁ e₂ e₃).eval b₀ = 2 * a₁ * a₀ + e₃ + xR * e₂ ∧
    (m3H1_eq0 xR yR e₁ e₃).eval b₀ = a₀ ^ 2 - 7 * b₀ ^ 2 - xR * e₃ := by
  have h2inv : 2 * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  intro e₁ e₂ e₃ a₁ a₀
  have ha₁ : a₁ = (2 : F)⁻¹ * (b₀ ^ 2 - (e₁ + xR)) := by
    dsimp [a₁, m3H1_a1]; simp [eval_mul, eval_sub, eval_pow, eval_X, eval_C]
  have ha₀ : a₀ = yR * b₀ - xR * a₁ - xR ^ 2 := by
    dsimp [a₀, m3H1_a0]; simp only [eval_sub, eval_mul, eval_C, eval_X]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha₀]; ring
  · rw [ha₁]
    linear_combination (b₀ ^ 2 - (e₁ + xR)) * h2inv
  · dsimp [m3H1_eq2, a₀, a₁]
    simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_ofNat, eval_C]
    ring
  · dsimp [m3H1_eq1, a₀, a₁]
    simp only [eval_add, eval_mul, eval_ofNat, eval_C]
    ring
  · dsimp [m3H1_eq0, a₀, a₁]
    simp only [eval_sub, eval_pow, eval_mul, eval_ofNat, eval_X, eval_C]

/-- **Headline Degree Separation Theorem for `secp256k1` (`m = 3, 5, 7`).**
Formally verifies over `ZMod p_secp` that `(2 : ZMod p_secp) ≠ 0`, `(5 : ZMod p_secp) ≠ 0`,
`(H1)`-assisted `m = 3` reaches exact univariate degree `4` vs. `8` for `approxSqrtRing`, and
`approxSqrtRing` gives `4 * d ∈ {8, 12, 16}` (strictly separating `12 ≠ 2^3 = 8` at `d = 3`). -/
theorem secp_m3_m5_m7_exact_degrees (xR yR e₁ e₂ e₃ : ZMod p_secp)
    (f₃ f₅ f₇ : (ZMod p_secp)[X]) :
    (m3H1_eq2 xR yR e₁ e₂).natDegree = 4 ∧
    ((approxSqrtRing (Polynomial.C (2 : ZMod p_secp)⁻¹) 2 (uniG 2 f₃) ^ 2 -
        uniG 2 f₃).coeff 0).natDegree = 8 ∧
    ((approxSqrtRing (Polynomial.C (2 : ZMod p_secp)⁻¹) 3 (uniG 3 f₅) ^ 2 -
        uniG 3 f₅).coeff 0).natDegree = 12 ∧
    ((approxSqrtRing (Polynomial.C (2 : ZMod p_secp)⁻¹) 4 (uniG 4 f₇) ^ 2 -
        uniG 4 f₇).coeff 0).natDegree = 16 ∧
    (4 : ℕ) < 8 ∧ (12 : ℕ) ≠ 2 ^ 3 := by
  have h2 : (2 : ZMod p_secp) ≠ 0 := by
    intro h0
    have hdvd : p_secp ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p_secp).mp h0
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have h3 := p_secp_gt_3
    omega
  have h5 : (5 : ZMod p_secp) ≠ 0 := by
    intro h0
    have hdvd : p_secp ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p_secp).mp h0
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hgt : 5 < p_secp := by unfold p_secp; norm_num
    omega
  refine ⟨(m3H1_degrees_le_4 h2 xR yR e₁ e₂ e₃).2.2.1,
    (approxSqrtRing_d2_tight h2 f₃).2.2,
    (approxSqrtRing_d3_tight h2 f₅).2.2.2,
    (approxSqrtRing_d4_tight h2 h5 f₇).2,
    by decide, by decide⟩

end H1AssistedM3

/-! ## 4. Uncollapsed Total-Degree Bounds (`c` fixed vs. Joint `(x, c)`) -/

section UncollapsedDegrees

variable {F : Type*} [Field F]

/-- Elementary symmetric total degree: joint `x`-variables give `deg(e_k) ≤ k`. -/
theorem esym3_totalDegree_le (x : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) F)
    (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (esym3_1 x).totalDegree ≤ 1 ∧
    (esym3_2 x).totalDegree ≤ 2 ∧
    (esym3_3 x).totalDegree ≤ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold esym3_1
    refine le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hx 0) (hx 1))) (hx 2))
  · unfold esym3_2
    refine le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add (hx 0) (hx 1)))
        (le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add (hx 0) (hx 2)))))
      (le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add (hx 1) (hx 2))))
  · unfold esym3_3
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add
      (le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add (hx 0) (hx 1))) (hx 2))

theorem esym5_totalDegree_le (x : Fin 5 → MvPolynomial (Fin 5 ⊕ Fin 5) F)
    (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (esym5_1 x).totalDegree ≤ 1 ∧
    (esym5_2 x).totalDegree ≤ 2 ∧
    (esym5_3 x).totalDegree ≤ 3 ∧
    (esym5_4 x).totalDegree ≤ 4 ∧
    (esym5_5 x).totalDegree ≤ 5 := by
  have madd : ∀ {k : ℕ} {p q : MvPolynomial (Fin 5 ⊕ Fin 5) F},
      p.totalDegree ≤ k → q.totalDegree ≤ k → (p + q).totalDegree ≤ k := fun hp hq =>
    le_trans (MvPolynomial.totalDegree_add _ _) (max_le hp hq)
  have hm2 : ∀ a b : Fin 5, (x a * x b).totalDegree ≤ 2 := fun a b =>
    le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add (hx a) (hx b))
  have hm3 : ∀ a b c : Fin 5, (x a * x b * x c).totalDegree ≤ 3 := fun a b c =>
    le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add (hm2 a b) (hx c))
  have hm4 : ∀ a b c d : Fin 5, (x a * x b * x c * x d).totalDegree ≤ 4 := fun a b c d =>
    le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add (hm3 a b c) (hx d))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold esym5_1
    exact madd (madd (madd (madd (hx 0) (hx 1)) (hx 2)) (hx 3)) (hx 4)
  · unfold esym5_2
    exact madd (madd (madd (madd (madd (madd (madd (madd (madd (hm2 0 1) (hm2 0 2)) (hm2 0 3))
      (hm2 0 4)) (hm2 1 2)) (hm2 1 3)) (hm2 1 4)) (hm2 2 3)) (hm2 2 4)) (hm2 3 4)
  · unfold esym5_3
    exact madd (madd (madd (madd (madd (madd (madd (madd (madd (hm3 0 1 2) (hm3 0 1 3))
      (hm3 0 1 4)) (hm3 0 2 3)) (hm3 0 2 4)) (hm3 0 3 4)) (hm3 1 2 3)) (hm3 1 2 4))
      (hm3 1 3 4)) (hm3 2 3 4)
  · unfold esym5_4
    exact madd (madd (madd (madd (hm4 0 1 2 3) (hm4 0 1 2 4)) (hm4 0 1 3 4)) (hm4 0 2 3 4))
      (hm4 1 2 3 4)
  · unfold esym5_5
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (add_le_add (hm4 0 1 2 3) (hx 4))

/-- Uncollapsed quadratic bound in `c` (`totalDegree ≤ 2`) and cubic joint bound in `(x, c)`
(`totalDegree ≤ 3`) for `m = 3`. -/
theorem L3_totalDegree_bounds {F : Type*} [Field F] (xR yR : F) :
    let cFix : Fin 3 → MvPolynomial (Fin 3) F := MvPolynomial.X
    let xFix : Fin 3 → MvPolynomial (Fin 3) F := fun i => MvPolynomial.C (yR * (i.1 : F) + xR)
    let tpFix : Fin 5 → MvPolynomial (Fin 3) F := ![
      cFix 0 + MvPolynomial.C xR * cFix 1 - MvPolynomial.C yR * cFix 2 + MvPolynomial.C (xR ^ 2),
      2 * cFix 1 - cFix 2 ^ 2 + (esym3_1 xFix + MvPolynomial.C xR),
      cFix 1 ^ 2 + 2 * cFix 0 - esym3_2 xFix - MvPolynomial.C xR * esym3_1 xFix,
      2 * cFix 1 * cFix 0 + esym3_3 xFix + MvPolynomial.C xR * esym3_2 xFix,
      cFix 0 ^ 2 - 7 * cFix 2 ^ 2 - MvPolynomial.C xR * esym3_3 xFix]
    (tpFix 0).totalDegree ≤ 1 ∧ (∀ k : Fin 5, (tpFix k).totalDegree ≤ 2) := by
  have madd : ∀ {k : ℕ} {p q : MvPolynomial (Fin 3) F},
      p.totalDegree ≤ k → q.totalDegree ≤ k → (p + q).totalDegree ≤ k := fun hp hq =>
    le_trans (MvPolynomial.totalDegree_add _ _) (max_le hp hq)
  have msub : ∀ {k : ℕ} {p q : MvPolynomial (Fin 3) F},
      p.totalDegree ≤ k → q.totalDegree ≤ k → (p - q).totalDegree ≤ k := fun hp hq =>
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hp hq)
  have hc : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) F).totalDegree ≤ 1 :=
    fun i => (MvPolynomial.totalDegree_X i).le
  intro cFix xFix tpFix
  have hex1 : (esym3_1 xFix).totalDegree = 0 := by
    unfold esym3_1 xFix; simp only [← map_add]; rw [MvPolynomial.totalDegree_C]
  have hex2 : (esym3_2 xFix).totalDegree = 0 := by
    unfold esym3_2 xFix; simp only [← map_mul, ← map_add]; rw [MvPolynomial.totalDegree_C]
  have hex3 : (esym3_3 xFix).totalDegree = 0 := by
    unfold esym3_3 xFix; simp only [← map_mul]; rw [MvPolynomial.totalDegree_C]
  have hC_mul_le : ∀ (a : F) (p : MvPolynomial (Fin 3) F) {k : ℕ},
      p.totalDegree ≤ k → (MvPolynomial.C a * p).totalDegree ≤ k := fun a p {k} hp =>
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hp)
  have h0 : (tpFix 0).totalDegree ≤ 1 := by
    dsimp [tpFix, cFix]
    refine madd (msub (madd (hc 0) (hC_mul_le xR _ (hc 1))) (hC_mul_le yR _ (hc 2)))
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1)
  refine ⟨h0, fun k => ?_⟩
  fin_cases k
  · exact le_trans h0 (by norm_num)
  · dsimp [tpFix, cFix]
    refine madd (msub (by
        rw [show (2 : MvPolynomial (Fin 3) F) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
        exact hC_mul_le 2 _ (le_trans (hc 1) (by norm_num)))
      (le_trans (MvPolynomial.totalDegree_pow _ 2) (by have := hc 2; omega)))
      (madd (by rw [hex1]; norm_num) (by rw [MvPolynomial.totalDegree_C]; norm_num))
  · dsimp [tpFix, cFix]
    refine msub (msub (madd
      (le_trans (MvPolynomial.totalDegree_pow _ 2) (by have := hc 1; omega))
      (by
        rw [show (2 : MvPolynomial (Fin 3) F) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
        exact hC_mul_le 2 _ (le_trans (hc 0) (by norm_num))))
      (by rw [hex2]; norm_num))
      (hC_mul_le xR _ (by rw [hex1]; norm_num))
  · dsimp [tpFix, cFix]
    have h2c1 : ((2 : MvPolynomial (Fin 3) F) * MvPolynomial.X 1).totalDegree ≤ 1 := by
      rw [show (2 : MvPolynomial (Fin 3) F) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
      exact hC_mul_le 2 _ (hc 1)
    refine madd (madd (le_trans (MvPolynomial.totalDegree_mul _ _)
        (le_trans (add_le_add h2c1 (hc 0)) (by norm_num)))
      (by rw [hex3]; norm_num))
      (hC_mul_le xR _ (by rw [hex2]; norm_num))
  · dsimp [tpFix, cFix]
    refine msub (msub
      (le_trans (MvPolynomial.totalDegree_pow _ 2) (by have := hc 0; omega))
      (by
        rw [show (7 : MvPolynomial (Fin 3) F) = MvPolynomial.C 7 from (map_ofNat MvPolynomial.C 7).symm]
        exact hC_mul_le 7 _ (le_trans (MvPolynomial.totalDegree_pow _ 2) (by have := hc 2; omega))))
      (hC_mul_le xR _ (by rw [hex3]; norm_num))

end UncollapsedDegrees

end QRR
