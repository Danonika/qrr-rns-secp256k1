import QRR.PolyElim

/-!
# Half-Dimension Witness Collapse via Exact Monic Polynomial Approximate Square Root

This module proves that over any field `F` with `(2 : F) ≠ 0`, the `d` coefficients of the monic
polynomial `P(X)` in Theorem 2 (`QRR/Soundness.lean`) are uniquely and explicitly determined by
`(Q(X), x_0, ..., x_{2d-2}, xR)` through a `d`-step downward triangular recursion (`approxSqrt`).

## Main Results
- `approxSqrt_monic`, `approxSqrt_natDegree`, `approxSqrt_sq_sub_coeff_ge`, `approxSqrt_unique`,
  `existsUnique_monic_sq_sub_deg_lt`: Exact existence and uniqueness of the monic degree-`d`
  polynomial square-root truncation matching the top `d + 1` coefficients of any monic degree-`2d`
  polynomial `H`.
- `qrr_half_dim_bijection`: For any odd `m = 2d - 1 ≥ 3`, an exact bijection between valid
  `m`-point decompositions `∑ i, (x_i, y_i) = R` and `(d - 1)`-tuples `b : Fin (d - 1) → F`
  satisfying `d + 1` equations (`H1` plus the bottom `d` coefficients of `H2`), cutting witness
  dimension by more than half (from `2d - 1` down to `d - 1`).
- `qrr_m3_single_scalar_equiv`: Explicit closed-form `m = 3` (`d = 2`) reduction collapsing the
  3-variable quadratic witness `(c_0, c_1, c_2)` to a single scalar `b₀ ∈ F` solving 3 degree-4
  univariate equations.
-/

namespace QRR

open Polynomial
open WeierstrassCurve.Affine

section ApproxSqrt

variable {F : Type*} [Field F]

/-- Downward triangular recursion computing the top `k` sub-leading coefficients of the monic
degree-`d` approximate square root of `H`. -/
noncomputable def approxSqrtAux (d : ℕ) (H : F[X]) : ℕ → F[X]
  | 0 => X ^ d
  | k + 1 =>
    let P := approxSqrtAux d H k
    let j := d - 1 - k
    let c := (H.coeff (d + j) - (P ^ 2).coeff (d + j)) / 2
    P + C c * X ^ j

/-- Explicit monic degree-`d` polynomial approximate square root matching the top `d + 1`
coefficients (`X^(2d)` down to `X^d`) of a monic degree-`2d` polynomial `H`. -/
noncomputable def approxSqrt (d : ℕ) (H : F[X]) : F[X] :=
  approxSqrtAux d H d

private lemma approxSqrtAux_spec (h2 : (2 : F) ≠ 0) {d : ℕ} {H : F[X]}
    (hH_mon : H.Monic) (hH_deg : H.natDegree = 2 * d) :
    ∀ k ≤ d,
      (approxSqrtAux d H k).Monic ∧
      (approxSqrtAux d H k).natDegree = d ∧
      (∀ m, 2 * d - k ≤ m → ((approxSqrtAux d H k) ^ 2 - H).coeff m = 0) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨monic_X_pow d, natDegree_X_pow d, fun m hm => ?_⟩
    simp only [approxSqrtAux, coeff_sub, ← pow_mul]
    rw [mul_comm d 2, coeff_X_pow]
    by_cases heq : m = 2 * d
    · subst heq
      rw [ite_eq_left rfl, ← hH_deg, ← leadingCoeff, hH_mon.leadingCoeff, sub_self]
    · rw [ite_eq_right (fun h => heq h)]
      have hgt : H.natDegree < m := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt, sub_self]
  | succ k ih =>
    rcases ih (by omega) with ⟨hP_mon, hP_deg, hP_top⟩
    set P := approxSqrtAux d H k
    set j := d - 1 - k
    set c := (H.coeff (d + j) - (P ^ 2).coeff (d + j)) / 2
    have hj_lt : j < d := by omega
    have hdj : d + j = 2 * d - (k + 1) := by omega
    have hP'_eq : approxSqrtAux d H (k + 1) = P + C c * X ^ j := rfl
    have hP'_coeff_ge : ∀ n, d ≤ n → (P + C c * X ^ j).coeff n = P.coeff n := by
      intro n hn
      rw [coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero]
    have hP'_deg : (P + C c * X ^ j).natDegree = d := by
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        rw [hP'_coeff_ge n (Nat.le_of_lt hn), coeff_eq_zero_of_natDegree_lt (by omega)]
      · apply le_natDegree_of_ne_zero
        rw [hP'_coeff_ge d le_rfl, ← hP_deg, ← leadingCoeff, hP_mon.leadingCoeff]
        exact one_ne_zero
    have hP'_mon : (P + C c * X ^ j).Monic := by
      rw [Monic.def, leadingCoeff, hP'_deg, hP'_coeff_ge d le_rfl, ← hP_deg, ← leadingCoeff]
      exact hP_mon.leadingCoeff
    refine ⟨hP'_eq ▸ hP'_mon, hP'_eq ▸ hP'_deg, fun m hm => ?_⟩
    rw [hP'_eq]
    have hexp : (P + C c * X ^ j) ^ 2 =
        P ^ 2 + C (2 * c) * (X ^ j * P) + C (c ^ 2) * X ^ (2 * j) := by
      rw [C_mul, C_pow, map_ofNat]
      ring
    rw [hexp, coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_C_mul_X_pow]
    have hjm : j ≤ m := by omega
    have h2j_ne : m ≠ 2 * j := by omega
    rw [ite_eq_left hjm, ite_eq_right h2j_ne, add_zero]
    by_cases hm_eq : m = d + j
    · subst hm_eq
      have hsub : d + j - j = d := by omega
      rw [hsub, ← hP_deg, ← leadingCoeff, hP_mon.leadingCoeff, mul_one]
      have h2c : 2 * c = H.coeff (d + j) - (P ^ 2).coeff (d + j) := mul_div_cancel₀ _ h2
      rw [h2c]
      simp only [hP_deg]
      ring
    · have hmj_gt : P.natDegree < m - j := by omega
      rw [coeff_eq_zero_of_natDegree_lt hmj_gt, mul_zero, add_zero]
      have hm_prev : 2 * d - k ≤ m := by omega
      have hprev := hP_top m hm_prev
      rwa [coeff_sub] at hprev

lemma approxSqrt_monic (h2 : (2 : F) ≠ 0) {d : ℕ} {H : F[X]}
    (hH_mon : H.Monic) (hH_deg : H.natDegree = 2 * d) :
    (approxSqrt d H).Monic :=
  (approxSqrtAux_spec h2 hH_mon hH_deg d le_rfl).1

lemma approxSqrt_natDegree (h2 : (2 : F) ≠ 0) {d : ℕ} {H : F[X]}
    (hH_mon : H.Monic) (hH_deg : H.natDegree = 2 * d) :
    (approxSqrt d H).natDegree = d :=
  (approxSqrtAux_spec h2 hH_mon hH_deg d le_rfl).2.1

theorem approxSqrt_sq_sub_coeff_ge (h2 : (2 : F) ≠ 0) {d : ℕ} {H : F[X]}
    (hH_mon : H.Monic) (hH_deg : H.natDegree = 2 * d) :
    ∀ m, d ≤ m → ((approxSqrt d H) ^ 2 - H).coeff m = 0 := by
  have h := (approxSqrtAux_spec h2 hH_mon hH_deg d le_rfl).2.2
  intro m hm
  exact h m (by omega)

/-- Uniqueness of the monic degree-`d` approximate polynomial square root. -/
theorem approxSqrt_unique (h2 : (2 : F) ≠ 0) {d : ℕ} {H P₁ P₂ : F[X]}
    (hP1_mon : P₁.Monic) (hP1_deg : P₁.natDegree = d)
    (hP2_mon : P₂.Monic) (hP2_deg : P₂.natDegree = d)
    (h1 : ∀ m, d ≤ m → (P₁ ^ 2 - H).coeff m = 0)
    (h2_eq : ∀ m, d ≤ m → (P₂ ^ 2 - H).coeff m = 0) :
    P₁ = P₂ := by
  by_contra hne
  have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hadd_deg : (P₁ + P₂).natDegree = d := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
    · apply le_natDegree_of_ne_zero
      rw [coeff_add, ← hP1_deg, ← leadingCoeff, hP1_mon.leadingCoeff,
        hP1_deg, ← hP2_deg, ← leadingCoeff, hP2_mon.leadingCoeff]
      simpa [one_add_one_eq_two] using h2
  have hadd_ne : P₁ + P₂ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : F[X] => p.coeff d) h0
    rw [coeff_add, coeff_zero, ← hP1_deg, ← leadingCoeff, hP1_mon.leadingCoeff,
      hP1_deg, ← hP2_deg, ← leadingCoeff, hP2_mon.leadingCoeff] at hc
    exact h2 (by simpa [one_add_one_eq_two] using hc)
  have hprod_ne : (P₁ - P₂) * (P₁ + P₂) ≠ 0 := mul_ne_zero hsub_ne hadd_ne
  have hprod_deg : ((P₁ - P₂) * (P₁ + P₂)).natDegree = (P₁ - P₂).natDegree + d := by
    rw [natDegree_mul hsub_ne hadd_ne, hadd_deg]
  have hlead_ne : ((P₁ - P₂) * (P₁ + P₂)).coeff ((P₁ - P₂).natDegree + d) ≠ 0 := by
    rw [← hprod_deg, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hprod_ne
  have hprod_eq : (P₁ - P₂) * (P₁ + P₂) = (P₁ ^ 2 - H) - (P₂ ^ 2 - H) := by ring
  have hzero : ((P₁ - P₂) * (P₁ + P₂)).coeff ((P₁ - P₂).natDegree + d) = 0 := by
    rw [hprod_eq, coeff_sub, h1 _ (Nat.le_add_left d _), h2_eq _ (Nat.le_add_left d _), sub_self]
  exact hlead_ne hzero

/-- Existence and uniqueness of the monic degree-`d` polynomial approximate square root. -/
theorem existsUnique_monic_sq_sub_deg_lt (h2 : (2 : F) ≠ 0) {d : ℕ} {H : F[X]}
    (hH_mon : H.Monic) (hH_deg : H.natDegree = 2 * d) :
    ∃! P : F[X], P.Monic ∧ P.natDegree = d ∧ ∀ m, d ≤ m → (P ^ 2 - H).coeff m = 0 := by
  refine ⟨approxSqrt d H,
    ⟨approxSqrt_monic h2 hH_mon hH_deg, approxSqrt_natDegree h2 hH_mon hH_deg,
      approxSqrt_sq_sub_coeff_ge h2 hH_mon hH_deg⟩, ?_⟩
  rintro P ⟨hPm, hPd, hPt⟩
  exact approxSqrt_unique h2 hPm hPd
    (approxSqrt_monic h2 hH_mon hH_deg) (approxSqrt_natDegree h2 hH_mon hH_deg)
    hPt (approxSqrt_sq_sub_coeff_ge h2 hH_mon hH_deg)

end ApproxSqrt

section HalfDimBijection

variable {F : Type*} [Field F]

/-- The monic degree-`2d` polynomial `T(X) + Q_b(X)^2 (X^3 + 7)`. -/
noncomputable def collapsedTarget {d : ℕ} (xR : F) (x : Fin (2 * d - 1) → F)
    (b : Fin (d - 1) → F) : F[X] :=
  targetPoly xR x + (Q_poly b) ^ 2 * (X ^ 3 + C 7)

/-- The uniquely determined monic degree-`d` witness polynomial `P*(b)` recovered from `Q_b`. -/
noncomputable def collapsedP {d : ℕ} (xR : F) (x : Fin (2 * d - 1) → F)
    (b : Fin (d - 1) → F) : F[X] :=
  approxSqrt d (collapsedTarget xR x b)

private lemma Q_sq_curve_coeff_eq_zero {d : ℕ} (hd : 2 ≤ d) (b : Fin (d - 1) → F)
    {n : ℕ} (hn : 2 * d ≤ n) :
    ((Q_poly b) ^ 2 * (X ^ 3 + C 7)).coeff n = 0 := by
  have hQ_deg : (Q_poly b).natDegree ≤ d - 2 := by
    have hd_le := Q_poly_degree_le hd b
    exact natDegree_le_of_degree_le hd_le
  have hQ2_deg : ((Q_poly b) ^ 2).natDegree ≤ 2 * (d - 2) :=
    (natDegree_pow_le).trans (by omega)
  have hcub_deg : (X ^ 3 + C (7 : F)).natDegree ≤ 3 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [natDegree_X_pow]
    · simp
  have hprod_deg : ((Q_poly b) ^ 2 * (X ^ 3 + C 7)).natDegree ≤ 2 * (d - 2) + 3 :=
    le_trans natDegree_mul_le (add_le_add hQ2_deg hcub_deg)
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma collapsedTarget_natDegree {d : ℕ} (hd : 2 ≤ d) (xR : F)
    (x : Fin (2 * d - 1) → F) (b : Fin (d - 1) → F) :
    (collapsedTarget xR x b).natDegree = 2 * d := by
  have hT_mon : (targetPoly xR x).Monic := targetPoly_monic xR x
  have hT_deg : (targetPoly xR x).natDegree = 2 * d := by
    rw [targetPoly_natDegree]; omega
  have hc_top : (targetPoly xR x).coeff (2 * d) = 1 := by
    simpa [← hT_deg] using hT_mon.leadingCoeff
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [collapsedTarget, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
      Q_sq_curve_coeff_eq_zero hd b (by omega), add_zero]
  · apply le_natDegree_of_ne_zero
    rw [collapsedTarget, coeff_add, Q_sq_curve_coeff_eq_zero hd b le_rfl, add_zero, hc_top]
    exact one_ne_zero

lemma collapsedTarget_monic {d : ℕ} (hd : 2 ≤ d) (xR : F)
    (x : Fin (2 * d - 1) → F) (b : Fin (d - 1) → F) :
    (collapsedTarget xR x b).Monic := by
  have hT_mon : (targetPoly xR x).Monic := targetPoly_monic xR x
  have hT_deg : (targetPoly xR x).natDegree = 2 * d := by
    rw [targetPoly_natDegree]; omega
  have hc_top : (targetPoly xR x).coeff (2 * d) = 1 := by
    simpa [← hT_deg] using hT_mon.leadingCoeff
  rw [Monic.def, leadingCoeff, collapsedTarget_natDegree hd xR x b, collapsedTarget, coeff_add,
    Q_sq_curve_coeff_eq_zero hd b le_rfl, add_zero, hc_top]

private lemma P_poly_of_coeffs {d : ℕ} {P : F[X]} (hmon : P.Monic) (hdeg : P.natDegree = d) :
    P_poly (fun k : Fin d => P.coeff k.1) = P := by
  ext n
  by_cases hn : n < d
  · exact P_poly_coeff_lt _ hn
  · rw [P_poly_coeff_ge _ (Nat.le_of_not_lt hn)]
    by_cases heq : n = d
    · subst heq; rw [ite_eq_left rfl, ← hdeg, ← leadingCoeff, hmon.leadingCoeff]
    · rw [ite_eq_right heq, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **Theorem (Half-Dimension Witness Collapse, General Odd `m = 2d - 1 ≥ 3`).**
Over any field `F` with `2 ≠ 0`, eliminating `P = collapsedP xR x b` establishes an exact
bijection between valid `m`-point decompositions summing to `R` and `(d - 1)`-tuples
`b : Fin (d - 1) → F` satisfying only `d + 1` equations (`H1` and the bottom `d` coefficients of
`H2`). -/
noncomputable def qrr_half_dim_bijection [DecidableEq F] [(secpCurve F).IsElliptic]
    (h2 : (2 : F) ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    {xR yR : F} (hR : (secpCurve F).Equation xR yR)
    {x : Fin (2 * d - 1) → F} (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i) :
    { y : Fin (2 * d - 1) → F //
        ∃ hy : ∀ i, (secpCurve F).Equation (x i) (y i),
          (∑ i : Fin (2 * d - 1), Point.mk (hy i)) = Point.mk hR } ≃
      { b : Fin (d - 1) → F //
        H1 (collapsedP xR x b) (Q_poly b) xR yR ∧
        ∀ k < d, (F_poly (collapsedP xR x b) (Q_poly b) - targetPoly xR x).coeff k = 0 } := by
  have hsub_eq : ∀ (P : F[X]) (b : Fin (d - 1) → F),
      F_poly P (Q_poly b) - targetPoly xR x = P ^ 2 - collapsedTarget xR x b := by
    intro P b; unfold F_poly collapsedTarget; ring
  let eCollapse :
      { ab : (Fin d → F) × (Fin (d - 1) → F) //
        H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧ H2 (P_poly ab.1) (Q_poly ab.2) xR x } ≃
      { b : Fin (d - 1) → F //
        H1 (collapsedP xR x b) (Q_poly b) xR yR ∧
        ∀ k < d, (F_poly (collapsedP xR x b) (Q_poly b) - targetPoly xR x).coeff k = 0 } :=
    { toFun := fun ⟨⟨a, b⟩, h1, h2_eq⟩ =>
        have hP_eq : P_poly a = collapsedP xR x b := by
          apply approxSqrt_unique h2 (P_poly_monic a) (P_poly_natDegree a)
            (approxSqrt_monic h2 (collapsedTarget_monic hd xR x b)
              (collapsedTarget_natDegree hd xR x b))
            (approxSqrt_natDegree h2 (collapsedTarget_monic hd xR x b)
              (collapsedTarget_natDegree hd xR x b))
          · intro m _
            rw [← hsub_eq, h2_eq, sub_self, coeff_zero]
          · exact approxSqrt_sq_sub_coeff_ge h2 (collapsedTarget_monic hd xR x b)
              (collapsedTarget_natDegree hd xR x b)
        ⟨b, hP_eq ▸ h1, fun k _ => by rw [← hP_eq, h2_eq, sub_self, coeff_zero]⟩
      invFun := fun ⟨b, h1, hbot⟩ =>
        let P := collapsedP xR x b
        have hP_mon : P.Monic := approxSqrt_monic h2 (collapsedTarget_monic hd xR x b)
          (collapsedTarget_natDegree hd xR x b)
        have hP_deg : P.natDegree = d := approxSqrt_natDegree h2 (collapsedTarget_monic hd xR x b)
          (collapsedTarget_natDegree hd xR x b)
        let a : Fin d → F := fun k => P.coeff k.1
        have ha_eq : P_poly a = P := P_poly_of_coeffs hP_mon hP_deg
        ⟨(a, b), ha_eq.symm ▸ h1, by
          unfold H2
          rw [ha_eq]
          apply sub_eq_zero.mp
          ext n
          rw [coeff_zero]
          by_cases hn : n < d
          · exact hbot n hn
          · rw [hsub_eq]
            exact approxSqrt_sq_sub_coeff_ge h2 (collapsedTarget_monic hd xR x b)
              (collapsedTarget_natDegree hd xR x b) n (Nat.le_of_not_lt hn)⟩
      left_inv := fun ⟨⟨a, b⟩, _, h2_eq⟩ => by
        dsimp only
        have hP_eq : P_poly a = collapsedP xR x b := by
          apply approxSqrt_unique h2 (P_poly_monic a) (P_poly_natDegree a)
            (approxSqrt_monic h2 (collapsedTarget_monic hd xR x b)
              (collapsedTarget_natDegree hd xR x b))
            (approxSqrt_natDegree h2 (collapsedTarget_monic hd xR x b)
              (collapsedTarget_natDegree hd xR x b))
          · intro m _
            rw [← hsub_eq, h2_eq, sub_self, coeff_zero]
          · exact approxSqrt_sq_sub_coeff_ge h2 (collapsedTarget_monic hd xR x b)
              (collapsedTarget_natDegree hd xR x b)
        apply Subtype.ext
        apply Prod.ext
        · ext k
          change (collapsedP xR x b).coeff k.1 = a k
          rw [← hP_eq, P_poly_coeff_lt a k.2]
        · rfl
      right_inv := fun ⟨_, _, _⟩ => Subtype.ext rfl }
  exact (qrr_bijection hd hR hx_inj hxR).trans eCollapse

/-! ## Explicit Single-Scalar Collapse for `m = 3` (`d = 2`) -/

/-- Closed-form `a₁` recovered from the single scalar `b₀` in the `m = 3` system. -/
noncomputable def m3_a1 (xR : F) (x : Fin 3 → F) (b0 : F) : F :=
  (b0 ^ 2 - esym3_1 x - xR) / 2

/-- Closed-form `a₀` recovered from `b₀` via `(H1)`, keeping `a₀` quadratic in `b₀`. -/
noncomputable def m3_a0 (xR yR : F) (x : Fin 3 → F) (b0 : F) : F :=
  yR * b0 - xR * m3_a1 xR x b0 - xR ^ 2

/-- **Explicit Single-Scalar `m = 3` Bijection**:
For `m = 3` (`d = 2`) over any field `F` with `2 ≠ 0`, valid 3-point decompositions summing to `R`
are in exact bijection with single-scalar roots `b₀ ∈ F` of three degree-4 equations. -/
noncomputable def qrr_m3_single_scalar_equiv [DecidableEq F] [(secpCurve F).IsElliptic]
    (h2 : (2 : F) ≠ 0) {xR yR : F} (hR : (secpCurve F).Equation xR yR)
    {x : Fin 3 → F} (hx_inj : Function.Injective x) (hxR : ∀ i, xR ≠ x i) :
    { y : Fin 3 → F //
        ∃ hy : ∀ i, (secpCurve F).Equation (x i) (y i),
          (∑ i : Fin 3, Point.mk (hy i)) = Point.mk hR } ≃
      { b0 : F //
        (m3_a1 xR x b0) ^ 2 + 2 * m3_a0 xR yR x b0 - esym3_2 x - xR * esym3_1 x = 0 ∧
        2 * m3_a1 xR x b0 * m3_a0 xR yR x b0 + esym3_3 x + xR * esym3_2 x = 0 ∧
        (m3_a0 xR yR x b0) ^ 2 - 7 * b0 ^ 2 - xR * esym3_3 x = 0 } := by
  have hpoly_diff : ∀ (a : Fin 2 → F) (b : Fin 1 → F),
      F_poly (P_poly a) (Q_poly (d := 2) b) - targetPoly xR x =
        C (2 * a 1 - b 0 ^ 2 + esym3_1 x + xR) * X ^ 3 +
        C (a 1 ^ 2 + 2 * a 0 - esym3_2 x - xR * esym3_1 x) * X ^ 2 +
        C (2 * a 1 * a 0 + esym3_3 x + xR * esym3_2 x) * X +
        C (a 0 ^ 2 - 7 * b 0 ^ 2 - xR * esym3_3 x) := by
    intro a b
    unfold F_poly targetPoly P_poly Q_poly
    rw [Fin.sum_univ_two, Fin.sum_univ_one, prod_X_sub_C_3]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, map_add, map_sub,
      map_mul, map_pow, map_ofNat]
    ring
  have hH1_eval : ∀ (a : Fin 2 → F) (b : Fin 1 → F),
      H1 (P_poly a) (Q_poly (d := 2) b) xR yR ↔
        a 0 + xR * a 1 - yR * b 0 + xR ^ 2 = 0 := by
    intro a b
    unfold H1 P_poly Q_poly
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, eval_add, eval_mul,
      eval_pow, eval_X, eval_C]
    constructor <;> intro h <;> linear_combination h
  have hH2_iff : ∀ (a : Fin 2 → F) (b : Fin 1 → F),
      H2 (P_poly a) (Q_poly (d := 2) b) xR x ↔
        2 * a 1 - b 0 ^ 2 + esym3_1 x + xR = 0 ∧
        a 1 ^ 2 + 2 * a 0 - esym3_2 x - xR * esym3_1 x = 0 ∧
        2 * a 1 * a 0 + esym3_3 x + xR * esym3_2 x = 0 ∧
        a 0 ^ 2 - 7 * b 0 ^ 2 - xR * esym3_3 x = 0 := by
    intro a b
    unfold H2
    rw [← sub_eq_zero, hpoly_diff]
    constructor
    · intro h
      have c3 := congrArg (fun p : F[X] => p.coeff 3) h
      have c2 := congrArg (fun p : F[X] => p.coeff 2) h
      have c1 := congrArg (fun p : F[X] => p.coeff 1) h
      have c0 := congrArg (fun p : F[X] => p.coeff 0) h
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at c3 c2 c1 c0
      exact ⟨by simpa using c3, by simpa using c2, by simpa using c1, by simpa using c0⟩
    · rintro ⟨h3, h2', h1', h0'⟩
      rw [h3, h2', h1', h0']; simp
  let eScalar :
      { ab : (Fin 2 → F) × (Fin 1 → F) //
        H1 (P_poly ab.1) (Q_poly (d := 2) ab.2) xR yR ∧
        H2 (P_poly ab.1) (Q_poly (d := 2) ab.2) xR x } ≃
      { b0 : F //
        (m3_a1 xR x b0) ^ 2 + 2 * m3_a0 xR yR x b0 - esym3_2 x - xR * esym3_1 x = 0 ∧
        2 * m3_a1 xR x b0 * m3_a0 xR yR x b0 + esym3_3 x + xR * esym3_2 x = 0 ∧
        (m3_a0 xR yR x b0) ^ 2 - 7 * b0 ^ 2 - xR * esym3_3 x = 0 } :=
    { toFun := fun ⟨⟨a, b⟩, h1, h2_eq⟩ =>
        ⟨b 0, by
          have h1' := (hH1_eval a b).mp h1
          have ⟨hc3, hc2, hc1, hc0⟩ := (hH2_iff a b).mp h2_eq
          have ha1 : a 1 = m3_a1 xR x (b 0) := by
            unfold m3_a1; rw [eq_div_iff h2]; linear_combination hc3
          have ha0 : a 0 = m3_a0 xR yR x (b 0) := by
            unfold m3_a0; rw [← ha1]; linear_combination h1'
          refine ⟨?_, ?_, ?_⟩
          · rw [← ha1, ← ha0]; exact hc2
          · rw [← ha1, ← ha0]; exact hc1
          · rw [← ha0]; exact hc0⟩
      invFun := fun ⟨b0, hc2, hc1, hc0⟩ =>
        let a : Fin 2 → F := ![m3_a0 xR yR x b0, m3_a1 xR x b0]
        let b : Fin 1 → F := ![b0]
        ⟨(a, b),
          (hH1_eval a b).mpr (by
            simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, m3_a0]; ring),
          (hH2_iff a b).mpr ⟨by
            simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, m3_a1]
            have hmul : 2 * ((b0 ^ 2 - esym3_1 x - xR) / 2) = b0 ^ 2 - esym3_1 x - xR :=
              mul_div_cancel₀ _ h2
            linear_combination hmul,
            by simpa [a, b] using hc2,
            by simpa [a, b] using hc1,
            by simpa [a, b] using hc0⟩⟩
      left_inv := fun ⟨⟨a, b⟩, h1, h2_eq⟩ => by
        dsimp only
        have h1' := (hH1_eval a b).mp h1
        have ⟨hc3, _, _, _⟩ := (hH2_iff a b).mp h2_eq
        have ha1 : a 1 = m3_a1 xR x (b 0) := by
          unfold m3_a1; rw [eq_div_iff h2]; linear_combination hc3
        have ha0 : a 0 = m3_a0 xR yR x (b 0) := by
          unfold m3_a0; rw [← ha1]; linear_combination h1'
        apply Subtype.ext
        apply Prod.ext
        · ext i; fin_cases i
          · exact ha0.symm
          · exact ha1.symm
        · ext i; fin_cases i; rfl
      right_inv := fun ⟨_, _, _, _⟩ => Subtype.ext (by simp) }
  exact (qrr_bijection (d := 2) (by norm_num) hR hx_inj hxR).trans eScalar

end HalfDimBijection

end QRR
