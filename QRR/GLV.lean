import QRR.BTN

/-!
# GLV Endomorphism Symmetry, Sign Equivariance, and Disjoint 3-Coset Counting

This module establishes the Galois–GLV symmetry structure of the secp256k1 Quadratic Riemann–Roch
(QRR) formulation and proves that evaluating the same `qrrBTN` family across the 3-element GLV
orbit `{R, φ(R), φ²(R)}` yields an exact, zero-overlap partition-function sum over three pairwise
disjoint coset factor bases in `E(F_p)`:

1. **Concrete secp256k1 primitive cube root `beta_secp`:**
   Zero-`native_decide`, kernel-checked verification that `beta_secp < p_secp`,
   `beta_secp ^ 2 + beta_secp + 1 = 0`, `beta_secp ^ 3 = 1`, and `beta_secp ≠ 1`.
2. **Elliptic curve endomorphism `glvEndo`:**
   For any field `F` with `(secpCurve F).IsElliptic` and `ω ^ 2 + ω + 1 = 0`,
   `φ_ω(x, y) := (ω * x, y)` is an `AddMonoidHom` satisfying `φ_ω³ = id` and
   `φ_ω² + φ_ω + id = 0` when `ω ≠ 1`.
3. **Homogeneous Semaev and QRR `(H1, H2)` equivariance:**
   - `S3 (ω x₁) (ω x₂) (ω x₃) = ω * S3 x₁ x₂ x₃` (`S3_glv_scale`);
   - Exact equivalences on monic Riemann–Roch witnesses `(P, Q)` under both GLV scaling
     `(a_k ↦ ω^{d-k} a_k, b_k ↦ ω^{d-k} b_k)` and negation `(P, Q) ↦ (P, -Q)`.
4. **Unconditional 3-coset disjointness and exact 3-coset counting:**
   Using the Eisenstein norm bound `0 < x² + x y + y² < 3 * (2^r)^2 ≤ p_secp` (valid for all
   `r ≤ 127`, hence `r ∈ {86, 52, 37}`), the three factor bases `F_k := β^k · (0, 2^r)`
   (`k ∈ Fin 3`) are pairwise disjoint in `ZMod p_secp`. Consequently,
   `(qrrBTN_m tp).Z + (qrrBTN_m (targetGLV2 tp)).Z + (qrrBTN_m (targetGLV1 tp)).Z` equals
   the exact cardinality of distinct-coset-ordered point decompositions of `R` across
   `F_0 ⊔ F_1 ⊔ F_2`.
-/

namespace QRR

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-! ## 1. Concrete secp256k1 GLV Cube Root of Unity `beta_secp` -/

section ConcreteBetaSecp

/-- The secp256k1 primitive cube root of unity `β ∈ [0, p_secp)` satisfying
`β^2 + β + 1 ≡ 0 (mod p_secp)` (`0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee`). -/
def beta_secp_nat : ℕ :=
  55594575648329892869085402983802832744385952214688224221778511981742606582254

/-- The complementary primitive cube root `β^2 mod p_secp`
(`0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766aa3ec693d68e6afa40`). -/
def beta_secp_sq_nat : ℕ :=
  60197513588986302554485582024885075108884032450952339817679072026166228089408

/-- `beta_secp_nat` viewed as a field element of `ZMod p_secp`. -/
def beta_secp : ZMod p_secp := (beta_secp_nat : ZMod p_secp)

lemma beta_secp_pos : 0 < beta_secp_nat := by
  unfold beta_secp_nat; norm_num

lemma beta_secp_gt_one : 1 < beta_secp_nat := by
  unfold beta_secp_nat; norm_num

lemma beta_secp_lt : beta_secp_nat < p_secp := by
  unfold beta_secp_nat p_secp; norm_num

lemma beta_secp_sq_nat_lt : beta_secp_sq_nat < p_secp := by
  unfold beta_secp_sq_nat p_secp; norm_num

lemma beta_secp_add_sq_add_one : beta_secp_nat + beta_secp_sq_nat + 1 = p_secp := by
  unfold beta_secp_nat beta_secp_sq_nat p_secp; norm_num

theorem beta_secp_sq_add_add_one : beta_secp ^ 2 + beta_secp + 1 = 0 := by
  unfold beta_secp
  have hcast : ((beta_secp_nat ^ 2 + beta_secp_nat + 1 : ℕ) : ZMod p_secp) =
      (beta_secp_nat : ZMod p_secp) ^ 2 + (beta_secp_nat : ZMod p_secp) + 1 := by
    push_cast; ring
  rw [← hcast, ZMod.natCast_eq_zero_iff]
  refine ⟨26692297046159697023221301508138409497602950309272737873543598905544192531517, ?_⟩
  unfold beta_secp_nat p_secp
  norm_num

theorem beta_secp_cube : beta_secp ^ 3 = 1 := by
  linear_combination (beta_secp - 1) * beta_secp_sq_add_add_one

theorem beta_secp_ne_zero : beta_secp ≠ 0 := by
  intro h
  have hdvd : p_secp ∣ beta_secp_nat := (ZMod.natCast_eq_zero_iff beta_secp_nat p_secp).mp h
  have hle := Nat.le_of_dvd beta_secp_pos hdvd
  exact absurd hle (not_le_of_gt beta_secp_lt)

theorem beta_secp_ne_one : beta_secp ≠ 1 := by
  intro h
  have hnat : ((beta_secp_nat : ZMod p_secp)) = ((1 : ℕ) : ZMod p_secp) := by
    simpa [beta_secp] using h
  rw [ZMod.natCast_eq_natCast_iff] at hnat
  have h1 : 1 < p_secp := lt_trans (by norm_num) p_secp_gt_3
  rw [Nat.ModEq, Nat.mod_eq_of_lt beta_secp_lt, Nat.mod_eq_of_lt h1] at hnat
  have hgt := beta_secp_gt_one
  omega

theorem beta_secp_sq_eq : beta_secp ^ 2 = (beta_secp_sq_nat : ZMod p_secp) := by
  have hp0 : ((p_secp : ℕ) : ZMod p_secp) = 0 := by simp
  have hsum : (beta_secp_nat : ZMod p_secp) + (beta_secp_sq_nat : ZMod p_secp) + 1 = 0 := by
    have := congrArg (Nat.cast : ℕ → ZMod p_secp) beta_secp_add_sq_add_one
    push_cast at this
    rwa [hp0] at this
  have h0 : beta_secp ^ 2 + beta_secp + 1 = 0 := beta_secp_sq_add_add_one
  change beta_secp + (beta_secp_sq_nat : ZMod p_secp) + 1 = 0 at hsum
  linear_combination h0 - hsum

theorem beta_secp_sq_ne_one : beta_secp ^ 2 ≠ 1 := by
  intro h
  have hm := congrArg (· * beta_secp) h
  have h1 : beta_secp = 1 := by linear_combination -hm + beta_secp_cube
  exact beta_secp_ne_one h1

theorem beta_secp_inv : beta_secp⁻¹ = beta_secp ^ 2 := by
  have : Fact (Nat.Prime p_secp) := ⟨p_secp_prime⟩
  have hmul : beta_secp * beta_secp⁻¹ = 1 := mul_inv_cancel₀ beta_secp_ne_zero
  linear_combination (beta_secp ^ 2) * hmul - (beta_secp⁻¹) * beta_secp_cube

end ConcreteBetaSecp

/-! ## 2. General GLV Endomorphism `φ_ω : E(F) →+ E(F)` and Homogeneous Semaev Identity -/

section GeneralGLV

private lemma omega_cube {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

private lemma omega_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h0
  rw [h0] at hω
  norm_num at hω

private lemma glv_equation {F : Type*} [Field F] {ω : F} (hω3 : ω ^ 3 = 1)
    {x y : F} (h : (secpCurve F).Equation x y) :
    (secpCurve F).Equation (ω * x) y := by
  rw [secpCurve_equation_iff] at h ⊢
  calc
    y ^ 2 = x ^ 3 + 7 := h
    _ = ω ^ 3 * x ^ 3 + 7 := by rw [hω3, one_mul]
    _ = (ω * x) ^ 3 + 7 := by ring

section SemaevGLV

/-- **GLV Homogeneity of 2-Term Semaev Polynomial `S₃`.**
For any `ω` with `ω^3 = 1` over a commutative ring, `S₃(ω x₁, ω x₂, ω x₃) = ω * S₃(x₁, x₂, x₃)`. -/
theorem S3_glv_scale {R : Type*} [CommRing R] {ω : R} (hω3 : ω ^ 3 = 1) (x₁ x₂ x₃ : R) :
    S3 (ω * x₁) (ω * x₂) (ω * x₃) = ω * S3 x₁ x₂ x₃ := by
  rw [S3_eq_symmetric, S3_eq_symmetric]
  unfold e1_3 e2_3 e3_3
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω * ω ^ 3 := by ring
      _ = ω * 1 := by rw [hω3]
      _ = ω := mul_one ω
  calc
    (ω * x₁ * (ω * x₂) + ω * x₂ * (ω * x₃) + ω * x₁ * (ω * x₃)) ^ 2 -
        4 * (ω * x₁ + ω * x₂ + ω * x₃) * (ω * x₁ * (ω * x₂) * (ω * x₃) + 7)
        = ω ^ 4 * (x₁ * x₂ + x₂ * x₃ + x₁ * x₃) ^ 2 -
            4 * ω * (x₁ + x₂ + x₃) * (ω ^ 3 * (x₁ * x₂ * x₃) + 7) := by ring
    _ = ω * (x₁ * x₂ + x₂ * x₃ + x₁ * x₃) ^ 2 -
          4 * ω * (x₁ + x₂ + x₃) * (1 * (x₁ * x₂ * x₃) + 7) := by rw [hω4, hω3]
    _ = ω * ((x₁ * x₂ + x₂ * x₃ + x₁ * x₃) ^ 2 -
          4 * (x₁ + x₂ + x₃) * (x₁ * x₂ * x₃ + 7)) := by ring

end SemaevGLV

section GLVGroupHom

variable {F : Type*} [Field F] [DecidableEq F]

private lemma glv_slope_eq {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (x₁ x₂ y₁ y₂ : F) :
    (secpCurve F).slope (ω * x₁) (ω * x₂) y₁ y₂ = ω ^ 2 * (secpCurve F).slope x₁ x₂ y₁ y₂ := by
  have hω_ne : ω ≠ 0 := omega_ne_zero hω
  have hω3 : ω ^ 3 = 1 := omega_cube hω
  by_cases hx : x₁ = x₂
  · have hωx : ω * x₁ = ω * x₂ := congrArg (ω * ·) hx
    rw [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.slope,
      ite_eq_left hx, ite_eq_left hωx]
    simp only [secpCurve_negY]
    by_cases hy : y₁ = -y₂
    · rw [ite_eq_left hy, ite_eq_left hy, mul_zero]
    · rw [ite_eq_right hy, ite_eq_right hy]
      simp only [secpCurve_a₁, secpCurve_a₂, secpCurve_a₄]
      ring
  · have hωx : ω * x₁ ≠ ω * x₂ := fun h => hx (mul_left_cancel₀ hω_ne h)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hωx]
    have hdiff : ω * x₁ - ω * x₂ ≠ 0 := sub_ne_zero.mpr hωx
    have hdiff0 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [mul_div_assoc', div_eq_div_iff hdiff hdiff0]
    calc
      (y₁ - y₂) * (x₁ - x₂) = (y₁ - y₂) * (x₁ - x₂) * 1 := (mul_one _).symm
      _ = (y₁ - y₂) * (x₁ - x₂) * ω ^ 3 := by rw [hω3]
      _ = ω ^ 2 * (y₁ - y₂) * (ω * x₁ - ω * x₂) := by ring

variable [(secpCurve F).IsElliptic]

private def glvMap (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    (secpCurve F).Point → (secpCurve F).Point
  | 0 => 0
  | .some _ _ h => Point.mk (glv_equation (omega_cube hω) h.1)

private lemma glvMap_add (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    (P Q : (secpCurve F).Point) :
    glvMap ω hω (P + Q) = glvMap ω hω P + glvMap ω hω Q := by
  have hω_ne : ω ≠ 0 := omega_ne_zero hω
  have hω3 : ω ^ 3 = 1 := omega_cube hω
  have hω4 : ω ^ 4 = ω := by
    calc ω ^ 4 = ω * ω ^ 3 := by ring
      _ = ω := by rw [hω3, mul_one]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change glvMap ω hω (0 + Q) = glvMap ω hω 0 + glvMap ω hω Q
    change glvMap ω hω (0 + Q) = 0 + glvMap ω hω Q
    rw [zero_add, zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change glvMap ω hω (Point.some x₁ y₁ h₁ + 0) = glvMap ω hω (Point.some x₁ y₁ h₁) + 0
    rw [add_zero, add_zero]
  change glvMap ω hω (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
    Point.mk (glv_equation hω3 h₁.1) + Point.mk (glv_equation hω3 h₂.1)
  by_cases hcond : x₁ = x₂ ∧ y₁ = (secpCurve F).negY x₂ y₂
  · have hcond' : ω * x₁ = ω * x₂ ∧ y₁ = (secpCurve F).negY (ω * x₂) y₂ := by
      refine ⟨congrArg (ω * ·) hcond.1, ?_⟩
      simpa [secpCurve_negY] using hcond.2
    rw [Point.add_of_Y_eq hcond.1 hcond.2]
    change (0 : (secpCurve F).Point) = Point.some (ω * x₁) y₁ _ + Point.some (ω * x₂) y₂ _
    rw [Point.add_of_Y_eq hcond'.1 hcond'.2]
  · have hcond' : ¬ (ω * x₁ = ω * x₂ ∧ y₁ = (secpCurve F).negY (ω * x₂) y₂) := by
      rintro ⟨hx, hy⟩
      apply hcond
      refine ⟨mul_left_cancel₀ hω_ne hx, ?_⟩
      simpa [secpCurve_negY] using hy
    rw [Point.add_some hcond]
    change Point.mk (glv_equation hω3 (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hcond).1) =
      Point.some (ω * x₁) y₁ _ + Point.some (ω * x₂) y₂ _
    rw [Point.add_some hcond', Point.mk, Point.some.injEq]
    set ℓ := (secpCurve F).slope x₁ x₂ y₁ y₂
    set ℓ' := (secpCurve F).slope (ω * x₁) (ω * x₂) y₁ y₂
    have hℓ : ℓ' = ω ^ 2 * ℓ := glv_slope_eq hω x₁ x₂ y₁ y₂
    have haddX : ω * (secpCurve F).addX x₁ x₂ ℓ = (secpCurve F).addX (ω * x₁) (ω * x₂) ℓ' := by
      simp only [WeierstrassCurve.Affine.addX, secpCurve_a₁, secpCurve_a₂, hℓ]
      linear_combination (ℓ ^ 2) * hω4.symm
    have haddY : (secpCurve F).addY x₁ x₂ y₁ ℓ = (secpCurve F).addY (ω * x₁) (ω * x₂) y₁ ℓ' := by
      simp only [WeierstrassCurve.Affine.addY, secpCurve_negY, WeierstrassCurve.Affine.negAddY]
      rw [← haddX, hℓ]
      linear_combination -(ℓ * ((secpCurve F).addX x₁ x₂ ℓ - x₁)) * hω3.symm
    exact ⟨haddX, haddY⟩

/-- **GLV Curve Endomorphism `φ_ω : E(F) →+ E(F)` on `y^2 = x^3 + 7`.**
Maps `O ↦ O` and `(x, y) ↦ (ω x, y)` whenever `ω^2 + ω + 1 = 0`. -/
def glvEndo (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    (secpCurve F).Point →+ (secpCurve F).Point where
  toFun := glvMap ω hω
  map_zero' := rfl
  map_add' := glvMap_add ω hω

@[simp]
theorem glvEndo_apply_mk (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    {x y : F} (h : (secpCurve F).Equation x y) :
    glvEndo ω hω (Point.mk h) = Point.mk (glv_equation (omega_cube hω) h) :=
  rfl

theorem glvEndo_comp_self_cube (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    (P : (secpCurve F).Point) :
    glvEndo ω hω (glvEndo ω hω (glvEndo ω hω P)) = P := by
  have hω3 : ω ^ 3 = 1 := omega_cube hω
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Point.mk (glv_equation hω3 (glv_equation hω3 (glv_equation hω3 h.1))) =
      Point.some x y h
    rw [Point.mk, Point.some.injEq]
    refine ⟨?_, rfl⟩
    calc
      ω * (ω * (ω * x)) = ω ^ 3 * x := by ring
      _ = 1 * x := by rw [hω3]
      _ = x := one_mul x

omit [DecidableEq F] in
private lemma secpCurve_delta_ne_zero : (secpCurve F).Δ ≠ 0 :=
  (WeierstrassCurve.IsElliptic.isUnit (W := secpCurve F)).ne_zero

omit [DecidableEq F] in
private lemma secpCurve_char_ne_two : (2 : F) ≠ 0 := by
  have hΔ : (secpCurve F).Δ ≠ 0 := secpCurve_delta_ne_zero
  rw [secpCurve_delta] at hΔ
  intro h2
  apply hΔ
  have hfac : (-21168 : F) = 2 * (-10584 : F) := by norm_num
  rw [hfac, h2, zero_mul]

/-- **Characteristic Equation `φ_ω² + φ_ω + id = 0` on `E(F)`.**
For any primitive cube root `ω ≠ 1` solving `ω^2 + ω + 1 = 0`, every affine point and `0` satisfies
`φ_ω(φ_ω(P)) + φ_ω(P) + P = 0` in `E(F)`. -/
theorem glvEndo_char_poly (ω : F) (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1)
    (P : (secpCurve F).Point) :
    glvEndo ω hω (glvEndo ω hω P) + glvEndo ω hω P + P = 0 := by
  have hω_ne0 : ω ≠ 0 := omega_ne_zero hω
  have hω2_ne : ω ^ 2 ≠ ω := by
    intro h
    have : ω * (ω - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact hω_ne0 h0
    · exact hω_ne (sub_eq_zero.mp h1)
  rcases P with _ | ⟨x, y, h⟩
  · change (0 : (secpCurve F).Point) + 0 + 0 = 0
    rw [add_zero, add_zero]
  change Point.some (ω * (ω * x)) y _ + Point.some (ω * x) y _ + Point.some x y h = 0
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y ≠ 0 := by
      intro hy
      have heq : y ^ 2 = (0 : F) ^ 3 + 7 := (secpCurve_equation_iff 0 y).mp h.1
      rw [hy] at heq
      have h7 : (7 : F) = 0 := by linear_combination -heq
      have hΔ : (secpCurve F).Δ ≠ 0 := secpCurve_delta_ne_zero
      rw [secpCurve_delta] at hΔ
      apply hΔ
      calc
        (-21168 : F) = 7 * (-3024) := by norm_num
        _ = 0 * (-3024) := by rw [h7]
        _ = 0 := zero_mul _
    have hy_neg : y ≠ (secpCurve F).negY (ω * 0) y := by
      rw [secpCurve_negY]
      intro hy
      have h2y : 2 * y = 0 := by linear_combination hy
      rcases mul_eq_zero.mp h2y with h2 | hy'
      · exact secpCurve_char_ne_two h2
      · exact hy0 hy'
    have hcond : ¬ (ω * (ω * 0) = ω * 0 ∧ y = (secpCurve F).negY (ω * 0) y) :=
      fun hc => hy_neg hc.2
    rw [Point.add_some hcond]
    have hω0 : ω * (ω * 0) = 0 := by ring
    have hω1 : ω * 0 = 0 := by ring
    have hsl : (secpCurve F).slope (ω * (ω * 0)) (ω * 0) y y = 0 := by
      rw [hω0, hω1, WeierstrassCurve.Affine.slope, ite_eq_left rfl,
        ite_eq_right (by simpa [hω1] using hy_neg)]
      simp only [secpCurve_a₁, secpCurve_a₂, secpCurve_a₄]
      ring
    have hx_add : (secpCurve F).addX (ω * (ω * 0)) (ω * 0)
        ((secpCurve F).slope (ω * (ω * 0)) (ω * 0) y y) = 0 := by
      rw [hsl]
      simp only [hω1, WeierstrassCurve.Affine.addX, secpCurve_a₁, secpCurve_a₂]
      ring
    have hy_add : (secpCurve F).addY (ω * (ω * 0)) (ω * 0) y
        ((secpCurve F).slope (ω * (ω * 0)) (ω * 0) y y) = -y := by
      rw [hsl]
      simp only [hω1, WeierstrassCurve.Affine.addY, secpCurve_negY,
        WeierstrassCurve.Affine.negAddY]
      ring
    exact Point.add_of_Y_eq hx_add (by rw [hy_add, secpCurve_negY])
  · have hx_ne : ω * (ω * x) ≠ ω * x := fun heq =>
      hω2_ne (mul_right_cancel₀ hx0 (by linear_combination heq))
    rw [Point.add_of_X_ne hx_ne]
    have hsl : (secpCurve F).slope (ω * (ω * x)) (ω * x) y y = 0 := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
      ring
    have hx_add : (secpCurve F).addX (ω * (ω * x)) (ω * x)
        ((secpCurve F).slope (ω * (ω * x)) (ω * x) y y) = x := by
      simp only [WeierstrassCurve.Affine.addX, hsl, secpCurve_a₁, secpCurve_a₂]
      linear_combination -x * hω
    have hy_add : (secpCurve F).addY (ω * (ω * x)) (ω * x) y
        ((secpCurve F).slope (ω * (ω * x)) (ω * x) y y) = -y := by
      simp only [WeierstrassCurve.Affine.addY, secpCurve_negY,
        WeierstrassCurve.Affine.negAddY, hsl]
      ring
    exact Point.add_of_Y_eq hx_add (by simp [hy_add])

end GLVGroupHom

end GeneralGLV

/-! ## 3. Exact `(H1, H2)` Equivariance Under GLV Scaling & Negation -/

section QRREquivariance

variable {R : Type*} [CommRing R]

/-- GLV-scaled polynomial coefficients for `P(x)`: sends `a_k ↦ ω^(d - k) a_k`. -/
def glvCoeffP {d : ℕ} (ω : R) (a : Fin d → R) : Fin d → R :=
  fun k => ω ^ (d - k.1) * a k

/-- GLV-scaled polynomial coefficients for `Q(x)`: sends `b_k ↦ ω^(d - k) b_k`. -/
def glvCoeffQ {d : ℕ} (ω : R) (b : Fin (d - 1) → R) : Fin (d - 1) → R :=
  fun k => ω ^ (d - k.1) * b k

lemma P_poly_glv_eval {d : ℕ} (ω : R) (a : Fin d → R) (z : R) :
    (P_poly (glvCoeffP ω a)).eval (ω * z) = ω ^ d * (P_poly a).eval z := by
  unfold P_poly glvCoeffP
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [mul_pow, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  have hpow : ω ^ (d - k.1) * ω ^ k.1 = ω ^ d := by
    rw [← pow_add, Nat.sub_add_cancel k.2.le]
  calc
    ω ^ (d - k.1) * a k * (ω ^ k.1 * z ^ k.1) =
        (ω ^ (d - k.1) * ω ^ k.1) * (a k * z ^ k.1) := by ring
    _ = ω ^ d * (a k * z ^ k.1) := by rw [hpow]

lemma Q_poly_glv_eval {d : ℕ} (ω : R) (b : Fin (d - 1) → R) (z : R) :
    (Q_poly (glvCoeffQ ω b)).eval (ω * z) = ω ^ d * (Q_poly b).eval z := by
  unfold Q_poly glvCoeffQ
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  have hk_le : k.1 ≤ d := le_trans k.2.le (Nat.sub_le d 1)
  have hpow : ω ^ (d - k.1) * ω ^ k.1 = ω ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  calc
    ω ^ (d - k.1) * b k * (ω ^ k.1 * z ^ k.1) =
        (ω ^ (d - k.1) * ω ^ k.1) * (b k * z ^ k.1) := by ring
    _ = ω ^ d * (b k * z ^ k.1) := by rw [hpow]

lemma P_poly_glv_comp {d : ℕ} (ω : R) (a : Fin d → R) :
    (P_poly (glvCoeffP ω a)).comp (C ω * X) = C (ω ^ d) * P_poly a := by
  unfold P_poly glvCoeffP
  simp only [add_comp, pow_comp, X_comp, sum_comp, mul_comp, C_comp]
  rw [mul_pow, ← C_pow, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← C_pow]
  have hpow : ω ^ (d - k.1) * ω ^ k.1 = ω ^ d := by
    rw [← pow_add, Nat.sub_add_cancel k.2.le]
  calc
    C (ω ^ (d - k.1) * a k) * (C (ω ^ k.1) * X ^ k.1) =
        C (ω ^ (d - k.1) * ω ^ k.1) * (C (a k) * X ^ k.1) := by simp only [map_mul]; ring
    _ = C (ω ^ d) * (C (a k) * X ^ k.1) := by rw [hpow]

lemma Q_poly_glv_comp {d : ℕ} (ω : R) (b : Fin (d - 1) → R) :
    (Q_poly (glvCoeffQ ω b)).comp (C ω * X) = C (ω ^ d) * Q_poly b := by
  unfold Q_poly glvCoeffQ
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← C_pow]
  have hk_le : k.1 ≤ d := le_trans k.2.le (Nat.sub_le d 1)
  have hpow : ω ^ (d - k.1) * ω ^ k.1 = ω ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  calc
    C (ω ^ (d - k.1) * b k) * (C (ω ^ k.1) * X ^ k.1) =
        C (ω ^ (d - k.1) * ω ^ k.1) * (C (b k) * X ^ k.1) := by simp only [map_mul]; ring
    _ = C (ω ^ d) * (C (b k) * X ^ k.1) := by rw [hpow]

private lemma targetPoly_glv_comp {m : ℕ} (ω xR : R) (x : Fin m → R) :
    (targetPoly (ω * xR) (fun i => ω * x i)).comp (C ω * X) =
      C (ω ^ (m + 1)) * targetPoly xR x := by
  unfold targetPoly
  rw [mul_comp, sub_comp, X_comp, C_comp]
  rw [← coe_compRingHom_apply, map_prod, coe_compRingHom]
  have h1 : C ω * X - C (ω * xR) = C ω * (X - C xR) := by
    simp only [map_mul]; ring
  have h2 : (∏ i : Fin m, (X - C (ω * x i)).comp (C ω * X)) =
      C (ω ^ m) * ∏ i : Fin m, (X - C (x i)) := by
    have hpt : ∀ i : Fin m, (X - C (ω * x i)).comp (C ω * X) = C ω * (X - C (x i)) := fun i => by
      rw [sub_comp, X_comp, C_comp]; simp only [map_mul]; ring
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← C_pow]
  rw [h1, h2]
  have hp : ω * ω ^ m = ω ^ (m + 1) := (pow_succ' ω m).symm
  calc
    C ω * (X - C xR) * (C (ω ^ m) * ∏ i : Fin m, (X - C (x i))) =
        C (ω * ω ^ m) * ((X - C xR) * ∏ i : Fin m, (X - C (x i))) := by
      simp only [map_mul]; ring
    _ = C (ω ^ (m + 1)) * ((X - C xR) * ∏ i : Fin m, (X - C (x i))) := by rw [hp]

theorem H1_glv_iff [IsDomain R] {d : ℕ} {ω : R} (hω3 : ω ^ 3 = 1)
    (a : Fin d → R) (b : Fin (d - 1) → R) (xR yR : R) :
    H1 (P_poly (glvCoeffP ω a)) (Q_poly (glvCoeffQ ω b)) (ω * xR) yR ↔
      H1 (P_poly a) (Q_poly b) xR yR := by
  have hω_ne : ω ≠ 0 := by
    intro h0
    rw [h0] at hω3
    norm_num at hω3
  have hpow_ne : ω ^ d ≠ 0 := pow_ne_zero d hω_ne
  unfold H1
  rw [P_poly_glv_eval, Q_poly_glv_eval]
  have hfac : ω ^ d * (P_poly a).eval xR - ω ^ d * (Q_poly b).eval xR * yR =
      ω ^ d * ((P_poly a).eval xR - (Q_poly b).eval xR * yR) := by ring
  rw [hfac, mul_eq_zero, or_iff_right hpow_ne]

theorem H2_glv_iff [IsDomain R] {d : ℕ} (hd : 1 ≤ d) {ω : R} (hω3 : ω ^ 3 = 1)
    (a : Fin d → R) (b : Fin (d - 1) → R) (xR : R) (x : Fin (2 * d - 1) → R) :
    H2 (P_poly (glvCoeffP ω a)) (Q_poly (glvCoeffQ ω b)) (ω * xR) (fun i => ω * x i) ↔
      H2 (P_poly a) (Q_poly b) xR x := by
  have hω_ne : ω ≠ 0 := by
    intro h0
    rw [h0] at hω3
    norm_num at hω3
  have hm : 2 * d - 1 + 1 = 2 * d := by omega
  have comp_cancel : ∀ (f g : R[X]), f.comp (C ω * X) = g.comp (C ω * X) → f = g := by
    intro f g hfg
    have hcomp := congrArg (fun p : R[X] => p.comp (C (ω ^ 2) * X)) hfg
    have hline : (C ω * X).comp (C (ω ^ 2) * X) = X := by
      rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        show ω * ω ^ 2 = ω ^ 3 from by ring, hω3, C_1, one_mul]
    simpa only [comp_assoc, hline, comp_X] using hcomp
  have comp_lhs : (F_poly (P_poly (glvCoeffP ω a)) (Q_poly (glvCoeffQ ω b))).comp (C ω * X) =
      C (ω ^ (2 * d)) * F_poly (P_poly a) (Q_poly b) := by
    unfold F_poly
    rw [sub_comp, pow_comp, mul_comp, pow_comp, add_comp, pow_comp, X_comp, C_comp,
      P_poly_glv_comp, Q_poly_glv_comp]
    have hx3 : (C ω * X) ^ 3 + C 7 = X ^ 3 + C 7 := by
      rw [mul_pow, ← C_pow, hω3, C_1, one_mul]
    rw [hx3]
    have hpow2d : (C (ω ^ d)) ^ 2 = C (ω ^ (2 * d)) := by
      rw [← C_pow, ← pow_mul]; congr 1; ring
    calc
      (C (ω ^ d) * P_poly a) ^ 2 - (C (ω ^ d) * Q_poly b) ^ 2 * (X ^ 3 + C 7) =
          (C (ω ^ d)) ^ 2 * (P_poly a ^ 2 - Q_poly b ^ 2 * (X ^ 3 + C 7)) := by ring
      _ = C (ω ^ (2 * d)) * (P_poly a ^ 2 - Q_poly b ^ 2 * (X ^ 3 + C 7)) := by rw [hpow2d]
  unfold H2
  constructor
  · intro h
    have hc := congrArg (fun p : R[X] => p.comp (C ω * X)) h
    rw [comp_lhs, targetPoly_glv_comp, hm] at hc
    have hc_eq : C (ω ^ (2 * d)) * (F_poly (P_poly a) (Q_poly b) - targetPoly xR x) = 0 := by
      linear_combination hc
    have hC_ne : C (ω ^ (2 * d)) ≠ (0 : R[X]) := C_ne_zero.mpr (pow_ne_zero _ hω_ne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc_eq).resolve_left hC_ne)
  · intro h
    apply comp_cancel
    rw [comp_lhs, targetPoly_glv_comp, hm, h]

/-- Explicit bijection between monic QRR witnesses `(a, b)` for `(xR, yR, x)` and those for
`(ω * xR, yR, ω * x)`. -/
def qrr_glv_witness_equiv [IsDomain R] {d : ℕ} (hd : 1 ≤ d) {ω : R} (hω3 : ω ^ 3 = 1)
    (xR yR : R) (x : Fin (2 * d - 1) → R) :
    { ab : (Fin d → R) × (Fin (d - 1) → R) //
        H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧ H2 (P_poly ab.1) (Q_poly ab.2) xR x } ≃
      { ab : (Fin d → R) × (Fin (d - 1) → R) //
        H1 (P_poly ab.1) (Q_poly ab.2) (ω * xR) yR ∧
        H2 (P_poly ab.1) (Q_poly ab.2) (ω * xR) (fun i => ω * x i) } where
  toFun s := ⟨(glvCoeffP ω s.1.1, glvCoeffQ ω s.1.2),
    (H1_glv_iff hω3 _ _ xR yR).mpr s.2.1,
    (H2_glv_iff hd hω3 _ _ xR x).mpr s.2.2⟩
  invFun s := ⟨(glvCoeffP (ω ^ 2) s.1.1, glvCoeffQ (ω ^ 2) s.1.2), by
    have hω6 : (ω ^ 2) ^ 3 = 1 := by
      calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hω3, one_pow]
    have h1 := (H1_glv_iff hω6 s.1.1 s.1.2 (ω * xR) yR).mpr s.2.1
    have h2 := (H2_glv_iff hd hω6 s.1.1 s.1.2 (ω * xR) (fun i => ω * x i)).mpr s.2.2
    have hrx : ω ^ 2 * (ω * xR) = xR := by
      calc ω ^ 2 * (ω * xR) = ω ^ 3 * xR := by ring
        _ = xR := by rw [hω3, one_mul]
    have hxi : (fun i => ω ^ 2 * (ω * x i)) = x := funext fun i => by
      calc ω ^ 2 * (ω * x i) = ω ^ 3 * x i := by ring
        _ = x i := by rw [hω3, one_mul]
    rw [hrx] at h1 h2
    rw [hxi] at h2
    exact ⟨h1, h2⟩⟩
  left_inv s := by
    ext k
    · dsimp only [glvCoeffP]
      have hpow : (ω ^ 2) ^ (d - k.1) * ω ^ (d - k.1) = 1 := by
        rw [← mul_pow, show ω ^ 2 * ω = ω ^ 3 from by ring, hω3, one_pow]
      calc (ω ^ 2) ^ (d - k.1) * (ω ^ (d - k.1) * s.1.1 k) =
            ((ω ^ 2) ^ (d - k.1) * ω ^ (d - k.1)) * s.1.1 k := by ring
        _ = s.1.1 k := by rw [hpow, one_mul]
    · dsimp only [glvCoeffQ]
      have hpow : (ω ^ 2) ^ (d - k.1) * ω ^ (d - k.1) = 1 := by
        rw [← mul_pow, show ω ^ 2 * ω = ω ^ 3 from by ring, hω3, one_pow]
      calc (ω ^ 2) ^ (d - k.1) * (ω ^ (d - k.1) * s.1.2 k) =
            ((ω ^ 2) ^ (d - k.1) * ω ^ (d - k.1)) * s.1.2 k := by ring
        _ = s.1.2 k := by rw [hpow, one_mul]
  right_inv s := by
    ext k
    · dsimp only [glvCoeffP]
      have hpow : ω ^ (d - k.1) * (ω ^ 2) ^ (d - k.1) = 1 := by
        rw [← mul_pow, show ω * ω ^ 2 = ω ^ 3 from by ring, hω3, one_pow]
      calc ω ^ (d - k.1) * ((ω ^ 2) ^ (d - k.1) * s.1.1 k) =
            (ω ^ (d - k.1) * (ω ^ 2) ^ (d - k.1)) * s.1.1 k := by ring
        _ = s.1.1 k := by rw [hpow, one_mul]
    · dsimp only [glvCoeffQ]
      have hpow : ω ^ (d - k.1) * (ω ^ 2) ^ (d - k.1) = 1 := by
        rw [← mul_pow, show ω * ω ^ 2 = ω ^ 3 from by ring, hω3, one_pow]
      calc ω ^ (d - k.1) * ((ω ^ 2) ^ (d - k.1) * s.1.2 k) =
            (ω ^ (d - k.1) * (ω ^ 2) ^ (d - k.1)) * s.1.2 k := by ring
        _ = s.1.2 k := by rw [hpow, one_mul]

/-- Explicit involution `(P, Q) ↦ (P, -Q)` relating QRR witnesses of `R = (xR, yR)` and
`-R = (xR, -yR)`. -/
def qrr_neg_witness_equiv {d : ℕ} (xR yR : R) (x : Fin (2 * d - 1) → R) :
    { ab : (Fin d → R) × (Fin (d - 1) → R) //
        H1 (P_poly ab.1) (Q_poly ab.2) xR yR ∧ H2 (P_poly ab.1) (Q_poly ab.2) xR x } ≃
      { ab : (Fin d → R) × (Fin (d - 1) → R) //
        H1 (P_poly ab.1) (Q_poly ab.2) xR (-yR) ∧ H2 (P_poly ab.1) (Q_poly ab.2) xR x } where
  toFun s := ⟨(s.1.1, -s.1.2), by
    have h1 := s.2.1
    have hQn : Q_poly (-s.1.2) = -Q_poly s.1.2 := by
      unfold Q_poly; simp [Finset.sum_neg_distrib]
    refine ⟨?_, ?_⟩
    · unfold H1 at h1 ⊢; rw [hQn, eval_neg]; linear_combination h1
    · unfold H2 F_poly; rw [hQn, neg_sq]; exact s.2.2⟩
  invFun s := ⟨(s.1.1, -s.1.2), by
    have h1 := s.2.1
    have hQn : Q_poly (-s.1.2) = -Q_poly s.1.2 := by
      unfold Q_poly; simp [Finset.sum_neg_distrib]
    refine ⟨?_, ?_⟩
    · unfold H1 at h1 ⊢; rw [hQn, eval_neg]; linear_combination h1
    · unfold H2 F_poly; rw [hQn, neg_sq]; exact s.2.2⟩
  left_inv s := by ext <;> simp
  right_inv s := by ext <;> simp

end QRREquivariance

/-! ## 4. Unconditional 3-Coset Disjointness and Exact 3-Coset Counting for secp256k1 -/

section CosetDisjointnessAndCounting

/-- Rotated factor-base abscissa `cosetPoint k x = (x : ZMod p_secp) * β^k`. -/
def cosetPoint (k : Fin 3) (x : ℕ) : ZMod p_secp :=
  (x : ZMod p_secp) * beta_secp ^ k.1

/-- **Theorem (Unconditional 3-Coset Disjointness via Eisenstein Norm Bound).**
If `3 * (2^r)^2 ≤ p_secp` (true for all `r ≤ 127`, in particular `r = 86, 52, 37`),
the three factor-base cosets `{β^k · x : 0 < x < 2^r}` (`k ∈ {0, 1, 2}`) are pairwise disjoint
in `ZMod p_secp`. -/
theorem glv_coset_disjoint {r : ℕ} (hr : 3 * (2 ^ r) ^ 2 ≤ p_secp)
    {k₁ k₂ : Fin 3} (hk : k₁ ≠ k₂) {x y : ℕ}
    (hx1 : 0 < x) (hx2 : x < 2 ^ r) (hy1 : 0 < y) (hy2 : y < 2 ^ r) :
    cosetPoint k₁ x ≠ cosetPoint k₂ y := by
  have _ := hy1
  intro heq
  unfold cosetPoint at heq
  have norm_zero_of : ∀ (a b : ℕ) (t : Fin 3), t ≠ 0 →
      (a : ZMod p_secp) * beta_secp ^ t.1 = (b : ZMod p_secp) →
      ((a ^ 2 + a * b + b ^ 2 : ℕ) : ZMod p_secp) = 0 := by
    intro a b t ht hab
    push_cast
    rw [← hab]
    fin_cases t
    · exact absurd rfl ht
    · simp only [pow_one]
      linear_combination (a : ZMod p_secp) ^ 2 * beta_secp_sq_add_add_one
    · calc
        (a : ZMod p_secp) ^ 2 + (a : ZMod p_secp) * ((a : ZMod p_secp) * beta_secp ^ 2) +
            ((a : ZMod p_secp) * beta_secp ^ 2) ^ 2 =
            (a : ZMod p_secp) ^ 2 * (beta_secp * beta_secp ^ 3 + beta_secp ^ 2 + 1) := by ring
        _ = (a : ZMod p_secp) ^ 2 * (beta_secp * 1 + beta_secp ^ 2 + 1) := by
            rw [beta_secp_cube]
        _ = (a : ZMod p_secp) ^ 2 * (beta_secp ^ 2 + beta_secp + 1) := by ring
        _ = 0 := by rw [beta_secp_sq_add_add_one, mul_zero]
  have hsym : x ^ 2 + x * y + y ^ 2 = y ^ 2 + y * x + x ^ 2 := by ring
  have hnorm_zero : ((x ^ 2 + x * y + y ^ 2 : ℕ) : ZMod p_secp) = 0 := by
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hk
    · have heq' : (y : ZMod p_secp) * beta_secp = (x : ZMod p_secp) := by
        simpa [pow_zero, pow_one, mul_one] using heq.symm
      rw [hsym]
      exact norm_zero_of y x ⟨1, by decide⟩ (by decide) heq'
    · have heq' : (y : ZMod p_secp) * beta_secp ^ 2 = (x : ZMod p_secp) := by
        simpa [pow_zero, mul_one] using heq.symm
      rw [hsym]
      exact norm_zero_of y x ⟨2, by decide⟩ (by decide) heq'
    · exact norm_zero_of x y ⟨1, by decide⟩ (by decide) (by simpa [pow_zero, pow_one, mul_one] using heq)
    · exact absurd rfl hk
    · have heq' : (x : ZMod p_secp) * beta_secp ^ 2 = (y : ZMod p_secp) := by
        have hm := congrArg (· * beta_secp) heq
        calc
          (x : ZMod p_secp) * beta_secp ^ 2 = ((x : ZMod p_secp) * beta_secp ^ 1) * beta_secp := by ring
          _ = ((y : ZMod p_secp) * beta_secp ^ 2) * beta_secp := hm
          _ = (y : ZMod p_secp) * beta_secp ^ 3 := by ring
          _ = (y : ZMod p_secp) := by rw [beta_secp_cube, mul_one]
      exact norm_zero_of x y ⟨2, by decide⟩ (by decide) heq'
    · exact norm_zero_of x y ⟨2, by decide⟩ (by decide) (by simpa [pow_zero, mul_one] using heq)
    · have heq' : (y : ZMod p_secp) * beta_secp ^ 2 = (x : ZMod p_secp) := by
        have hm := congrArg (· * beta_secp) heq.symm
        calc
          (y : ZMod p_secp) * beta_secp ^ 2 = ((y : ZMod p_secp) * beta_secp ^ 1) * beta_secp := by ring
          _ = ((x : ZMod p_secp) * beta_secp ^ 2) * beta_secp := hm
          _ = (x : ZMod p_secp) * beta_secp ^ 3 := by ring
          _ = (x : ZMod p_secp) := by rw [beta_secp_cube, mul_one]
      rw [hsym]
      exact norm_zero_of y x ⟨2, by decide⟩ (by decide) heq'
    · exact absurd rfl hk
  have hdvd : p_secp ∣ (x ^ 2 + x * y + y ^ 2) :=
    (ZMod.natCast_eq_zero_iff _ _).mp hnorm_zero
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 := by nlinarith
  have hlt : x ^ 2 + x * y + y ^ 2 < 3 * (2 ^ r) ^ 2 := by nlinarith
  have hle : p_secp ≤ x ^ 2 + x * y + y ^ 2 := Nat.le_of_dvd hpos hdvd
  omega

theorem glv_coset_disjoint_86 :
    ∀ {k₁ k₂ : Fin 3}, k₁ ≠ k₂ → ∀ {x y : ℕ}, 0 < x → x < 2 ^ 86 → 0 < y → y < 2 ^ 86 →
      cosetPoint k₁ x ≠ cosetPoint k₂ y :=
  fun hk => glv_coset_disjoint (by unfold p_secp; norm_num) hk

theorem glv_coset_disjoint_52 :
    ∀ {k₁ k₂ : Fin 3}, k₁ ≠ k₂ → ∀ {x y : ℕ}, 0 < x → x < 2 ^ 52 → 0 < y → y < 2 ^ 52 →
      cosetPoint k₁ x ≠ cosetPoint k₂ y :=
  fun hk => glv_coset_disjoint (by unfold p_secp; norm_num) hk

theorem glv_coset_disjoint_37 :
    ∀ {k₁ k₂ : Fin 3}, k₁ ≠ k₂ → ∀ {x y : ℕ}, 0 < x → x < 2 ^ 37 → 0 < y → y < 2 ^ 37 →
      cosetPoint k₁ x ≠ cosetPoint k₂ y :=
  fun hk => glv_coset_disjoint (by unfold p_secp; norm_num) hk

private lemma cosetPoint_injOn {r : ℕ} (hr : 2 ^ r ≤ p_secp) (k : Fin 3) {x y : ℕ}
    (hx : x < 2 ^ r) (hy : y < 2 ^ r) (heq : cosetPoint k x = cosetPoint k y) :
    x = y := by
  unfold cosetPoint at heq
  have hβk : beta_secp ^ k.1 ≠ 0 := pow_ne_zero _ beta_secp_ne_zero
  have hcast : (x : ZMod p_secp) = (y : ZMod p_secp) := by
    have : Fact (Nat.Prime p_secp) := ⟨p_secp_prime⟩
    exact mul_right_cancel₀ hβk heq
  rw [ZMod.natCast_eq_natCast_iff] at hcast
  rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le hx hr),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hy hr)] at hcast
  exact hcast

/-- Target powers for `-R = (tp.xR, -tp.yR)` (coordinates reduced modulo `p_secp`). -/
def targetNeg (tp : TargetPowers p_secp) : TargetPowers p_secp :=
  TargetPowers.ofPoint p_secp (tp.xR % p_secp_int) ((-tp.yR) % p_secp_int)

/-- Target powers for `φ_β(R) = (β * xR, yR)` (coordinates reduced modulo `p_secp`). -/
def targetGLV1 (tp : TargetPowers p_secp) : TargetPowers p_secp :=
  TargetPowers.ofPoint p_secp (((beta_secp_nat : ℤ) * tp.xR) % p_secp_int) (tp.yR % p_secp_int)

/-- Target powers for `φ_β²(R) = (β² * xR, yR)` (coordinates reduced modulo `p_secp`). -/
def targetGLV2 (tp : TargetPowers p_secp) : TargetPowers p_secp :=
  TargetPowers.ofPoint p_secp (((beta_secp_sq_nat : ℤ) * tp.xR) % p_secp_int) (tp.yR % p_secp_int)

private lemma ofPoint_mod_bounds (a b : ℤ) :
    (0 ≤ (TargetPowers.ofPoint p_secp (a % p_secp_int) (b % p_secp_int)).xR ∧
      (TargetPowers.ofPoint p_secp (a % p_secp_int) (b % p_secp_int)).xR < p_secp_int) ∧
    (0 ≤ (TargetPowers.ofPoint p_secp (a % p_secp_int) (b % p_secp_int)).yR ∧
      (TargetPowers.ofPoint p_secp (a % p_secp_int) (b % p_secp_int)).yR < p_secp_int) := by
  have hp : 0 < (p_secp : ℤ) := p_secp_int_pos
  unfold p_secp_int TargetPowers.ofPoint
  exact ⟨⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩,
    ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩⟩

private noncomputable def negRelationsEquiv {m r : ℕ}
    {xR yR : ZMod p_secp} (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    {xRn yRn : ZMod p_secp} (hRn : (secpCurve (ZMod p_secp)).Equation xRn yRn)
    (hcast_x : xRn = xR) (hcast_y : yRn = -yR) :
    {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
      StrictOrdered r xy.1 ∧
      ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
        (∑ i : Fin m, Point.mk (hy i)) = Point.mk hRn} ≃
    {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
      StrictOrdered r xy.1 ∧
      ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
        (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR} := by
  have hneg_R : Point.mk hRn = -Point.mk hR := by
    rw [Point.mk, Point.mk, Point.neg_some, Point.some.injEq]
    exact ⟨hcast_x, by simpa [secpCurve_negY] using hcast_y⟩
  have flipEq : ∀ {x y : ZMod p_secp},
      (secpCurve (ZMod p_secp)).Equation x y → (secpCurve (ZMod p_secp)).Equation x (-y) := by
    intro x y h
    rw [secpCurve_equation_iff] at h ⊢
    simpa [neg_sq] using h
  refine
    { toFun := fun s => ⟨(s.1.1, fun i => -s.1.2 i), s.2.1, by
        rcases s.2.2 with ⟨hy, hsum⟩
        refine ⟨fun i => flipEq (hy i), ?_⟩
        have hpts : ∀ i, Point.mk (flipEq (hy i)) = -Point.mk (hy i) := fun i => by
          dsimp only [Point.mk]
          rw [Point.neg_some, Point.some.injEq]
          exact ⟨rfl, by simp⟩
        simp_rw [hpts, Finset.sum_neg_distrib, hsum, hneg_R, neg_neg]⟩
      invFun := fun s => ⟨(s.1.1, fun i => -s.1.2 i), s.2.1, by
        rcases s.2.2 with ⟨hy, hsum⟩
        refine ⟨fun i => flipEq (hy i), ?_⟩
        have hpts : ∀ i, Point.mk (flipEq (hy i)) = -Point.mk (hy i) := fun i => by
          dsimp only [Point.mk]
          rw [Point.neg_some, Point.some.injEq]
          exact ⟨rfl, by simp⟩
        simp_rw [hpts, Finset.sum_neg_distrib, hsum, hneg_R]⟩
      left_inv := fun s => by ext i <;> simp
      right_inv := fun s => by ext i <;> simp }

private theorem qrr_Z_neg_eq_helper {m r : ℕ}
    (btn : TargetPowers p_secp → BipartiteBTN)
    (hcard : ∀ (tp : TargetPowers p_secp), tp.Valid →
      (0 ≤ tp.xR ∧ tp.xR < p_secp_int) → (0 ≤ tp.yR ∧ tp.yR < p_secp_int) →
      ∀ (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp)),
      (∀ x : ℕ, 0 < x → x < 2 ^ r → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) →
      (btn tp).Z =
        Nat.card {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
          StrictOrdered r xy.1 ∧
          ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
            (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR})
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ r → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (btn (targetNeg tp)).Z = (btn tp).Z := by
  let tpn := targetNeg tp
  have hval_n : tpn.Valid := TargetPowers.ofPoint_valid p_secp _ _
  have hbn := ofPoint_mod_bounds tp.xR (-tp.yR)
  have hcast_x : (tpn.xR : ZMod p_secp) = (tp.xR : ZMod p_secp) := by
    dsimp [tpn, targetNeg, TargetPowers.ofPoint, p_secp_int]; simp
  have hcast_y : (tpn.yR : ZMod p_secp) = -(tp.yR : ZMod p_secp) := by
    dsimp [tpn, targetNeg, TargetPowers.ofPoint, p_secp_int]; simp
  have hRn : (secpCurve (ZMod p_secp)).Equation (tpn.xR : ZMod p_secp) (tpn.yR : ZMod p_secp) := by
    rw [hcast_x, hcast_y, secpCurve_equation_iff]
    simpa [neg_sq] using (secpCurve_equation_iff _ _).mp hR
  have hxRn : ∀ x : ℕ, 0 < x → x < 2 ^ r → (tpn.xR : ZMod p_secp) ≠ (x : ZMod p_secp) := by
    intro x hx1 hx2; rw [hcast_x]; exact hxR x hx1 hx2
  rw [hcard tpn hval_n hbn.1 hbn.2 hRn hxRn, hcard tp hval hxR_b hyR_b hR hxR]
  exact Nat.card_congr (negRelationsEquiv hR hRn hcast_x hcast_y)

/-- **Exact Negation Symmetry `Z(-R) = Z(R)` (`m = 3`).** -/
theorem qrrBTN_3_Z_neg_eq (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 86 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrBTN_3 (targetNeg tp)).Z = (qrrBTN_3 tp).Z :=
  qrr_Z_neg_eq_helper qrrBTN_3
    (fun t hv hxb hyb hr hxr => qrrBTN_3_Z_eq_card_relations t hv hxb hyb hr hxr)
    tp hval hxR_b hyR_b hR hxR

/-- **Exact Negation Symmetry `Z(-R) = Z(R)` (`m = 5`).** -/
theorem qrrBTN_5_Z_neg_eq (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 52 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrBTN_5 (targetNeg tp)).Z = (qrrBTN_5 tp).Z :=
  qrr_Z_neg_eq_helper qrrBTN_5
    (fun t hv hxb hyb hr hxr => qrrBTN_5_Z_eq_card_relations t hv hxb hyb hr hxr)
    tp hval hxR_b hyR_b hR hxR

/-- **Exact Negation Symmetry `Z(-R) = Z(R)` (`m = 7`).** -/
theorem qrrBTN_7_Z_neg_eq (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (hxR : ∀ x : ℕ, 0 < x → x < 2 ^ 37 → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) :
    (qrrBTN_7 (targetNeg tp)).Z = (qrrBTN_7 tp).Z :=
  qrr_Z_neg_eq_helper qrrBTN_7
    (fun t hv hxb hyb hr hxr => qrrBTN_7_Z_eq_card_relations t hv hxb hyb hr hxr)
    tp hval hxR_b hyR_b hR hxR

/-- The set of pure-coset-ordered `m`-tuples `(x_coords, y_coords) ∈ (F_p^m × F_p^m)`
whose points lie in one of the three pairwise disjoint GLV factor bases `F_0 ⊔ F_1 ⊔ F_2` and
sum to `R` in `E(ZMod p_secp)`. -/
def ThreeCosetDecomps (r m : ℕ) {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR) : Type :=
  { zy : (Fin m → ZMod p_secp) × (Fin m → ZMod p_secp) //
    (∃ k : Fin 3, ∃ x : Fin m → ℕ, StrictOrdered r x ∧ zy.1 = fun i => cosetPoint k (x i)) ∧
    ∃ hy : ∀ i : Fin m, (secpCurve (ZMod p_secp)).Equation (zy.1 i) (zy.2 i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR }

private lemma finite_ordered_decomps (m r : ℕ) {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR) :
    Finite {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
      StrictOrdered r xy.1 ∧
      ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
        (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR} := by
  have : NeZero p_secp := ⟨p_secp_pos.ne'⟩
  refine Finite.of_injective
    (fun s : {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
      StrictOrdered r xy.1 ∧
      ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
        (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR} =>
      ((fun i => (⟨s.1.1 i, (s.2.1.1 i).2⟩ : Fin (2 ^ r))), s.1.2)) ?_
  intro a b hab
  apply Subtype.ext
  apply Prod.ext
  · ext i
    exact congrArg Fin.val (congrFun (Prod.ext_iff.mp hab).1 i)
  · exact (Prod.ext_iff.mp hab).2

private lemma point_mk_eq_mk_iff {x₁ y₁ x₂ y₂ : ZMod p_secp}
    (h₁ : (secpCurve (ZMod p_secp)).Equation x₁ y₁)
    (h₂ : (secpCurve (ZMod p_secp)).Equation x₂ y₂) :
    Point.mk h₁ = Point.mk h₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  unfold Point.mk
  rw [Point.some.injEq]

private noncomputable abbrev secpGLVEndo :=
  glvEndo beta_secp beta_secp_sq_add_add_one (F := ZMod p_secp)

private lemma secpGLVEndo_mk_R2 {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (hR2 : (secpCurve (ZMod p_secp)).Equation (beta_secp ^ 2 * xR) yR) :
    secpGLVEndo (Point.mk hR2) = Point.mk hR := by
  rw [glvEndo_apply_mk, point_mk_eq_mk_iff]
  refine ⟨?_, rfl⟩
  calc beta_secp * (beta_secp ^ 2 * xR) = beta_secp ^ 3 * xR := by ring
    _ = xR := by rw [beta_secp_cube, one_mul]

private lemma secpGLVEndo_sq_mk_R1 {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (hR1 : (secpCurve (ZMod p_secp)).Equation (beta_secp * xR) yR) :
    secpGLVEndo (secpGLVEndo (Point.mk hR1)) = Point.mk hR := by
  rw [glvEndo_apply_mk, glvEndo_apply_mk, point_mk_eq_mk_iff]
  refine ⟨?_, rfl⟩
  calc beta_secp * (beta_secp * (beta_secp * xR)) = beta_secp ^ 3 * xR := by ring
    _ = xR := by rw [beta_secp_cube, one_mul]

private lemma secpGLVEndo_sq_mk_R {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (hR2 : (secpCurve (ZMod p_secp)).Equation (beta_secp ^ 2 * xR) yR) :
    secpGLVEndo (secpGLVEndo (Point.mk hR)) = Point.mk hR2 := by
  rw [glvEndo_apply_mk, glvEndo_apply_mk, point_mk_eq_mk_iff]
  exact ⟨by ring, rfl⟩

private lemma secpGLVEndo_mk_R {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (hR1 : (secpCurve (ZMod p_secp)).Equation (beta_secp * xR) yR) :
    secpGLVEndo (Point.mk hR) = Point.mk hR1 := by
  rw [glvEndo_apply_mk, point_mk_eq_mk_iff]
  exact ⟨rfl, rfl⟩

private lemma glv_sum_coset0_iff {m : ℕ} {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (x : Fin m → ℕ) (y : Fin m → ZMod p_secp) :
    (∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (cosetPoint 0 (x i)) (y i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR) ↔
    (∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (x i : ZMod p_secp) (y i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR) := by
  have hx0 : ∀ i, cosetPoint 0 (x i) = (x i : ZMod p_secp) := fun i => by
    simp [cosetPoint]
  constructor
  · rintro ⟨hy, hsum⟩
    have hy' : ∀ i, (secpCurve (ZMod p_secp)).Equation (x i : ZMod p_secp) (y i) := fun i => by
      rw [← hx0 i]; exact hy i
    refine ⟨hy', ?_⟩
    have hpts : ∀ i, Point.mk (hy' i) = Point.mk (hy i) := fun i =>
      (point_mk_eq_mk_iff (hy' i) (hy i)).mpr ⟨(hx0 i).symm, rfl⟩
    simpa only [hpts] using hsum
  · rintro ⟨hy, hsum⟩
    have hy' : ∀ i, (secpCurve (ZMod p_secp)).Equation (cosetPoint 0 (x i)) (y i) := fun i => by
      rw [hx0 i]; exact hy i
    refine ⟨hy', ?_⟩
    have hpts : ∀ i, Point.mk (hy' i) = Point.mk (hy i) := fun i =>
      (point_mk_eq_mk_iff (hy' i) (hy i)).mpr ⟨hx0 i, rfl⟩
    simpa only [hpts] using hsum

private lemma glv_sum_coset1_iff {m : ℕ} {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (hR2 : (secpCurve (ZMod p_secp)).Equation (beta_secp ^ 2 * xR) yR)
    (x : Fin m → ℕ) (y : Fin m → ZMod p_secp) :
    (∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (cosetPoint 1 (x i)) (y i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR) ↔
    (∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (x i : ZMod p_secp) (y i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR2) := by
  have hx1 : ∀ i, cosetPoint 1 (x i) = (x i : ZMod p_secp) * beta_secp := fun i => by
    simp [cosetPoint]
  constructor
  · rintro ⟨hy, hsum⟩
    have hy' : ∀ i, (secpCurve (ZMod p_secp)).Equation (x i : ZMod p_secp) (y i) := fun i => by
      have hEq := (secpCurve_equation_iff _ _).mp (hy i)
      rw [hx1 i, mul_pow, beta_secp_cube, mul_one] at hEq
      exact (secpCurve_equation_iff _ _).mpr hEq
    refine ⟨hy', ?_⟩
    have hpts : ∀ i, secpGLVEndo (secpGLVEndo (Point.mk (hy i))) = Point.mk (hy' i) := fun i => by
      rw [glvEndo_apply_mk, glvEndo_apply_mk, point_mk_eq_mk_iff]
      refine ⟨?_, rfl⟩
      rw [hx1 i]
      calc beta_secp * (beta_secp * ((x i : ZMod p_secp) * beta_secp)) =
            (x i : ZMod p_secp) * beta_secp ^ 3 := by ring
        _ = (x i : ZMod p_secp) := by rw [beta_secp_cube, mul_one]
    calc
      ∑ i : Fin m, Point.mk (hy' i) = ∑ i : Fin m, secpGLVEndo (secpGLVEndo (Point.mk (hy i))) :=
        Finset.sum_congr rfl fun i _ => (hpts i).symm
      _ = secpGLVEndo (secpGLVEndo (∑ i : Fin m, Point.mk (hy i))) := by
        rw [← map_sum secpGLVEndo, ← map_sum secpGLVEndo]
      _ = secpGLVEndo (secpGLVEndo (Point.mk hR)) := by rw [hsum]
      _ = Point.mk hR2 := secpGLVEndo_sq_mk_R hR hR2
  · rintro ⟨hy, hsum⟩
    have hy' : ∀ i, (secpCurve (ZMod p_secp)).Equation (cosetPoint 1 (x i)) (y i) := fun i => by
      simpa [cosetPoint, mul_comm] using glv_equation beta_secp_cube (hy i)
    refine ⟨hy', ?_⟩
    have hpts : ∀ i, Point.mk (hy' i) = secpGLVEndo (Point.mk (hy i)) := fun i => by
      rw [glvEndo_apply_mk, point_mk_eq_mk_iff]
      exact ⟨by simp [cosetPoint, mul_comm], rfl⟩
    calc
      ∑ i : Fin m, Point.mk (hy' i) = ∑ i : Fin m, secpGLVEndo (Point.mk (hy i)) :=
        Finset.sum_congr rfl fun i _ => hpts i
      _ = secpGLVEndo (∑ i : Fin m, Point.mk (hy i)) := (map_sum secpGLVEndo _ _).symm
      _ = secpGLVEndo (Point.mk hR2) := by rw [hsum]
      _ = Point.mk hR := secpGLVEndo_mk_R2 hR hR2

private lemma glv_sum_coset2_iff {m : ℕ} {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (hR1 : (secpCurve (ZMod p_secp)).Equation (beta_secp * xR) yR)
    (x : Fin m → ℕ) (y : Fin m → ZMod p_secp) :
    (∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (cosetPoint 2 (x i)) (y i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR) ↔
    (∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (x i : ZMod p_secp) (y i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR1) := by
  have hx2 : ∀ i, cosetPoint 2 (x i) = (x i : ZMod p_secp) * beta_secp ^ 2 := fun i => by
    simp [cosetPoint]
  constructor
  · rintro ⟨hy, hsum⟩
    have hy' : ∀ i, (secpCurve (ZMod p_secp)).Equation (x i : ZMod p_secp) (y i) := fun i => by
      have hEq := (secpCurve_equation_iff _ _).mp (hy i)
      have hb6 : (beta_secp ^ 2) ^ 3 = 1 := by
        calc (beta_secp ^ 2) ^ 3 = (beta_secp ^ 3) ^ 2 := by ring
          _ = 1 := by rw [beta_secp_cube, one_pow]
      rw [hx2 i, mul_pow, hb6, mul_one] at hEq
      exact (secpCurve_equation_iff _ _).mpr hEq
    refine ⟨hy', ?_⟩
    have hpts : ∀ i, secpGLVEndo (Point.mk (hy i)) = Point.mk (hy' i) := fun i => by
      rw [glvEndo_apply_mk, point_mk_eq_mk_iff]
      refine ⟨?_, rfl⟩
      rw [hx2 i]
      calc beta_secp * ((x i : ZMod p_secp) * beta_secp ^ 2) =
            (x i : ZMod p_secp) * beta_secp ^ 3 := by ring
        _ = (x i : ZMod p_secp) := by rw [beta_secp_cube, mul_one]
    calc
      ∑ i : Fin m, Point.mk (hy' i) = ∑ i : Fin m, secpGLVEndo (Point.mk (hy i)) :=
        Finset.sum_congr rfl fun i _ => (hpts i).symm
      _ = secpGLVEndo (∑ i : Fin m, Point.mk (hy i)) := (map_sum secpGLVEndo _ _).symm
      _ = secpGLVEndo (Point.mk hR) := by rw [hsum]
      _ = Point.mk hR1 := secpGLVEndo_mk_R hR hR1
  · rintro ⟨hy, hsum⟩
    have hy' : ∀ i, (secpCurve (ZMod p_secp)).Equation (cosetPoint 2 (x i)) (y i) := fun i => by
      have hglv := glv_equation beta_secp_cube (glv_equation beta_secp_cube (hy i))
      simpa [cosetPoint, mul_assoc, pow_two, mul_comm] using hglv
    refine ⟨hy', ?_⟩
    have hpts : ∀ i, Point.mk (hy' i) = secpGLVEndo (secpGLVEndo (Point.mk (hy i))) := fun i => by
      rw [glvEndo_apply_mk, glvEndo_apply_mk, point_mk_eq_mk_iff]
      exact ⟨by simp [cosetPoint, pow_two, mul_assoc, mul_comm], rfl⟩
    calc
      ∑ i : Fin m, Point.mk (hy' i) = ∑ i : Fin m, secpGLVEndo (secpGLVEndo (Point.mk (hy i))) :=
        Finset.sum_congr rfl fun i _ => hpts i
      _ = secpGLVEndo (secpGLVEndo (∑ i : Fin m, Point.mk (hy i))) := by
        rw [← map_sum secpGLVEndo, ← map_sum secpGLVEndo]
      _ = secpGLVEndo (secpGLVEndo (Point.mk hR1)) := by rw [hsum]
      _ = Point.mk hR := secpGLVEndo_sq_mk_R1 hR hR1

section ParametricThreeCoset
variable {α : Type*} (f : Fin 3 → ℕ → α)

private abbrev AbstractThreeCoset (r m : ℕ)
    (P : (Fin m → α) × (Fin m → α) → Prop) : Type _ :=
  { zy : (Fin m → α) × (Fin m → α) //
    (∃ k : Fin 3, ∃ x : Fin m → ℕ, StrictOrdered r x ∧ zy.1 = fun i => f k (x i)) ∧
    P zy }

private noncomputable def absTag {r m : ℕ} {P : _ → Prop} (s : AbstractThreeCoset f r m P) : Fin 3 :=
  s.2.1.choose

private noncomputable def absAbsc {r m : ℕ} {P : _ → Prop} (s : AbstractThreeCoset f r m P) : Fin m → ℕ :=
  s.2.1.choose_spec.choose

private lemma absAbsc_spec {r m : ℕ} {P : _ → Prop} (s : AbstractThreeCoset f r m P) :
    StrictOrdered r (absAbsc f s) ∧ s.1.1 = fun i => f (absTag f s) (absAbsc f s i) :=
  s.2.1.choose_spec.choose_spec

private lemma fin3_eq_two_of_ne {k : Fin 3} (h0 : k ≠ 0) (h1 : k ≠ 1) : k = 2 := by
  fin_cases k
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

private lemma absTag_eq_of_eq {r m : ℕ} (hm : 1 ≤ m)
    (hdisj : ∀ {k₁ k₂ : Fin 3} {x y : ℕ}, k₁ ≠ k₂ → 0 < x → x < 2 ^ r → 0 < y → y < 2 ^ r → f k₁ x ≠ f k₂ y)
    {P : (Fin m → α) × (Fin m → α) → Prop}
    (k : Fin 3) (x : Fin m → ℕ) (hx : StrictOrdered r x)
    (s : AbstractThreeCoset f r m P) (hs : s.1.1 = fun i => f k (x i)) :
    absTag f s = k := by
  have i0 : Fin m := ⟨0, hm⟩
  by_contra hne
  have hi : f (absTag f s) (absAbsc f s i0) = f k (x i0) := by
    rw [← congrFun (absAbsc_spec f s).2 i0, congrFun hs i0]
  exact hdisj hne ((absAbsc_spec f s).1.1 i0).1 ((absAbsc_spec f s).1.1 i0).2
    (hx.1 i0).1 (hx.1 i0).2 hi

private lemma absAbsc_eq_of_eq {r m : ℕ}
    (hinj : ∀ (k : Fin 3) {x y : ℕ}, x < 2 ^ r → y < 2 ^ r → f k x = f k y → x = y)
    {P : (Fin m → α) × (Fin m → α) → Prop}
    (k : Fin 3) (x : Fin m → ℕ) (hx : StrictOrdered r x)
    (s : AbstractThreeCoset f r m P) (hk : absTag f s = k)
    (hs : s.1.1 = fun i => f k (x i)) :
    absAbsc f s = x := by
  funext i
  have hi : f k (absAbsc f s i) = f k (x i) := by
    calc f k (absAbsc f s i)
        = f (absTag f s) (absAbsc f s i) := by rw [hk]
      _ = s.1.1 i := (congrFun (absAbsc_spec f s).2 i).symm
      _ = f k (x i) := congrFun hs i
  exact hinj k ((absAbsc_spec f s).1.1 i).2 (hx.1 i).2 hi

private lemma abs_prop_k {r m : ℕ} {P : _ → Prop} {Pk : _ → Prop} (k : Fin 3)
    (hk : ∀ x y, StrictOrdered r x → (P (fun i => f k (x i), y) ↔ Pk (x, y)))
    (s : AbstractThreeCoset f r m P) (htk : absTag f s = k) : Pk (absAbsc f s, s.1.2) := by
  have hs1 : s.1 = (fun i => f k (absAbsc f s i), s.1.2) :=
    Prod.ext (by rw [(absAbsc_spec f s).2, htk]) rfl
  exact (hk (absAbsc f s) s.1.2 (absAbsc_spec f s).1).mp (hs1 ▸ s.2.2)

private noncomputable def threeCosetEquivAbstract {r m : ℕ} (hm : 1 ≤ m)
    (hdisj : ∀ {k₁ k₂ : Fin 3} {x y : ℕ}, k₁ ≠ k₂ → 0 < x → x < 2 ^ r → 0 < y → y < 2 ^ r → f k₁ x ≠ f k₂ y)
    (hinj : ∀ (k : Fin 3) {x y : ℕ}, x < 2 ^ r → y < 2 ^ r → f k x = f k y → x = y)
    (P : (Fin m → α) × (Fin m → α) → Prop)
    (P0 P1 P2 : (Fin m → ℕ) × (Fin m → α) → Prop)
    (h0 : ∀ x y, StrictOrdered r x → (P (fun i => f 0 (x i), y) ↔ P0 (x, y)))
    (h1 : ∀ x y, StrictOrdered r x → (P (fun i => f 1 (x i), y) ↔ P1 (x, y)))
    (h2 : ∀ x y, StrictOrdered r x → (P (fun i => f 2 (x i), y) ↔ P2 (x, y))) :
    AbstractThreeCoset f r m P ≃
      ({xy : (Fin m → ℕ) × (Fin m → α) // StrictOrdered r xy.1 ∧ P0 xy} ⊕
       {xy : (Fin m → ℕ) × (Fin m → α) // StrictOrdered r xy.1 ∧ P1 xy} ⊕
       {xy : (Fin m → ℕ) × (Fin m → α) // StrictOrdered r xy.1 ∧ P2 xy}) where
  toFun s :=
    if ht0 : absTag f s = 0 then
      Sum.inl ⟨(absAbsc f s, s.1.2), (absAbsc_spec f s).1, abs_prop_k f 0 h0 s ht0⟩
    else if ht1 : absTag f s = 1 then
      Sum.inr (Sum.inl ⟨(absAbsc f s, s.1.2), (absAbsc_spec f s).1, abs_prop_k f 1 h1 s ht1⟩)
    else
      Sum.inr (Sum.inr ⟨(absAbsc f s, s.1.2), (absAbsc_spec f s).1,
        abs_prop_k f 2 h2 s (fin3_eq_two_of_ne ht0 ht1)⟩)
  invFun := Sum.elim
    (fun s => ⟨(fun i => f 0 (s.1.1 i), s.1.2), ⟨0, s.1.1, s.2.1, rfl⟩, (h0 s.1.1 s.1.2 s.2.1).mpr s.2.2⟩)
    (Sum.elim
      (fun s => ⟨(fun i => f 1 (s.1.1 i), s.1.2), ⟨1, s.1.1, s.2.1, rfl⟩, (h1 s.1.1 s.1.2 s.2.1).mpr s.2.2⟩)
      (fun s => ⟨(fun i => f 2 (s.1.1 i), s.1.2), ⟨2, s.1.1, s.2.1, rfl⟩, (h2 s.1.1 s.1.2 s.2.1).mpr s.2.2⟩))
  left_inv s := by
    dsimp only
    by_cases ht0 : absTag f s = 0
    · rw [dite_eq_left ht0]
      dsimp only [Sum.elim_inl]
      apply Subtype.ext; apply Prod.ext
      · exact (congrArg (fun k => fun i => f k (absAbsc f s i)) ht0.symm).trans (absAbsc_spec f s).2.symm
      · rfl
    · by_cases ht1 : absTag f s = 1
      · rw [dite_eq_right ht0, dite_eq_left ht1]
        dsimp only [Sum.elim_inr, Sum.elim_inl]
        apply Subtype.ext; apply Prod.ext
        · exact (congrArg (fun k => fun i => f k (absAbsc f s i)) ht1.symm).trans (absAbsc_spec f s).2.symm
        · rfl
      · rw [dite_eq_right ht0, dite_eq_right ht1]
        dsimp only [Sum.elim_inr]
        apply Subtype.ext; apply Prod.ext
        · exact (congrArg (fun k => fun i => f k (absAbsc f s i)) (fin3_eq_two_of_ne ht0 ht1).symm).trans
            (absAbsc_spec f s).2.symm
        · rfl
  right_inv := by
    rintro (s | (s | s))
    · dsimp only [Sum.elim_inl]
      let s' : AbstractThreeCoset f r m P :=
        ⟨(fun i => f 0 (s.1.1 i), s.1.2), ⟨0, s.1.1, s.2.1, rfl⟩, (h0 s.1.1 s.1.2 s.2.1).mpr s.2.2⟩
      have ht0 : absTag f s' = 0 := absTag_eq_of_eq f hm hdisj 0 s.1.1 s.2.1 s' rfl
      have hx : absAbsc f s' = s.1.1 := absAbsc_eq_of_eq f hinj 0 s.1.1 s.2.1 s' ht0 rfl
      rw [dite_eq_left ht0]
      congr 1; apply Subtype.ext; exact Prod.ext hx rfl
    · dsimp only [Sum.elim_inr, Sum.elim_inl]
      let s' : AbstractThreeCoset f r m P :=
        ⟨(fun i => f 1 (s.1.1 i), s.1.2), ⟨1, s.1.1, s.2.1, rfl⟩, (h1 s.1.1 s.1.2 s.2.1).mpr s.2.2⟩
      have ht1 : absTag f s' = 1 := absTag_eq_of_eq f hm hdisj 1 s.1.1 s.2.1 s' rfl
      have hx : absAbsc f s' = s.1.1 := absAbsc_eq_of_eq f hinj 1 s.1.1 s.2.1 s' ht1 rfl
      have hne0 : absTag f s' ≠ 0 := by intro h; cases ht1.symm.trans h
      rw [dite_eq_right hne0, dite_eq_left ht1]
      congr 1; congr 1; apply Subtype.ext; exact Prod.ext hx rfl
    · dsimp only [Sum.elim_inr]
      let s' : AbstractThreeCoset f r m P :=
        ⟨(fun i => f 2 (s.1.1 i), s.1.2), ⟨2, s.1.1, s.2.1, rfl⟩, (h2 s.1.1 s.1.2 s.2.1).mpr s.2.2⟩
      have ht2 : absTag f s' = 2 := absTag_eq_of_eq f hm hdisj 2 s.1.1 s.2.1 s' rfl
      have hx : absAbsc f s' = s.1.1 := absAbsc_eq_of_eq f hinj 2 s.1.1 s.2.1 s' ht2 rfl
      have hne0 : absTag f s' ≠ 0 := by intro h; cases ht2.symm.trans h
      have hne1 : absTag f s' ≠ 1 := by intro h; cases ht2.symm.trans h
      rw [dite_eq_right hne0, dite_eq_right hne1]
      congr 1; congr 1; apply Subtype.ext; exact Prod.ext hx rfl

end ParametricThreeCoset

private noncomputable def threeCosetDecompsEquivSigma {r m : ℕ} (hm : 1 ≤ m)
    (hr_norm : 3 * (2 ^ r) ^ 2 ≤ p_secp) (hr_p : 2 ^ r ≤ p_secp)
    {xR yR : ZMod p_secp}
    (hR : (secpCurve (ZMod p_secp)).Equation xR yR)
    (hR1 : (secpCurve (ZMod p_secp)).Equation (beta_secp * xR) yR)
    (hR2 : (secpCurve (ZMod p_secp)).Equation (beta_secp ^ 2 * xR) yR) :
    ThreeCosetDecomps r m hR ≃
      ({xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
          StrictOrdered r xy.1 ∧
          ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
            (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR} ⊕
       {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
          StrictOrdered r xy.1 ∧
          ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
            (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR2} ⊕
       {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
          StrictOrdered r xy.1 ∧
          ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
            (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR1}) :=
  threeCosetEquivAbstract cosetPoint hm
    (fun hk hx1 hx2 hy1 hy2 => glv_coset_disjoint hr_norm hk hx1 hx2 hy1 hy2)
    (cosetPoint_injOn hr_p)
    (fun zy => ∃ hy : ∀ i : Fin m, (secpCurve (ZMod p_secp)).Equation (zy.1 i) (zy.2 i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR)
    (fun xy => ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR)
    (fun xy => ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR2)
    (fun xy => ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
      (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR1)
    (fun x y _ => glv_sum_coset0_iff hR x y)
    (fun x y _ => glv_sum_coset1_iff hR hR2 x y)
    (fun x y _ => glv_sum_coset2_iff hR hR1 x y)

private lemma glv_target_avoid_coset1 {r : ℕ} (xR : ZMod p_secp)
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ r → xR ≠ cosetPoint k x) :
    ∀ x : ℕ, 0 < x → x < 2 ^ r → beta_secp ^ 2 * xR ≠ (x : ZMod p_secp) := by
  intro x hx1 hx2 heq
  apply havoid ⟨1, by decide⟩ x hx1 hx2
  calc
    xR = beta_secp ^ 3 * xR := by rw [beta_secp_cube, one_mul]
    _ = beta_secp * (beta_secp ^ 2 * xR) := by ring
    _ = beta_secp * (x : ZMod p_secp) := by rw [heq]
    _ = cosetPoint ⟨1, by decide⟩ x := by simp [cosetPoint, mul_comm]

private lemma glv_target_avoid_coset2 {r : ℕ} (xR : ZMod p_secp)
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ r → xR ≠ cosetPoint k x) :
    ∀ x : ℕ, 0 < x → x < 2 ^ r → beta_secp * xR ≠ (x : ZMod p_secp) := by
  intro x hx1 hx2 heq
  apply havoid ⟨2, by decide⟩ x hx1 hx2
  calc
    xR = beta_secp ^ 3 * xR := by rw [beta_secp_cube, one_mul]
    _ = beta_secp ^ 2 * (beta_secp * xR) := by ring
    _ = beta_secp ^ 2 * (x : ZMod p_secp) := by rw [heq]
    _ = cosetPoint ⟨2, by decide⟩ x := by simp [cosetPoint, mul_comm]

private theorem qrr_glv_orbit_sum_helper {m r : ℕ} (hm : 1 ≤ m)
    (hr_norm : 3 * (2 ^ r) ^ 2 ≤ p_secp) (hr_p : 2 ^ r ≤ p_secp)
    (btn : TargetPowers p_secp → BipartiteBTN)
    (hcard : ∀ (tp : TargetPowers p_secp), tp.Valid →
      (0 ≤ tp.xR ∧ tp.xR < p_secp_int) → (0 ≤ tp.yR ∧ tp.yR < p_secp_int) →
      ∀ (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp)),
      (∀ x : ℕ, 0 < x → x < 2 ^ r → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp)) →
      (btn tp).Z =
        Nat.card {xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
          StrictOrdered r xy.1 ∧
          ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
            (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR})
    (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ r →
      (tp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (btn tp).Z + (btn (targetGLV2 tp)).Z + (btn (targetGLV1 tp)).Z =
      Nat.card (ThreeCosetDecomps r m hR) := by
  let tp1 := targetGLV1 tp
  let tp2 := targetGLV2 tp
  have hval1 : tp1.Valid := TargetPowers.ofPoint_valid p_secp _ _
  have hval2 : tp2.Valid := TargetPowers.ofPoint_valid p_secp _ _
  have hb1 := ofPoint_mod_bounds ((beta_secp_nat : ℤ) * tp.xR) tp.yR
  have hb2 := ofPoint_mod_bounds ((beta_secp_sq_nat : ℤ) * tp.xR) tp.yR
  have hx1_cast : (tp1.xR : ZMod p_secp) = beta_secp * (tp.xR : ZMod p_secp) := by
    dsimp [tp1, targetGLV1, TargetPowers.ofPoint, p_secp_int, beta_secp]; simp
  have hy1_cast : (tp1.yR : ZMod p_secp) = (tp.yR : ZMod p_secp) := by
    dsimp [tp1, targetGLV1, TargetPowers.ofPoint, p_secp_int]; simp
  have hx2_cast : (tp2.xR : ZMod p_secp) = beta_secp ^ 2 * (tp.xR : ZMod p_secp) := by
    dsimp [tp2, targetGLV2, TargetPowers.ofPoint, p_secp_int]; rw [beta_secp_sq_eq]; simp
  have hy2_cast : (tp2.yR : ZMod p_secp) = (tp.yR : ZMod p_secp) := by
    dsimp [tp2, targetGLV2, TargetPowers.ofPoint, p_secp_int]; simp
  have hR1 : (secpCurve (ZMod p_secp)).Equation (beta_secp * (tp.xR : ZMod p_secp)) (tp.yR : ZMod p_secp) :=
    glv_equation beta_secp_cube hR
  have hR2 : (secpCurve (ZMod p_secp)).Equation (beta_secp ^ 2 * (tp.xR : ZMod p_secp)) (tp.yR : ZMod p_secp) := by
    have h := glv_equation beta_secp_cube hR1; rwa [← mul_assoc, ← sq] at h
  have hR1' : (secpCurve (ZMod p_secp)).Equation (tp1.xR : ZMod p_secp) (tp1.yR : ZMod p_secp) := by
    rwa [hx1_cast, hy1_cast]
  have hR2' : (secpCurve (ZMod p_secp)).Equation (tp2.xR : ZMod p_secp) (tp2.yR : ZMod p_secp) := by
    rwa [hx2_cast, hy2_cast]
  have ha0 : ∀ x : ℕ, 0 < x → x < 2 ^ r → (tp.xR : ZMod p_secp) ≠ (x : ZMod p_secp) := fun x hx1 hx2 => by
    simpa [cosetPoint] using havoid ⟨0, by decide⟩ x hx1 hx2
  have ha1 : ∀ x : ℕ, 0 < x → x < 2 ^ r → (tp1.xR : ZMod p_secp) ≠ (x : ZMod p_secp) := by
    rw [hx1_cast]; exact glv_target_avoid_coset2 _ havoid
  have ha2 : ∀ x : ℕ, 0 < x → x < 2 ^ r → (tp2.xR : ZMod p_secp) ≠ (x : ZMod p_secp) := by
    rw [hx2_cast]; exact glv_target_avoid_coset1 _ havoid
  rw [hcard tp hval hxR_b hyR_b hR ha0,
    hcard tp2 hval2 hb2.1 hb2.2 hR2' ha2,
    hcard tp1 hval1 hb1.1 hb1.2 hR1' ha1]
  have hf0 : Finite _ := finite_ordered_decomps m r hR
  have hf2 : Finite _ := finite_ordered_decomps m r hR2
  have hf1 : Finite _ := finite_ordered_decomps m r hR1
  have hcard_sum : Nat.card (ThreeCosetDecomps r m hR) =
      Nat.card ({xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
        StrictOrdered r xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR}) +
      Nat.card ({xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
        StrictOrdered r xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR2}) +
      Nat.card ({xy : (Fin m → ℕ) × (Fin m → ZMod p_secp) //
        StrictOrdered r xy.1 ∧
        ∃ hy : ∀ i, (secpCurve (ZMod p_secp)).Equation (xy.1 i : ZMod p_secp) (xy.2 i),
          (∑ i : Fin m, Point.mk (hy i)) = Point.mk hR1}) := by
    rw [Nat.card_congr (threeCosetDecompsEquivSigma hm hr_norm hr_p hR hR1 hR2),
      Nat.card_sum, Nat.card_sum, add_assoc]
  have hpt1 : Point.mk hR1' = Point.mk hR1 :=
    (point_mk_eq_mk_iff hR1' hR1).mpr ⟨hx1_cast, hy1_cast⟩
  have hpt2 : Point.mk hR2' = Point.mk hR2 :=
    (point_mk_eq_mk_iff hR2' hR2).mpr ⟨hx2_cast, hy2_cast⟩
  simp_rw [hpt1, hpt2]
  exact hcard_sum.symm

/-- **Exact 3-Coset Orbit Counting Theorem (`m = 3`, `r = 86`).** -/
theorem qrrBTN_3_glv_orbit_sum (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ 86 →
      (tp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (qrrBTN_3 tp).Z + (qrrBTN_3 (targetGLV2 tp)).Z + (qrrBTN_3 (targetGLV1 tp)).Z =
      Nat.card (ThreeCosetDecomps 86 3 hR) :=
  qrr_glv_orbit_sum_helper (by omega) (by unfold p_secp; norm_num) (by unfold p_secp; norm_num)
    qrrBTN_3 (fun t hv hxb hyb hr hxr => qrrBTN_3_Z_eq_card_relations t hv hxb hyb hr hxr)
    tp hval hxR_b hyR_b hR havoid

/-- **Exact 3-Coset Orbit Counting Theorem (`m = 5`, `r = 52`).** -/
theorem qrrBTN_5_glv_orbit_sum (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ 52 →
      (tp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (qrrBTN_5 tp).Z + (qrrBTN_5 (targetGLV2 tp)).Z + (qrrBTN_5 (targetGLV1 tp)).Z =
      Nat.card (ThreeCosetDecomps 52 5 hR) :=
  qrr_glv_orbit_sum_helper (by omega) (by unfold p_secp; norm_num) (by unfold p_secp; norm_num)
    qrrBTN_5 (fun t hv hxb hyb hr hxr => qrrBTN_5_Z_eq_card_relations t hv hxb hyb hr hxr)
    tp hval hxR_b hyR_b hR havoid

/-- **Exact 3-Coset Orbit Counting Theorem (`m = 7`, `r = 37`).** -/
theorem qrrBTN_7_glv_orbit_sum (tp : TargetPowers p_secp) (hval : tp.Valid)
    (hxR_b : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR_b : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hR : (secpCurve (ZMod p_secp)).Equation (tp.xR : ZMod p_secp) (tp.yR : ZMod p_secp))
    (havoid : ∀ k : Fin 3, ∀ x : ℕ, 0 < x → x < 2 ^ 37 →
      (tp.xR : ZMod p_secp) ≠ cosetPoint k x) :
    (qrrBTN_7 tp).Z + (qrrBTN_7 (targetGLV2 tp)).Z + (qrrBTN_7 (targetGLV1 tp)).Z =
      Nat.card (ThreeCosetDecomps 37 7 hR) :=
  qrr_glv_orbit_sum_helper (by omega) (by unfold p_secp; norm_num) (by unfold p_secp; norm_num)
    qrrBTN_7 (fun t hv hxb hyb hr hxr => qrrBTN_7_Z_eq_card_relations t hv hxb hyb hr hxr)
    tp hval hxR_b hyR_b hR havoid

end CosetDisjointnessAndCounting

end QRR
