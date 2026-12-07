import QRR.PolyElim
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Theorem 3: Tight Integer Bounds, Exact RNS/CRT Soundness, and 64-Bit RNS Basis for secp256k1

This module formalizes:
- Concrete secp256k1 prime parameters (`p_secp = 2^256 - 2^32 - 977`, `p_secp % 4 = 3`,
  `p_secp % 3 = 1`, `p_secp % 7 = 1`, `48 * p_secp^2 < 2^518 < 2^567`, etc.).
- **Lemma 4.1 (`abs_L3_lt`, `abs_L5_tight_lt`, `abs_L5_lt`, `abs_L7_lt`)**: Uniform and tight
  per-equation bounds `|L_k(x, c)| < B_max * p_secp^2` for `(m, r, B_max) ∈ {(3, 86, 12),
  (5, 52, 24), (7, 37, 23)}`.
- **Theorem 3.2 (`rns_iff_dvd_p`, `rns_existsUnique_quotient`, `rns_iff_existsUnique_shifted`)**:
  Exact equivalence between `p ∣ L` and the existence (and uniqueness) of a bounded quotient `q`
  (or shifted unsigned quotient `q' ∈ [0, 2 B p)`) satisfying `L ≡ q * p (mod m_j)` across a
  pairwise coprime modulus family with `∏ j, m_j > 2 B p^2`.
- Concrete 9-prime 64-bit RNS basis `secpRnsModuli` with `2^63 < m_j < 2^64`, pairwise coprime,
  and `∏ j, m_j > 48 * p_secp^2`.
-/

namespace QRR

/-- The secp256k1 field prime `p = 2^256 - 2^32 - 977`. -/
def p_secp : ℕ := 2 ^ 256 - 2 ^ 32 - 977

/-- `p_secp` coerced to `ℤ`. -/
def p_secp_int : ℤ := (p_secp : ℤ)

lemma p_secp_pos : 0 < p_secp := by unfold p_secp; norm_num
lemma p_secp_int_pos : 0 < p_secp_int := by unfold p_secp_int p_secp; norm_num
lemma p_secp_gt_3 : 3 < p_secp := by unfold p_secp; norm_num
lemma p_secp_ne_7 : p_secp ≠ 7 := by unfold p_secp; norm_num
lemma p_secp_mod_4 : p_secp % 4 = 3 := by unfold p_secp; norm_num
lemma p_secp_mod_3 : p_secp % 3 = 1 := by unfold p_secp; norm_num
lemma p_secp_mod_7 : p_secp % 7 = 1 := by unfold p_secp; norm_num

lemma pow86_lt_p : (2 ^ 86 : ℤ) < p_secp_int := by unfold p_secp_int p_secp; norm_num
lemma pow52_lt_p : (2 ^ 52 : ℤ) < p_secp_int := by unfold p_secp_int p_secp; norm_num
lemma pow37_lt_p : (2 ^ 37 : ℤ) < p_secp_int := by unfold p_secp_int p_secp; norm_num

lemma pow86_cubed_lt : (2 ^ 86 : ℤ) ^ 3 < 5 * p_secp_int := by unfold p_secp_int p_secp; norm_num
lemma pow52_fifth_lt : (2 ^ 52 : ℤ) ^ 5 < 17 * p_secp_int := by unfold p_secp_int p_secp; norm_num
lemma pow37_seventh_lt : (2 ^ 37 : ℤ) ^ 7 < 9 * p_secp_int := by unfold p_secp_int p_secp; norm_num

lemma p_secp_lt_2p256 : p_secp < 2 ^ 256 := by unfold p_secp; norm_num

lemma bound_48p2_lt_2p518 : 48 * p_secp ^ 2 < 2 ^ 518 := by
  have hp := p_secp_lt_2p256
  have h1 : 48 * p_secp ^ 2 < 48 * (2 ^ 256) ^ 2 :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hp (by norm_num)) (by norm_num)
  have h2 : 48 * (2 ^ 256) ^ 2 < 2 ^ 6 * (2 ^ 256) ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have h3 : 2 ^ 6 * (2 ^ 256) ^ 2 = (2 : ℕ) ^ 518 := by
    calc
      (2 : ℕ) ^ 6 * (2 ^ 256) ^ 2 = 2 ^ 6 * 2 ^ (256 * 2) := by rw [← pow_mul]
      _ = 2 ^ (6 + 256 * 2) := by rw [← pow_add]
      _ = 2 ^ 518 := congrArg (2 ^ ·) (by norm_num)
  rw [h3] at h2
  exact lt_trans h1 h2

set_option exponentiation.threshold 600 in
lemma bound_2p518_lt_2p567 : (2 : ℕ) ^ 518 < 2 ^ 567 :=
  pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) (by norm_num : 518 < 567)

lemma bound_24p_lt_2p261 : 24 * p_secp < 2 ^ 261 := by
  have hp := p_secp_lt_2p256
  have h1 : 24 * p_secp < 24 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left hp (by norm_num)
  have h2 : 24 * 2 ^ 256 < 2 ^ 5 * 2 ^ 256 :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have h3 : (2 : ℕ) ^ 5 * 2 ^ 256 = 2 ^ 261 :=
    (pow_add 2 5 256).symm.trans (congrArg (2 ^ ·) (by norm_num))
  rw [h3] at h2
  exact lt_trans h1 h2

lemma bound_48p_lt_2p262 : 48 * p_secp < 2 ^ 262 := by
  have hp := p_secp_lt_2p256
  have h1 : 48 * p_secp < 48 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left hp (by norm_num)
  have h2 : 48 * 2 ^ 256 < 2 ^ 6 * 2 ^ 256 :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have h3 : (2 : ℕ) ^ 6 * 2 ^ 256 = 2 ^ 262 :=
    (pow_add 2 6 256).symm.trans (congrArg (2 ^ ·) (by norm_num))
  rw [h3] at h2
  exact lt_trans h1 h2

lemma bound_46p_lt_2p262 : 46 * p_secp < 2 ^ 262 := by
  have hp := p_secp_lt_2p256
  have h1 : 46 * p_secp < 46 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left hp (by norm_num)
  have h2 : 46 * 2 ^ 256 < 2 ^ 6 * 2 ^ 256 :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have h3 : (2 : ℕ) ^ 6 * 2 ^ 256 = 2 ^ 262 :=
    (pow_add 2 6 256).symm.trans (congrArg (2 ^ ·) (by norm_num))
  rw [h3] at h2
  exact lt_trans h1 h2

lemma targetPowers_bounds {p : ℕ} (hp : 0 < (p : ℤ)) (tp : TargetPowers p)
    (_hxR : 0 ≤ tp.xR ∧ tp.xR < p) (_hyR : 0 ≤ tp.yR ∧ tp.yR < p) (hval : tp.Valid) :
    (0 ≤ tp.xR2 ∧ tp.xR2 < p) ∧
    (0 ≤ tp.xR3 ∧ tp.xR3 < p) ∧
    (0 ≤ tp.xR4 ∧ tp.xR4 < p) ∧
    (0 ≤ tp.xRyR ∧ tp.xRyR < p) ∧
    (0 ≤ tp.xR2yR ∧ tp.xR2yR < p) := by
  rcases hval with ⟨h2, h3, h4, hxy, hx2y⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
  · rw [h3]; exact ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
  · rw [h4]; exact ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
  · rw [hxy]; exact ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
  · rw [hx2y]; exact ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩

/-! ## Lemma 4.1: Exact Integer Bounds for `m = 3, 5, 7` -/

private lemma mul_nonneg_lt {a b A B : ℤ}
    (ha0 : 0 ≤ a) (ha : a < A) (hb0 : 0 ≤ b) (hb : b < B) :
    0 ≤ a * b ∧ a * b < A * B :=
  ⟨mul_nonneg ha0 hb0, mul_lt_mul'' ha hb ha0 hb0⟩

private lemma sq_nonneg_lt {a A : ℤ} (ha0 : 0 ≤ a) (ha : a < A) :
    0 ≤ a ^ 2 ∧ a ^ 2 < A ^ 2 := by
  rw [sq, sq]
  exact mul_nonneg_lt ha0 ha ha0 ha

private lemma esym3_bounds {x : Fin 3 → ℤ} {X : ℤ} (_hX : 0 ≤ X)
    (hx : ∀ i, 0 ≤ x i ∧ x i < X) :
    (0 ≤ esym3_1 x ∧ esym3_1 x < 3 * X) ∧
    (0 ≤ esym3_2 x ∧ esym3_2 x < 3 * X ^ 2) ∧
    (0 ≤ esym3_3 x ∧ esym3_3 x < X ^ 3) := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  have t01 := mul_nonneg_lt hx0.1 hx0.2 hx1.1 hx1.2
  have t02 := mul_nonneg_lt hx0.1 hx0.2 hx2.1 hx2.2
  have t12 := mul_nonneg_lt hx1.1 hx1.2 hx2.1 hx2.2
  have t012 := mul_nonneg_lt t01.1 t01.2 hx2.1 hx2.2
  unfold esym3_1 esym3_2 esym3_3
  refine ⟨⟨by omega, by omega⟩, ⟨by linarith, by rw [sq]; linarith⟩,
    ⟨t012.1, by rw [show X ^ 3 = X * X * X by ring]; exact t012.2⟩⟩

/-- **Lemma 4.1 (`m = 3, r = 86`)**: `|L3 x c tp k| < 12 * p_secp^2` for all `k : Fin 5`. -/
theorem abs_L3_lt {x c : Fin 3 → ℤ} {tp : TargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 86)
    (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hval : tp.Valid) :
    ∀ k : Fin 5, |L3 x c tp k| < 12 * p_secp_int ^ 2 := by
  have hp := p_secp_int_pos
  have hp_ge4 : 4 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp_le_p2 : p_secp_int ≤ p_secp_int ^ 2 := by nlinarith
  have hX_le : (2 ^ 86 : ℤ) < p_secp_int := pow86_lt_p
  have hX3 : (2 ^ 86 : ℤ) ^ 3 < 5 * p_secp_int := pow86_cubed_lt
  have h3X_le : 3 * (2 ^ 86 : ℤ) < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h3X2_le : 3 * (2 ^ 86 : ℤ) ^ 2 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  rcases esym3_bounds (by positivity) hx with ⟨⟨he10, he1u⟩, ⟨he20, he2u⟩, ⟨he30, he3u⟩⟩
  have he1p : esym3_1 x < p_secp_int := lt_trans he1u h3X_le
  have he2p : esym3_2 x < p_secp_int := lt_trans he2u h3X2_le
  have he3_5p : esym3_3 x < 5 * p_secp_int := lt_trans he3u hX3
  have htp := targetPowers_bounds hp tp hxR hyR hval
  rcases htp with ⟨⟨hxR20, hxR2u⟩, _, _, _, _⟩
  change 0 ≤ tp.xR2 at hxR20; change tp.xR2 < p_secp_int at hxR2u
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  have pxRc1 := mul_nonneg_lt hxR.1 hxR.2 hc1.1 hc1.2
  have pyRc2 := mul_nonneg_lt hyR.1 hyR.2 hc2.1 hc2.2
  have pc2sq := sq_nonneg_lt hc2.1 hc2.2
  have pc1sq := sq_nonneg_lt hc1.1 hc1.2
  have pc0sq := sq_nonneg_lt hc0.1 hc0.2
  have pc1c0 := mul_nonneg_lt hc1.1 hc1.2 hc0.1 hc0.2
  have pxRe1 := mul_nonneg_lt hxR.1 hxR.2 he10 he1p
  have pxRe2 := mul_nonneg_lt hxR.1 hxR.2 he20 he2p
  have pxRe3 := mul_nonneg_lt hxR.1 hxR.2 he30 he3_5p
  have he3_5p2 : esym3_3 x < 5 * p_secp_int ^ 2 := by nlinarith
  have hxRe3_5p2 : tp.xR * esym3_3 x < 5 * p_secp_int ^ 2 := by
    linarith [show p_secp_int * (5 * p_secp_int) = 5 * p_secp_int ^ 2 by ring]
  intro k
  fin_cases k <;> unfold L3 <;> rw [abs_lt] <;> constructor <;> linarith

private lemma esym5_bounds {x : Fin 5 → ℤ} {X : ℤ} (_hX : 0 ≤ X)
    (hx : ∀ i, 0 ≤ x i ∧ x i < X) :
    (0 ≤ esym5_1 x ∧ esym5_1 x < 5 * X) ∧
    (0 ≤ esym5_2 x ∧ esym5_2 x < 10 * X ^ 2) ∧
    (0 ≤ esym5_3 x ∧ esym5_3 x < 10 * X ^ 3) ∧
    (0 ≤ esym5_4 x ∧ esym5_4 x < 5 * X ^ 4) ∧
    (0 ≤ esym5_5 x ∧ esym5_5 x < X ^ 5) := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3; have hx4 := hx 4
  unfold esym5_1 esym5_2 esym5_3 esym5_4 esym5_5
  have h2_lt : ∀ a b, (0 ≤ a ∧ a < X) → (0 ≤ b ∧ b < X) → 0 ≤ a * b ∧ a * b < X ^ 2 := by
    intro a b ha hb
    exact ⟨mul_nonneg ha.1 hb.1, by
      rw [sq]; exact mul_lt_mul'' ha.2 hb.2 ha.1 hb.1⟩
  have h3_lt : ∀ a b c, (0 ≤ a ∧ a < X) → (0 ≤ b ∧ b < X) → (0 ≤ c ∧ c < X) →
      0 ≤ a * b * c ∧ a * b * c < X ^ 3 := by
    intro a b c ha hb hc
    have hab := h2_lt a b ha hb
    exact ⟨mul_nonneg hab.1 hc.1, by
      rw [pow_succ]; exact mul_lt_mul'' hab.2 hc.2 hab.1 hc.1⟩
  have h4_lt : ∀ a b c d, (0 ≤ a ∧ a < X) → (0 ≤ b ∧ b < X) →
      (0 ≤ c ∧ c < X) → (0 ≤ d ∧ d < X) → 0 ≤ a * b * c * d ∧ a * b * c * d < X ^ 4 := by
    intro a b c d ha hb hc hd
    have habc := h3_lt a b c ha hb hc
    exact ⟨mul_nonneg habc.1 hd.1, by
      rw [pow_succ]; exact mul_lt_mul'' habc.2 hd.2 habc.1 hd.1⟩
  have h5_lt : 0 ≤ x 0 * x 1 * x 2 * x 3 * x 4 ∧ x 0 * x 1 * x 2 * x 3 * x 4 < X ^ 5 := by
    have h4 := h4_lt _ _ _ _ hx0 hx1 hx2 hx3
    exact ⟨mul_nonneg h4.1 hx4.1, by
      rw [pow_succ]; exact mul_lt_mul'' h4.2 hx4.2 h4.1 hx4.1⟩
  have t01 := h2_lt _ _ hx0 hx1; have t02 := h2_lt _ _ hx0 hx2
  have t03 := h2_lt _ _ hx0 hx3; have t04 := h2_lt _ _ hx0 hx4
  have t12 := h2_lt _ _ hx1 hx2; have t13 := h2_lt _ _ hx1 hx3
  have t14 := h2_lt _ _ hx1 hx4; have t23 := h2_lt _ _ hx2 hx3
  have t24 := h2_lt _ _ hx2 hx4; have t34 := h2_lt _ _ hx3 hx4
  have s012 := h3_lt _ _ _ hx0 hx1 hx2; have s013 := h3_lt _ _ _ hx0 hx1 hx3
  have s014 := h3_lt _ _ _ hx0 hx1 hx4; have s023 := h3_lt _ _ _ hx0 hx2 hx3
  have s024 := h3_lt _ _ _ hx0 hx2 hx4; have s034 := h3_lt _ _ _ hx0 hx3 hx4
  have s123 := h3_lt _ _ _ hx1 hx2 hx3; have s124 := h3_lt _ _ _ hx1 hx2 hx4
  have s134 := h3_lt _ _ _ hx1 hx3 hx4; have s234 := h3_lt _ _ _ hx2 hx3 hx4
  have f0123 := h4_lt _ _ _ _ hx0 hx1 hx2 hx3
  have f0124 := h4_lt _ _ _ _ hx0 hx1 hx2 hx4
  have f0134 := h4_lt _ _ _ _ hx0 hx1 hx3 hx4
  have f0234 := h4_lt _ _ _ _ hx0 hx2 hx3 hx4
  have f1234 := h4_lt _ _ _ _ hx1 hx2 hx3 hx4
  refine ⟨⟨by omega, by omega⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h5_lt⟩

/-- **Lemma 4.1 (`m = 5, r = 52`, Tight Per-Equation Constants `{3, 1, 3, 4, 8, 14, 24}`).** -/
theorem abs_L5_tight_lt {x c : Fin 5 → ℤ} {tp : TargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 52)
    (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hval : tp.Valid) :
    |L5 x c tp 0| < 3 * p_secp_int ^ 2 ∧
    |L5 x c tp 1| < 1 * p_secp_int ^ 2 ∧
    |L5 x c tp 2| < 3 * p_secp_int ^ 2 ∧
    |L5 x c tp 3| < 4 * p_secp_int ^ 2 ∧
    |L5 x c tp 4| < 8 * p_secp_int ^ 2 ∧
    |L5 x c tp 5| < 14 * p_secp_int ^ 2 ∧
    |L5 x c tp 6| < 24 * p_secp_int ^ 2 := by
  have hp := p_secp_int_pos
  have hp_ge20 : 20 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp20_le : 20 * p_secp_int ≤ p_secp_int ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hp_ge20 hp.le
  have hp_le_p2 : p_secp_int ≤ p_secp_int ^ 2 := by linarith only [hp, hp20_le]
  have h5X : 5 * (2 ^ 52 : ℤ) < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h10X2 : 10 * (2 ^ 52 : ℤ) ^ 2 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h10X3 : 10 * (2 ^ 52 : ℤ) ^ 3 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h5X4 : 5 * (2 ^ 52 : ℤ) ^ 4 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hX5 : (2 ^ 52 : ℤ) ^ 5 < 17 * p_secp_int := pow52_fifth_lt
  rcases esym5_bounds (by positivity) hx with
    ⟨⟨he10, he1u⟩, ⟨he20, he2u⟩, ⟨he30, he3u⟩, ⟨he40, he4u⟩, ⟨he50, he5u⟩⟩
  have he1p : esym5_1 x < p_secp_int := lt_trans he1u h5X
  have he2p : esym5_2 x < p_secp_int := lt_trans he2u h10X2
  have he3p : esym5_3 x < p_secp_int := lt_trans he3u h10X3
  have he4p : esym5_4 x < p_secp_int := lt_trans he4u h5X4
  have he5p : esym5_5 x < 17 * p_secp_int := lt_trans he5u hX5
  have he12_p2 : esym5_2 x + tp.xR * esym5_1 x < p_secp_int ^ 2 := by
    have hmul : tp.xR * esym5_1 x < p_secp_int * (5 * (2 ^ 52 : ℤ)) :=
      (mul_nonneg_lt hxR.1 hxR.2 he10 he1u).2
    have hsmall : 1 + 5 * (2 ^ 52 : ℤ) ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
    have hmul2 : p_secp_int * (1 + 5 * (2 ^ 52 : ℤ)) ≤ p_secp_int ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hsmall hp.le
    linarith only [he2p, hmul, hmul2, show p_secp_int * (1 + 5 * (2 ^ 52 : ℤ)) =
      p_secp_int + p_secp_int * (5 * (2 ^ 52 : ℤ)) by ring]
  have he34_p2 : esym5_4 x + tp.xR * esym5_3 x < p_secp_int ^ 2 := by
    have hmul : tp.xR * esym5_3 x < p_secp_int * (10 * (2 ^ 52 : ℤ) ^ 3) :=
      (mul_nonneg_lt hxR.1 hxR.2 he30 he3u).2
    have hsmall : 1 + 10 * (2 ^ 52 : ℤ) ^ 3 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
    have hmul2 : p_secp_int * (1 + 10 * (2 ^ 52 : ℤ) ^ 3) ≤ p_secp_int ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hsmall hp.le
    linarith only [he4p, hmul, hmul2, show p_secp_int * (1 + 10 * (2 ^ 52 : ℤ) ^ 3) =
      p_secp_int + p_secp_int * (10 * (2 ^ 52 : ℤ) ^ 3) by ring]
  have htp := targetPowers_bounds hp tp hxR hyR hval
  rcases htp with ⟨⟨hxR20, hxR2u⟩, ⟨hxR30, hxR3u⟩, _, ⟨hxRyR0, hxRyRu⟩, _⟩
  change 0 ≤ tp.xR2 at hxR20; change tp.xR2 < p_secp_int at hxR2u
  change 0 ≤ tp.xR3 at hxR30; change tp.xR3 < p_secp_int at hxR3u
  change 0 ≤ tp.xRyR at hxRyR0; change tp.xRyR < p_secp_int at hxRyRu
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3; have hc4 := hc 4
  have pc0sq := sq_nonneg_lt hc0.1 hc0.2
  have pc1sq := sq_nonneg_lt hc1.1 hc1.2
  have pc2sq := sq_nonneg_lt hc2.1 hc2.2
  have pc3sq := sq_nonneg_lt hc3.1 hc3.2
  have pc4sq := sq_nonneg_lt hc4.1 hc4.2
  have pxRc1 := mul_nonneg_lt hxR.1 hxR.2 hc1.1 hc1.2
  have pyRc2 := mul_nonneg_lt hyR.1 hyR.2 hc2.1 hc2.2
  have pxR2c3 := mul_nonneg_lt hxR20 hxR2u hc3.1 hc3.2
  have pxRyRc4 := mul_nonneg_lt hxRyR0 hxRyRu hc4.1 hc4.2
  have pc4c2 := mul_nonneg_lt hc4.1 hc4.2 hc2.1 hc2.2
  have pc3c1 := mul_nonneg_lt hc3.1 hc3.2 hc1.1 hc1.2
  have pc3c0 := mul_nonneg_lt hc3.1 hc3.2 hc0.1 hc0.2
  have pc1c0 := mul_nonneg_lt hc1.1 hc1.2 hc0.1 hc0.2
  have pxRe1 := mul_nonneg_lt hxR.1 hxR.2 he10 he1p
  have pxRe2 := mul_nonneg_lt hxR.1 hxR.2 he20 he2p
  have pxRe3 := mul_nonneg_lt hxR.1 hxR.2 he30 he3p
  have pxRe4 := mul_nonneg_lt hxR.1 hxR.2 he40 he4p
  have pxRe5 := mul_nonneg_lt hxR.1 hxR.2 he50 he5p
  have hxRe5_17p2 : tp.xR * esym5_5 x < 17 * p_secp_int ^ 2 := by
    linarith only [pxRe5.2, show p_secp_int * (17 * p_secp_int) = 17 * p_secp_int ^ 2 by ring]
  have hp_times2 : 2 * p_secp_int < p_secp_int ^ 2 := by linarith only [hp, hp20_le]
  have hp_times3 : 3 * p_secp_int < p_secp_int ^ 2 := by linarith only [hp, hp20_le]
  have hp_times4 : 4 * p_secp_int < p_secp_int ^ 2 := by linarith only [hp, hp20_le]
  have hp_times17 : 17 * p_secp_int < p_secp_int ^ 2 := by linarith only [hp, hp20_le]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold L5; rw [abs_lt]; constructor <;>
      linarith only [hc0.1, hc0.2, pxRc1.1, pxRc1.2, pyRc2.1, pyRc2.2, pxR2c3.1, pxR2c3.2,
        pxRyRc4.1, pxRyRc4.2, hxR30, hxR3u, hp, hp_le_p2, hp_times2]
  · unfold L5; rw [abs_lt]; constructor <;>
      linarith only [hc3.1, hc3.2, pc4sq.1, pc4sq.2, he10, he1p, hxR.1, hxR.2, hp, hp_times4]
  · unfold L5; rw [abs_lt]; constructor <;>
      linarith only [pc3sq.1, pc3sq.2, hc1.1, hc1.2, pc4c2.1, pc4c2.2, he12_p2, he20, pxRe1.1,
        hp, hp_le_p2, hp_times2]
  · unfold L5; rw [abs_lt]; constructor <;>
      linarith only [pc3c1.1, pc3c1.2, hc0.1, hc0.2, pc2sq.1, pc2sq.2, he30, he3p,
        pxRe2.1, pxRe2.2, hp, hp_le_p2, hp_times3]
  · unfold L5; rw [abs_lt]; constructor <;>
      linarith only [pc1sq.1, pc1sq.2, pc3c0.1, pc3c0.2, pc4sq.1, pc4sq.2, he34_p2, he40,
        pxRe3.1, hp, hp_le_p2]
  · unfold L5; rw [abs_lt]; constructor <;>
      linarith only [pc1c0.1, pc1c0.2, pc4c2.1, pc4c2.2, he50, he5p, pxRe4.1, pxRe4.2,
        hp, hp_le_p2, hp_times17]
  · unfold L5; rw [abs_lt]; constructor <;>
      linarith only [pc0sq.1, pc0sq.2, pc2sq.1, pc2sq.2, pxRe5.1, hxRe5_17p2, hp, hp_le_p2]

/-- **Lemma 4.1 (`m = 5, r = 52`, Uniform Bound `B_max = 24`)**. -/
theorem abs_L5_lt {x c : Fin 5 → ℤ} {tp : TargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 52)
    (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hval : tp.Valid) :
    ∀ k : Fin 7, |L5 x c tp k| < 24 * p_secp_int ^ 2 := by
  have hp2 : 0 ≤ p_secp_int ^ 2 := sq_nonneg _
  rcases abs_L5_tight_lt hx hc hxR hyR hval with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  intro k
  fin_cases k
  · exact lt_of_lt_of_le h0 (by linarith only [hp2])
  · exact lt_of_lt_of_le h1 (by linarith only [hp2])
  · exact lt_of_lt_of_le h2 (by linarith only [hp2])
  · exact lt_of_lt_of_le h3 (by linarith only [hp2])
  · exact lt_of_lt_of_le h4 (by linarith only [hp2])
  · exact lt_of_lt_of_le h5 (by linarith only [hp2])
  · exact h6

private lemma esym7_bounds {x : Fin 7 → ℤ} {X : ℤ} (_hX : 0 ≤ X)
    (hx : ∀ i, 0 ≤ x i ∧ x i < X) :
    (0 ≤ esym7_1 x ∧ esym7_1 x < 7 * X) ∧
    (0 ≤ esym7_2 x ∧ esym7_2 x < 21 * X ^ 2) ∧
    (0 ≤ esym7_3 x ∧ esym7_3 x < 35 * X ^ 3) ∧
    (0 ≤ esym7_4 x ∧ esym7_4 x < 35 * X ^ 4) ∧
    (0 ≤ esym7_5 x ∧ esym7_5 x < 21 * X ^ 5) ∧
    (0 ≤ esym7_6 x ∧ esym7_6 x < 7 * X ^ 6) ∧
    (0 ≤ esym7_7 x ∧ esym7_7 x < X ^ 7) := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
  have hx4 := hx 4; have hx5 := hx 5; have hx6 := hx 6
  -- Bound the prefix (0,1,2) and suffix (3,4,5,6) symmetric polynomials cleanly!
  have h_mul_bound : ∀ {a b A B : ℤ}, (0 ≤ a ∧ a < A) → (0 ≤ b ∧ b < B) →
      0 ≤ a * b ∧ a * b < A * B := fun ha hb =>
    ⟨mul_nonneg ha.1 hb.1, mul_lt_mul'' ha.2 hb.2 ha.1 hb.1⟩
  -- Prefix (x0, x1, x2):
  let p1 := x 0 + x 1 + x 2
  let p2 := x 0 * x 1 + x 0 * x 2 + x 1 * x 2
  let p3 := x 0 * x 1 * x 2
  have hp1 : 0 ≤ p1 ∧ p1 < 3 * X := ⟨by omega, by omega⟩
  have hp2 : 0 ≤ p2 ∧ p2 < 3 * X ^ 2 := by
    have a01 := h_mul_bound hx0 hx1
    have a02 := h_mul_bound hx0 hx2
    have a12 := h_mul_bound hx1 hx2
    exact ⟨by linarith, by rw [sq]; linarith⟩
  have hp3 : 0 ≤ p3 ∧ p3 < X ^ 3 := by
    have a01 := h_mul_bound hx0 hx1
    have a012 := h_mul_bound a01 hx2
    exact ⟨a012.1, by rw [show X ^ 3 = X * X * X by ring]; exact a012.2⟩
  -- Suffix (x3, x4, x5, x6):
  let q1 := x 3 + x 4 + x 5 + x 6
  let q2 := x 3 * x 4 + x 3 * x 5 + x 3 * x 6 + x 4 * x 5 + x 4 * x 6 + x 5 * x 6
  let q3 := x 3 * x 4 * x 5 + x 3 * x 4 * x 6 + x 3 * x 5 * x 6 + x 4 * x 5 * x 6
  let q4 := x 3 * x 4 * x 5 * x 6
  have hq1 : 0 ≤ q1 ∧ q1 < 4 * X := ⟨by omega, by omega⟩
  have hq2 : 0 ≤ q2 ∧ q2 < 6 * X ^ 2 := by
    have b34 := h_mul_bound hx3 hx4; have b35 := h_mul_bound hx3 hx5
    have b36 := h_mul_bound hx3 hx6; have b45 := h_mul_bound hx4 hx5
    have b46 := h_mul_bound hx4 hx6; have b56 := h_mul_bound hx5 hx6
    exact ⟨by linarith, by rw [sq]; linarith⟩
  have hq3 : 0 ≤ q3 ∧ q3 < 4 * X ^ 3 := by
    have b345 := h_mul_bound (h_mul_bound hx3 hx4) hx5
    have b346 := h_mul_bound (h_mul_bound hx3 hx4) hx6
    have b356 := h_mul_bound (h_mul_bound hx3 hx5) hx6
    have b456 := h_mul_bound (h_mul_bound hx4 hx5) hx6
    exact ⟨by linarith, by rw [show X ^ 3 = X * X * X by ring]; linarith⟩
  have hq4 : 0 ≤ q4 ∧ q4 < X ^ 4 := by
    have b345 := h_mul_bound (h_mul_bound hx3 hx4) hx5
    have b3456 := h_mul_bound b345 hx6
    exact ⟨b3456.1, by rw [show X ^ 4 = X * X * X * X by ring]; exact b3456.2⟩
  -- Combine p_i and q_j
  have m11 := h_mul_bound hp1 hq1
  have m21 := h_mul_bound hp2 hq1
  have m12 := h_mul_bound hp1 hq2
  have m31 := h_mul_bound hp3 hq1
  have m22 := h_mul_bound hp2 hq2
  have m13 := h_mul_bound hp1 hq3
  have m32 := h_mul_bound hp3 hq2
  have m23 := h_mul_bound hp2 hq3
  have m14 := h_mul_bound hp1 hq4
  have m33 := h_mul_bound hp3 hq3
  have m24 := h_mul_bound hp2 hq4
  have m34 := h_mul_bound hp3 hq4
  have h1 : 0 ≤ esym7_1 x ∧ esym7_1 x < 7 * X := by unfold esym7_1; omega
  have h2 : 0 ≤ esym7_2 x ∧ esym7_2 x < 21 * X ^ 2 := by
    have heq : esym7_2 x = p1 * q1 + p2 + q2 := rfl
    rw [heq]
    constructor
    · linarith only [m11.1, hp2.1, hq2.1]
    · linarith only [m11.2, hp2.2, hq2.2, show (3 * X) * (4 * X) = 12 * X ^ 2 by ring]
  have h3 : 0 ≤ esym7_3 x ∧ esym7_3 x < 35 * X ^ 3 := by
    have heq : esym7_3 x = p2 * q1 + p1 * q2 + p3 + q3 := rfl
    rw [heq]
    constructor
    · linarith only [m21.1, m12.1, hp3.1, hq3.1]
    · linarith only [m21.2, m12.2, hp3.2, hq3.2,
        show (3 * X ^ 2) * (4 * X) = 12 * X ^ 3 by ring,
        show (3 * X) * (6 * X ^ 2) = 18 * X ^ 3 by ring]
  have h4 : 0 ≤ esym7_4 x ∧ esym7_4 x < 35 * X ^ 4 := by
    have heq : esym7_4 x = p3 * q1 + p2 * q2 + p1 * q3 + q4 := rfl
    rw [heq]
    constructor
    · linarith only [m31.1, m22.1, m13.1, hq4.1]
    · linarith only [m31.2, m22.2, m13.2, hq4.2,
        show X ^ 3 * (4 * X) = 4 * X ^ 4 by ring,
        show (3 * X ^ 2) * (6 * X ^ 2) = 18 * X ^ 4 by ring,
        show (3 * X) * (4 * X ^ 3) = 12 * X ^ 4 by ring]
  have h5 : 0 ≤ esym7_5 x ∧ esym7_5 x < 21 * X ^ 5 := by
    have heq : esym7_5 x = p3 * q2 + p2 * q3 + p1 * q4 := rfl
    rw [heq]
    constructor
    · linarith only [m32.1, m23.1, m14.1]
    · linarith only [m32.2, m23.2, m14.2,
        show X ^ 3 * (6 * X ^ 2) = 6 * X ^ 5 by ring,
        show (3 * X ^ 2) * (4 * X ^ 3) = 12 * X ^ 5 by ring,
        show (3 * X) * X ^ 4 = 3 * X ^ 5 by ring]
  have h6 : 0 ≤ esym7_6 x ∧ esym7_6 x < 7 * X ^ 6 := by
    have heq : esym7_6 x = p3 * q3 + p2 * q4 := rfl
    rw [heq]
    constructor
    · linarith only [m33.1, m24.1]
    · linarith only [m33.2, m24.2,
        show X ^ 3 * (4 * X ^ 3) = 4 * X ^ 6 by ring,
        show (3 * X ^ 2) * X ^ 4 = 3 * X ^ 6 by ring]
  have h7 : 0 ≤ esym7_7 x ∧ esym7_7 x < X ^ 7 := by
    have heq : esym7_7 x = p3 * q4 := by unfold esym7_7; ring
    rw [heq]
    exact ⟨m34.1, by linarith only [m34.2, show X ^ 3 * X ^ 4 = X ^ 7 by ring]⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **Lemma 4.1 (`m = 7, r = 37`)**: `|L7 x c tp k| < 23 * p_secp^2` for all `k : Fin 9`. -/
theorem abs_L7_lt {x c : Fin 7 → ℤ} {tp : TargetPowers p_secp}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ 37)
    (hc : ∀ i, 0 ≤ c i ∧ c i < p_secp_int)
    (hxR : 0 ≤ tp.xR ∧ tp.xR < p_secp_int)
    (hyR : 0 ≤ tp.yR ∧ tp.yR < p_secp_int)
    (hval : tp.Valid) :
    ∀ k : Fin 9, |L7 x c tp k| < 23 * p_secp_int ^ 2 := by
  have hp := p_secp_int_pos
  have hp_ge20 : 20 ≤ p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hp20_le : 20 * p_secp_int ≤ p_secp_int ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hp_ge20 hp.le
  have hp_le_p2 : p_secp_int ≤ p_secp_int ^ 2 := by linarith only [hp, hp20_le]
  have h7X : 7 * (2 ^ 37 : ℤ) < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h21X2 : 21 * (2 ^ 37 : ℤ) ^ 2 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h35X3 : 35 * (2 ^ 37 : ℤ) ^ 3 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h35X4 : 35 * (2 ^ 37 : ℤ) ^ 4 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h21X5 : 21 * (2 ^ 37 : ℤ) ^ 5 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have h7X6 : 7 * (2 ^ 37 : ℤ) ^ 6 < p_secp_int := by unfold p_secp_int p_secp; norm_num
  have hX7 : (2 ^ 37 : ℤ) ^ 7 < 9 * p_secp_int := pow37_seventh_lt
  rcases esym7_bounds (by positivity) hx with
    ⟨⟨he10, he1u⟩, ⟨he20, he2u⟩, ⟨he30, he3u⟩, ⟨he40, he4u⟩, ⟨he50, he5u⟩, ⟨he60, he6u⟩, ⟨he70, he7u⟩⟩
  have he1p : esym7_1 x < p_secp_int := lt_trans he1u h7X
  have he2p : esym7_2 x < p_secp_int := lt_trans he2u h21X2
  have he3p : esym7_3 x < p_secp_int := lt_trans he3u h35X3
  have he4p : esym7_4 x < p_secp_int := lt_trans he4u h35X4
  have he5p : esym7_5 x < p_secp_int := lt_trans he5u h21X5
  have he6p : esym7_6 x < p_secp_int := lt_trans he6u h7X6
  have he7p : esym7_7 x < 9 * p_secp_int := lt_trans he7u hX7
  have htp := targetPowers_bounds hp tp hxR hyR hval
  rcases htp with ⟨⟨hxR20, hxR2u⟩, ⟨hxR30, hxR3u⟩, ⟨hxR40, hxR4u⟩, ⟨hxRyR0, hxRyRu⟩, ⟨hxR2yR0, hxR2yRu⟩⟩
  change 0 ≤ tp.xR2 at hxR20; change tp.xR2 < p_secp_int at hxR2u
  change 0 ≤ tp.xR3 at hxR30; change tp.xR3 < p_secp_int at hxR3u
  change 0 ≤ tp.xR4 at hxR40; change tp.xR4 < p_secp_int at hxR4u
  change 0 ≤ tp.xRyR at hxRyR0; change tp.xRyR < p_secp_int at hxRyRu
  change 0 ≤ tp.xR2yR at hxR2yR0; change tp.xR2yR < p_secp_int at hxR2yRu
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
  have hc4 := hc 4; have hc5 := hc 5; have hc6 := hc 6
  have pc0sq := sq_nonneg_lt hc0.1 hc0.2
  have pc1sq := sq_nonneg_lt hc1.1 hc1.2
  have pc2sq := sq_nonneg_lt hc2.1 hc2.2
  have pc3sq := sq_nonneg_lt hc3.1 hc3.2
  have pc4sq := sq_nonneg_lt hc4.1 hc4.2
  have pc5sq := sq_nonneg_lt hc5.1 hc5.2
  have pc6sq := sq_nonneg_lt hc6.1 hc6.2
  have pxRc1 := mul_nonneg_lt hxR.1 hxR.2 hc1.1 hc1.2
  have pyRc2 := mul_nonneg_lt hyR.1 hyR.2 hc2.1 hc2.2
  have pxR2c3 := mul_nonneg_lt hxR20 hxR2u hc3.1 hc3.2
  have pxRyRc4 := mul_nonneg_lt hxRyR0 hxRyRu hc4.1 hc4.2
  have pxR3c5 := mul_nonneg_lt hxR30 hxR3u hc5.1 hc5.2
  have pxR2yRc6 := mul_nonneg_lt hxR2yR0 hxR2yRu hc6.1 hc6.2
  have pc6c4 := mul_nonneg_lt hc6.1 hc6.2 hc4.1 hc4.2
  have pc5c3 := mul_nonneg_lt hc5.1 hc5.2 hc3.1 hc3.2
  have pc6c2 := mul_nonneg_lt hc6.1 hc6.2 hc2.1 hc2.2
  have pc5c1 := mul_nonneg_lt hc5.1 hc5.2 hc1.1 hc1.2
  have pc4c2 := mul_nonneg_lt hc4.1 hc4.2 hc2.1 hc2.2
  have pc3c1 := mul_nonneg_lt hc3.1 hc3.2 hc1.1 hc1.2
  have pc5c0 := mul_nonneg_lt hc5.1 hc5.2 hc0.1 hc0.2
  have pc3c0 := mul_nonneg_lt hc3.1 hc3.2 hc0.1 hc0.2
  have pc1c0 := mul_nonneg_lt hc1.1 hc1.2 hc0.1 hc0.2
  have pxRe1 := mul_nonneg_lt hxR.1 hxR.2 he10 he1p
  have pxRe2 := mul_nonneg_lt hxR.1 hxR.2 he20 he2p
  have pxRe3 := mul_nonneg_lt hxR.1 hxR.2 he30 he3p
  have pxRe4 := mul_nonneg_lt hxR.1 hxR.2 he40 he4p
  have pxRe5 := mul_nonneg_lt hxR.1 hxR.2 he50 he5p
  have pxRe6 := mul_nonneg_lt hxR.1 hxR.2 he60 he6p
  have pxRe7 := mul_nonneg_lt hxR.1 hxR.2 he70 he7p
  have hxRe7_9p2 : tp.xR * esym7_7 x < 9 * p_secp_int ^ 2 := by
    linarith only [pxRe7.2, show p_secp_int * (9 * p_secp_int) = 9 * p_secp_int ^ 2 by ring]
  have hp9 : 9 * p_secp_int < p_secp_int ^ 2 := by linarith only [hp, hp20_le]
  intro k
  fin_cases k <;> unfold L7 <;> rw [abs_lt] <;> constructor
  · linarith only [hc0.1, pxRc1.1, pyRc2.2, pxR2c3.1, pxRyRc4.2, pxR3c5.1, pxR2yRc6.2, hxR40, hp, hp_le_p2]
  · linarith only [hc0.2, pxRc1.2, pyRc2.1, pxR2c3.2, pxRyRc4.1, pxR3c5.2, pxR2yRc6.1, hxR4u, hp, hp_le_p2]
  · linarith only [hc5.1, pc6sq.2, he10, hxR.1, hp, hp_le_p2]
  · linarith only [hc5.2, pc6sq.1, he1p, hxR.2, hp, hp_le_p2]
  · linarith only [pc5sq.1, hc3.1, pc6c4.2, he2p, pxRe1.2, hp, hp_le_p2]
  · linarith only [pc5sq.2, hc3.2, pc6c4.1, he20, pxRe1.1, hp, hp_le_p2]
  · linarith only [pc5c3.1, hc1.1, pc4sq.2, pc6c2.2, he30, pxRe2.1, hp, hp_le_p2]
  · linarith only [pc5c3.2, hc1.2, pc4sq.1, pc6c2.1, he3p, pxRe2.2, hp, hp_le_p2]
  · linarith only [pc3sq.1, pc5c1.1, hc0.1, pc4c2.2, pc6sq.2, he4p, pxRe3.2, hp, hp_le_p2]
  · linarith only [pc3sq.2, pc5c1.2, hc0.2, pc4c2.1, pc6sq.1, he40, pxRe3.1, hp, hp_le_p2]
  · linarith only [pc3c1.1, pc5c0.1, pc2sq.2, pc6c4.2, he50, pxRe4.1, hp, hp_le_p2]
  · linarith only [pc3c1.2, pc5c0.2, pc2sq.1, pc6c4.1, he5p, pxRe4.2, hp, hp_le_p2]
  · linarith only [pc1sq.1, pc3c0.1, pc4sq.2, pc6c2.2, he6p, pxRe5.2, hp, hp9, hp_le_p2]
  · linarith only [pc1sq.2, pc3c0.2, pc4sq.1, pc6c2.1, he60, pxRe5.1, hp, hp_le_p2]
  · linarith only [pc1c0.1, pc4c2.2, he70, pxRe6.1, hp, hp_le_p2]
  · linarith only [pc1c0.2, pc4c2.1, he7p, pxRe6.2, hp, hp9, hp_le_p2]
  · linarith only [pc0sq.1, pc2sq.2, hxRe7_9p2, hp, hp_le_p2]
  · linarith only [pc0sq.2, pc2sq.1, pxRe7.1, hp, hp_le_p2]

/-! ## Theorem 3.2: Exact RNS/CRT Soundness, Completeness & Quotient Uniqueness -/

section RNSCorrectness

lemma int_eq_zero_of_dvd_of_abs_lt {a b : ℤ} (h : a ∣ b) (hlt : |b| < a) : b = 0 := by
  rcases h with ⟨k, rfl⟩
  by_cases hk : k = 0
  · simp [hk]
  · exfalso
    have hk1 : 1 ≤ |k| := Int.one_le_abs hk
    have ha0 : 0 ≤ a := le_trans (abs_nonneg _) (le_of_lt hlt)
    have habs : a ≤ |a * k| := by
      rw [abs_mul, abs_of_nonneg ha0]
      exact le_mul_of_one_le_right ha0 hk1
    exact absurd (habs.trans_lt hlt) (lt_irrefl _)

private lemma prod_dvd_of_pairwise_coprime_int {t : ℕ} {moduli : Fin t → ℕ}
    (hcop : Pairwise (fun i j => Nat.Coprime (moduli i) (moduli j)))
    {z : ℤ} (hdvd : ∀ j : Fin t, (moduli j : ℤ) ∣ z) :
    ((∏ j : Fin t, moduli j : ℕ) : ℤ) ∣ z := by
  push_cast
  apply Fintype.prod_dvd_of_coprime
  · intro i j hij
    exact Nat.isCoprime_iff_coprime.mpr (hcop hij)
  · exact hdvd

/-- **Theorem 3.2 (Exact RNS/CRT Soundness & Completeness).** -/
theorem rns_iff_dvd_p {p B t : ℕ} (hp : 0 < p) {moduli : Fin t → ℕ}
    (hcop : Pairwise (fun i j => Nat.Coprime (moduli i) (moduli j)))
    (hM : 2 * B * p ^ 2 < ∏ j : Fin t, moduli j)
    {L : ℤ} (hL : |L| < (B : ℤ) * (p : ℤ) ^ 2) :
    (p : ℤ) ∣ L ↔
      ∃ q : ℤ, |q| < (B : ℤ) * (p : ℤ) ∧ ∀ j : Fin t, (moduli j : ℤ) ∣ (L - q * p) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_, fun j => ?_⟩
    · have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
      rw [mul_comm (p : ℤ) q, abs_mul, abs_of_pos hp_pos] at hL
      have hmul : |q| * (p : ℤ) < ((B : ℤ) * (p : ℤ)) * (p : ℤ) := by
        simpa [sq, mul_assoc] using hL
      exact lt_of_mul_lt_mul_right hmul (le_of_lt hp_pos)
    · rw [mul_comm q (p : ℤ), sub_self]
      exact dvd_zero _
  · rintro ⟨q, hq, hmod⟩
    let M : ℤ := ((∏ j : Fin t, moduli j : ℕ) : ℤ)
    have hM_dvd : M ∣ (L - q * p) := prod_dvd_of_pairwise_coprime_int hcop hmod
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
    have hM_bound : (2 : ℤ) * (B : ℤ) * (p : ℤ) ^ 2 < M := by
      dsimp [M]; exact_mod_cast hM
    have hlt_M : |L - q * p| < M := by
      calc
        |L - q * p| ≤ |L| + |q * p| := abs_sub L (q * p)
        _ = |L| + |q| * (p : ℤ) := by rw [abs_mul, abs_of_nonneg (le_of_lt hp_pos)]
        _ < (B : ℤ) * (p : ℤ) ^ 2 + ((B : ℤ) * (p : ℤ)) * (p : ℤ) :=
          add_lt_add hL (mul_lt_mul_of_pos_right hq hp_pos)
        _ = 2 * (B : ℤ) * (p : ℤ) ^ 2 := by ring
        _ < M := hM_bound
    have hz : L - q * p = 0 := int_eq_zero_of_dvd_of_abs_lt hM_dvd hlt_M
    exact ⟨q, by linarith⟩

/-- **Theorem 3.2 (Uniqueness of Witness Quotient).** -/
theorem rns_quotient_unique {p B t : ℕ} (hp : 0 < p) {moduli : Fin t → ℕ}
    (hcop : Pairwise (fun i j => Nat.Coprime (moduli i) (moduli j)))
    (hM : 2 * B * p ^ 2 < ∏ j : Fin t, moduli j)
    {L q₁ q₂ : ℤ} (hL : |L| < (B : ℤ) * (p : ℤ) ^ 2)
    (hq₁ : |q₁| ≤ (B : ℤ) * (p : ℤ)) (hq₂ : |q₂| ≤ (B : ℤ) * (p : ℤ))
    (hm₁ : ∀ j : Fin t, (moduli j : ℤ) ∣ (L - q₁ * p))
    (hm₂ : ∀ j : Fin t, (moduli j : ℤ) ∣ (L - q₂ * p)) :
    q₁ = q₂ := by
  let M : ℤ := ((∏ j : Fin t, moduli j : ℕ) : ℤ)
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  have hM_bound : (2 : ℤ) * (B : ℤ) * (p : ℤ) ^ 2 < M := by
    dsimp [M]; exact_mod_cast hM
  have lift_eq : ∀ q : ℤ, |q| ≤ (B : ℤ) * (p : ℤ) →
      (∀ j : Fin t, (moduli j : ℤ) ∣ (L - q * p)) → L = q * p := by
    intro q hq hmod
    have hM_dvd : M ∣ (L - q * p) := prod_dvd_of_pairwise_coprime_int hcop hmod
    have hlt_M : |L - q * p| < M := by
      calc
        |L - q * p| ≤ |L| + |q * p| := abs_sub L (q * p)
        _ = |L| + |q| * (p : ℤ) := by rw [abs_mul, abs_of_nonneg (le_of_lt hp_pos)]
        _ < (B : ℤ) * (p : ℤ) ^ 2 + ((B : ℤ) * (p : ℤ)) * (p : ℤ) :=
          add_lt_add_of_lt_of_le hL (mul_le_mul_of_nonneg_right hq (le_of_lt hp_pos))
        _ = 2 * (B : ℤ) * (p : ℤ) ^ 2 := by ring
        _ < M := hM_bound
    exact sub_eq_zero.mp (int_eq_zero_of_dvd_of_abs_lt hM_dvd hlt_M)
  have e₁ := lift_eq q₁ hq₁ hm₁
  have e₂ := lift_eq q₂ hq₂ hm₂
  have hmul : q₁ * (p : ℤ) = q₂ * (p : ℤ) := e₁.symm.trans e₂
  exact mul_right_cancel₀ (ne_of_gt hp_pos) hmul

/-- **Theorem 3.2 (Shifted Unsigned Quotient Form for BTN Encoding).**
For `q' ∈ [0, 2 B p)`, `L ≡ (q' - B*p) * p (mod m_j)` holds for all `j` iff `p ∣ L`,
and when it holds, `q'` is uniquely determined. -/
theorem rns_iff_existsUnique_shifted {p B t : ℕ} (hp : 0 < p) (_hB : 0 < B) {moduli : Fin t → ℕ}
    (hcop : Pairwise (fun i j => Nat.Coprime (moduli i) (moduli j)))
    (hM : 2 * B * p ^ 2 < ∏ j : Fin t, moduli j)
    {L : ℤ} (hL : |L| < (B : ℤ) * (p : ℤ) ^ 2) :
    (p : ℤ) ∣ L ↔
      ∃ q' : ℕ, q' < 2 * B * p ∧
        ∀ j : Fin t, (moduli j : ℤ) ∣ (L - ((q' : ℤ) - (B : ℤ) * (p : ℤ)) * (p : ℤ)) := by
  let Bp : ℤ := (B : ℤ) * (p : ℤ)
  have h2Bp : (2 : ℤ) * (B : ℤ) * (p : ℤ) = 2 * Bp := mul_assoc 2 (B : ℤ) (p : ℤ)
  constructor
  · intro hdvd
    rcases (rns_iff_dvd_p hp hcop hM hL).mp hdvd with ⟨q, hq, hmod⟩
    change |q| < Bp at hq
    have hq_nonneg : 0 ≤ q + Bp := by have := (abs_lt.mp hq).1; omega
    have hq_lt : q + Bp < 2 * Bp := by have := (abs_lt.mp hq).2; omega
    refine ⟨(q + Bp).toNat, ?_, fun j => ?_⟩
    · zify
      rw [Int.toNat_of_nonneg hq_nonneg]
      rw [h2Bp]
      exact hq_lt
    · rw [Int.toNat_of_nonneg hq_nonneg]
      have hsub : q + Bp - (B : ℤ) * (p : ℤ) = q := by dsimp [Bp]; ring
      rw [hsub]
      exact hmod j
  · rintro ⟨q', hq', hmod⟩
    have hq'_lt : (q' : ℤ) < 2 * Bp := by
      calc
        (q' : ℤ) < ((2 * B * p : ℕ) : ℤ) := by exact_mod_cast hq'
        _ = 2 * Bp := by push_cast; dsimp [Bp]; ring
    have hq_le : |(q' : ℤ) - Bp| ≤ Bp := by
      rw [abs_le]
      constructor <;> omega
    let M : ℤ := ((∏ j : Fin t, moduli j : ℕ) : ℤ)
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
    have hM_bound : (2 : ℤ) * (B : ℤ) * (p : ℤ) ^ 2 < M := by
      dsimp [M]; exact_mod_cast hM
    have hM_dvd : M ∣ (L - ((q' : ℤ) - (B : ℤ) * (p : ℤ)) * (p : ℤ)) :=
      prod_dvd_of_pairwise_coprime_int hcop hmod
    have hlt_M : |L - ((q' : ℤ) - (B : ℤ) * (p : ℤ)) * (p : ℤ)| < M := by
      calc
        |L - ((q' : ℤ) - (B : ℤ) * (p : ℤ)) * (p : ℤ)|
            ≤ |L| + |((q' : ℤ) - (B : ℤ) * (p : ℤ)) * (p : ℤ)| := abs_sub _ _
        _ = |L| + |(q' : ℤ) - (B : ℤ) * (p : ℤ)| * (p : ℤ) := by
          rw [abs_mul, abs_of_nonneg (le_of_lt hp_pos)]
        _ < (B : ℤ) * (p : ℤ) ^ 2 + ((B : ℤ) * (p : ℤ)) * (p : ℤ) :=
          add_lt_add_of_lt_of_le hL (mul_le_mul_of_nonneg_right hq_le (le_of_lt hp_pos))
        _ = 2 * (B : ℤ) * (p : ℤ) ^ 2 := by ring
        _ < M := hM_bound
    have hz : L - ((q' : ℤ) - (B : ℤ) * (p : ℤ)) * (p : ℤ) = 0 :=
      int_eq_zero_of_dvd_of_abs_lt hM_dvd hlt_M
    exact ⟨(q' : ℤ) - (B : ℤ) * (p : ℤ), by linarith⟩

theorem rns_shifted_unique {p B t : ℕ} (hp : 0 < p) {moduli : Fin t → ℕ}
    (hcop : Pairwise (fun i j => Nat.Coprime (moduli i) (moduli j)))
    (hM : 2 * B * p ^ 2 < ∏ j : Fin t, moduli j)
    {L : ℤ} (hL : |L| < (B : ℤ) * (p : ℤ) ^ 2)
    {q'₁ q'₂ : ℕ} (hq₁ : q'₁ < 2 * B * p) (hq₂ : q'₂ < 2 * B * p)
    (hm₁ : ∀ j : Fin t, (moduli j : ℤ) ∣ (L - ((q'₁ : ℤ) - (B : ℤ) * (p : ℤ)) * (p : ℤ)))
    (hm₂ : ∀ j : Fin t, (moduli j : ℤ) ∣ (L - ((q'₂ : ℤ) - (B : ℤ) * (p : ℤ)) * (p : ℤ))) :
    q'₁ = q'₂ := by
  let Bp : ℤ := (B : ℤ) * (p : ℤ)
  have h1 : (q'₁ : ℤ) < 2 * Bp := by
    calc (q'₁ : ℤ) < ((2 * B * p : ℕ) : ℤ) := by exact_mod_cast hq₁
      _ = 2 * Bp := by push_cast; dsimp [Bp]; ring
  have h2 : (q'₂ : ℤ) < 2 * Bp := by
    calc (q'₂ : ℤ) < ((2 * B * p : ℕ) : ℤ) := by exact_mod_cast hq₂
      _ = 2 * Bp := by push_cast; dsimp [Bp]; ring
  have hb₁ : |(q'₁ : ℤ) - Bp| ≤ Bp := by rw [abs_le]; constructor <;> omega
  have hb₂ : |(q'₂ : ℤ) - Bp| ≤ Bp := by rw [abs_le]; constructor <;> omega
  have heq := rns_quotient_unique hp hcop hM hL hb₁ hb₂ hm₁ hm₂
  omega

end RNSCorrectness

/-! ## Concrete 9-Modulus 64-Bit RNS Basis for secp256k1 -/

/-- Concrete 9-prime 64-bit RNS basis (largest 9 primes `< 2^64`). -/
def secpRnsModuli : Fin 9 → ℕ :=
  ![2^64 - 59, 2^64 - 83, 2^64 - 95, 2^64 - 179, 2^64 - 189,
    2^64 - 257, 2^64 - 279, 2^64 - 323, 2^64 - 353]

lemma secpRnsModuli_range (j : Fin 9) :
    2 ^ 63 < secpRnsModuli j ∧ secpRnsModuli j < 2 ^ 64 := by
  fin_cases j <;> simp [secpRnsModuli]

lemma secpRnsModuli_pos (j : Fin 9) : 0 < secpRnsModuli j :=
  lt_trans (by positivity) (secpRnsModuli_range j).1

lemma secpRnsModuli_coprime :
    Pairwise (fun i j => Nat.Coprime (secpRnsModuli i) (secpRnsModuli j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (dsimp [secpRnsModuli]; decide)

theorem any_nine_64bit_prod_gt {m : Fin 9 → ℕ} (hm : ∀ j : Fin 9, 2 ^ 63 < m j) :
    48 * p_secp ^ 2 < ∏ j : Fin 9, m j := by
  have hle : (2 ^ 63 + 1 : ℕ) ^ 9 ≤ ∏ j : Fin 9, m j := by
    calc
      (2 ^ 63 + 1 : ℕ) ^ 9 = ∏ _j : Fin 9, (2 ^ 63 + 1 : ℕ) := by simp
      _ ≤ ∏ j : Fin 9, m j := Finset.prod_le_prod fun j _ => hm j
  have hlt_pow : (2 ^ 63 : ℕ) ^ 9 < (2 ^ 63 + 1 : ℕ) ^ 9 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by norm_num)
  have h1 : 48 * p_secp ^ 2 < 2 ^ 518 := bound_48p2_lt_2p518
  have h2 : (2 : ℕ) ^ 518 < (2 ^ 63 : ℕ) ^ 9 := by
    have hpow : (2 ^ 63 : ℕ) ^ 9 = 2 ^ 567 :=
      (pow_mul 2 63 9).symm.trans (congrArg (2 ^ ·) (by norm_num : 63 * 9 = 567))
    rw [hpow]
    exact bound_2p518_lt_2p567
  omega

lemma secpRnsModuli_prod_gt_48p2 : 48 * p_secp ^ 2 < ∏ j : Fin 9, secpRnsModuli j :=
  any_nine_64bit_prod_gt fun j => (secpRnsModuli_range j).1

lemma secpRnsModuli_prod_gt_2Bp2 {B : ℕ} (hB : B ≤ 24) :
    2 * B * p_secp ^ 2 < ∏ j : Fin 9, secpRnsModuli j := by
  have hle : 2 * B * p_secp ^ 2 ≤ 48 * p_secp ^ 2 := by nlinarith
  exact lt_of_le_of_lt hle secpRnsModuli_prod_gt_48p2

lemma secpRnsModuli_prod_gt_2Bp {B : ℕ} (hB : B ≤ 24) :
    2 * B * p_secp < ∏ j : Fin 9, secpRnsModuli j := by
  have hp1 : p_secp ≤ p_secp ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right p_secp p_secp_pos
  have hle : 2 * B * p_secp ≤ 2 * B * p_secp ^ 2 := Nat.mul_le_mul_left (2 * B) hp1
  exact lt_of_le_of_lt hle (secpRnsModuli_prod_gt_2Bp2 hB)

end QRR
