import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Standalone Walsh–Hadamard identities

The proof bodies are extracted from the previously built algebraic module,
with a standalone namespace and no imports from the local project. The
extracted file has not been independently rebuilt.
-/

open scoped BigOperators
noncomputable section

namespace StandaloneWalshHadamard

/-- Natural-number inner product of binary vectors in `Fin s → ZMod 2`. -/
def dotZMod2 {s : ℕ} (x y : Fin s → ZMod 2) : ℕ :=
  ∑ i : Fin s, (x i).val * (y i).val

/-- Unnormalized Walsh–Hadamard transform on `(Fin s → ZMod 2) → ℝ`. -/
def wht {s : ℕ} (f : (Fin s → ZMod 2) → ℝ) (ξ : Fin s → ZMod 2) : ℝ :=
  ∑ x : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 x ξ) * f x

private lemma dotZMod2_cast_zmod {s : ℕ} (x y : Fin s → ZMod 2) :
    ((dotZMod2 x y : ℕ) : ZMod 2) = ∑ i : Fin s, x i * y i := by
  unfold dotZMod2
  push_cast
  simp only [ZMod.natCast_zmod_val]

private lemma neg_one_pow_mod_two (a b : ℕ) (h : (a : ZMod 2) = (b : ZMod 2)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have hmod : a % 2 = b % 2 := by
    have h1 := (ZMod.natCast_eq_natCast_iff a b 2).mp h
    simpa [Nat.ModEq] using h1
  have ha : (-1 : ℝ) ^ a = (-1 : ℝ) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    simp
  have hb : (-1 : ℝ) ^ b = (-1 : ℝ) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul]
    simp
  rw [ha, hb, hmod]

private lemma neg_one_pow_dot_add_left {s : ℕ} (x y z : Fin s → ZMod 2) :
    (-1 : ℝ) ^ (dotZMod2 (x + y) z) = (-1 : ℝ) ^ (dotZMod2 x z) * (-1 : ℝ) ^ (dotZMod2 y z) := by
  rw [← pow_add]
  apply neg_one_pow_mod_two
  push_cast
  rw [dotZMod2_cast_zmod, dotZMod2_cast_zmod, dotZMod2_cast_zmod, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma neg_one_pow_dot_add_right {s : ℕ} (x y z : Fin s → ZMod 2) :
    (-1 : ℝ) ^ (dotZMod2 x (y + z)) = (-1 : ℝ) ^ (dotZMod2 x y) * (-1 : ℝ) ^ (dotZMod2 x z) := by
  rw [← pow_add]
  apply neg_one_pow_mod_two
  push_cast
  rw [dotZMod2_cast_zmod, dotZMod2_cast_zmod, dotZMod2_cast_zmod, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma dotZMod2_comm {s : ℕ} (x y : Fin s → ZMod 2) : dotZMod2 x y = dotZMod2 y x := by
  unfold dotZMod2
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Walsh character orthogonality over `Fin s → ZMod 2`. -/
theorem wht_orthogonality {s : ℕ} (a : Fin s → ZMod 2) :
    ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) = if a = 0 then (2 : ℝ) ^ s else 0 := by
  split_ifs with ha
  · subst ha
    have h0 : ∀ ξ : Fin s → ZMod 2, dotZMod2 (0 : Fin s → ZMod 2) ξ = 0 := fun ξ => by
      simp [dotZMod2]
    simp_rw [h0, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · have hex : ∃ i0 : Fin s, a i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    rcases hex with ⟨i0, hi0⟩
    have ha1 : a i0 = 1 := by
      have hlt : (a i0).val < 2 := ZMod.val_lt (a i0)
      have hne : (a i0).val ≠ 0 := fun hv => hi0 (by
        rw [← ZMod.natCast_zmod_val (a i0), hv]; rfl)
      have hval1 : (a i0).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (a i0), hval1]
      rfl
    let e : (Fin s → ZMod 2) ≃ (Fin s → ZMod 2) := Equiv.addRight (Pi.single i0 1)
    have hdot_single : dotZMod2 a (Pi.single i0 (1 : ZMod 2)) = 1 := by
      unfold dotZMod2
      rw [Finset.sum_eq_single i0]
      · simp [ha1, ZMod.val_one]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hneg : ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) =
        - ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) := by
      calc ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ)
          = ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a (e ξ)) := by
              symm
              exact Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) * (-1 : ℝ) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              dsimp [e]
              rw [neg_one_pow_dot_add_right, hdot_single, pow_one]
        _ = - ∑ ξ : Fin s → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) := by
              rw [← Finset.sum_mul]
              ring
    linarith

/-- Exact WHT XOR-convolution theorem over `Fin r → ZMod 2`. -/
theorem wht_xor_conv {r : ℕ} (f g : (Fin r → ZMod 2) → ℝ) (a : Fin r → ZMod 2) :
    ∑ b : Fin r → ZMod 2, f (a + b) * g b =
      ((2 : ℝ) ^ r)⁻¹ * ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) * (wht f ξ * wht g ξ) := by
  have h1 : ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) * (wht f ξ * wht g ξ) =
      ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, f x * g b *
        ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 (a + x + b) ξ) := by
    calc ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 a ξ) * (wht f ξ * wht g ξ)
        = ∑ ξ : Fin r → ZMod 2, ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2,
            (f x * g b) * ((-1 : ℝ) ^ (dotZMod2 a ξ) * (-1 : ℝ) ^ (dotZMod2 x ξ) *
              (-1 : ℝ) ^ (dotZMod2 b ξ)) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            unfold wht
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
      _ = ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, ∑ ξ : Fin r → ZMod 2,
            f x * g b * (-1 : ℝ) ^ (dotZMod2 (a + x + b) ξ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [neg_one_pow_dot_add_left, neg_one_pow_dot_add_left]
      _ = ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, f x * g b *
            ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 (a + x + b) ξ) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.mul_sum]
  rw [h1]
  have h2 : ∑ x : Fin r → ZMod 2, ∑ b : Fin r → ZMod 2, f x * g b *
      ∑ ξ : Fin r → ZMod 2, (-1 : ℝ) ^ (dotZMod2 (a + x + b) ξ) =
      (2 : ℝ) ^ r * ∑ b : Fin r → ZMod 2, f (a + b) * g b := by
    simp_rw [wht_orthogonality]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have huniq : ∀ x : Fin r → ZMod 2, a + x + b = 0 ↔ x = a + b := by
      intro x
      have hchar : ∀ y : Fin r → ZMod 2, y + y = 0 := fun y => by
        ext i; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero (y i)
      constructor
      · intro h
        calc x = x + (a + b) + (a + b) := by rw [add_assoc, hchar, add_zero]
          _ = (a + x + b) + (a + b) := by congr 1; abel
          _ = a + b := by rw [h, zero_add]
      · intro h
        subst h
        calc a + (a + b) + b = (a + a) + (b + b) := by abel
          _ = 0 := by rw [hchar a, hchar b, add_zero]
    rw [Finset.sum_eq_single (a + b)]
    · simp only [(huniq (a + b)).mpr rfl, ↓reduceIte]
      ring
    · intro x _ hx
      have hne : a + x + b ≠ 0 := mt (huniq x).mp hx
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h2]
  have h2pow : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  field_simp [h2pow]

end StandaloneWalshHadamard
