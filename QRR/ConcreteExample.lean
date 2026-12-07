import QRR.HalfDim
import QRR.BTN

/-!
# Concrete Non-Vacuous End-to-End Instantiation over `E / F_43`

This module constructs an explicit, kernel-checked 3-point factor-base decomposition witness on
the secp256k1 curve form `y^2 = x^3 + 7` over `ZMod 43` (where `43 ≡ 3 (mod 4)`, `43 ≡ 1 (mod 3)`,
and `43 ≡ 1 (mod 7)`), verifying:
- explicit strict ordering (`x = [2, 7, 12] < 2^4`), on-curve membership (`y = [12, 7, 12]`,
  `R = (32, 40)`),
- exact `43`-divisibility of the quadratic system `L3` at `c = [41, 29, 38]` with exact integer
  quotients `[-12, -31, 3, 150, -321]`,
- `(H1)` and `(H2)` via `coeff_equiv_m3`,
- exact curve group addition `(2, 12) + (7, 7) + (12, 12) = (32, 40)` in `E(ZMod 43)` via
  `sum_eq_target_of_H1_H2`, and
- exact agreement with the half-dimension single-scalar collapse (`b₀ = 38` recovers `a₁ = 29`,
  `a₀ = 41`, and `collapsedP = X^2 + 29 X + 41`).
-/

namespace QRR

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section ConcreteExample43

theorem example43_prime : Nat.Prime 43 := by norm_num

instance example43_fact_prime : Fact (Nat.Prime 43) := ⟨example43_prime⟩

instance example43_isElliptic : (secpCurve (ZMod 43)).IsElliptic :=
  secpCurve_zmod_isElliptic (by norm_num) (by norm_num)

def example43_x : Fin 3 → ℕ := ![2, 7, 12]
def example43_y : Fin 3 → ZMod 43 := ![12, 7, 12]
def example43_xR : ZMod 43 := 32
def example43_yR : ZMod 43 := 40
def example43_c : Fin 3 → ℕ := ![41, 29, 38]
def example43_tp : TargetPowers 43 := TargetPowers.ofPoint 43 32 40

theorem example43_strictOrdered : StrictOrdered 4 example43_x := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [example43_x]
  · fin_cases i <;> fin_cases j <;> simp_all [example43_x]

theorem example43_onCurve :
    ∀ i : Fin 3, (secpCurve (ZMod 43)).Equation (example43_x i : ZMod 43) (example43_y i) := by
  intro i
  rw [secpCurve_equation_iff]
  fin_cases i <;> decide

theorem example43_target_onCurve :
    (secpCurve (ZMod 43)).Equation example43_xR example43_yR := by
  rw [secpCurve_equation_iff]
  decide

theorem example43_L3_values :
    (fun k : Fin 5 => L3 (fun i => (example43_x i : ℤ))
      (fun i => (example43_c i : ℤ)) example43_tp k) =
      ![-12 * 43, -31 * 43, 3 * 43, 150 * 43, -321 * 43] := by
  ext k
  fin_cases k <;>
    simp [L3, esym3_1, esym3_2, esym3_3, example43_x, example43_c, example43_tp, TargetPowers.ofPoint]

theorem example43_L3_dvd :
    ∀ k : Fin 5,
      (43 : ℤ) ∣ L3 (fun i => (example43_x i : ℤ)) (fun i => (example43_c i : ℤ)) example43_tp k := by
  intro k
  rw [congrFun example43_L3_values k]
  fin_cases k <;> simp

theorem example43_H1_H2 :
    let ab := abOfC_3 (fun i : Fin 3 => (example43_c i : ZMod 43))
    H1 (P_poly ab.1) (Q_poly (d := 2) ab.2) example43_xR example43_yR ∧
    H2 (P_poly ab.1) (Q_poly (d := 2) ab.2) example43_xR
      (fun i : Fin 3 => (example43_x i : ZMod 43)) := by
  have heq := (coeff_equiv_m3 (fun i => (example43_x i : ℤ))
    (fun i => (example43_c i : ℤ)) example43_tp
    (TargetPowers.ofPoint_valid 43 32 40)).mpr example43_L3_dvd
  simpa only [example43_tp, TargetPowers.ofPoint, Int.cast_natCast, Int.cast_ofNat,
    example43_xR, example43_yR] using heq

private lemma example43_x_inj :
    Function.Injective (fun i : Fin 3 => (example43_x i : ZMod 43)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example43_x] <;> revert hij <;> decide

private lemma example43_xR_ne :
    ∀ i : Fin 3, example43_xR ≠ (example43_x i : ZMod 43) := by
  intro i
  fin_cases i <;> simp [example43_xR, example43_x] <;> decide

theorem example43_sum_eq_R :
    (∑ i : Fin 3, Point.mk (example43_onCurve i)) = Point.mk example43_target_onCurve := by
  obtain ⟨hH1, hH2⟩ := example43_H1_H2
  have hsum := @sum_eq_target_of_H1_H2 (ZMod 43) _ _ _ 2 (by norm_num)
    (P_poly (abOfC_3 (fun i : Fin 3 => (example43_c i : ZMod 43))).1)
    (Q_poly (d := 2) (abOfC_3 (fun i : Fin 3 => (example43_c i : ZMod 43))).2)
    (P_poly_monic _) (P_poly_natDegree _) (Q_poly_degree_le (by norm_num) _)
    example43_xR example43_yR example43_target_onCurve
    (fun i : Fin (2 * 2 - 1) => (example43_x i : ZMod 43))
    example43_x_inj example43_xR_ne hH1 hH2
  have hy_eq : ∀ i : Fin 3,
      example43_y i =
        -(P_poly (abOfC_3 (fun i : Fin 3 => (example43_c i : ZMod 43))).1).eval
          (example43_x i : ZMod 43) /
        (Q_poly (d := 2) (abOfC_3 (fun i : Fin 3 => (example43_c i : ZMod 43))).2).eval
          (example43_x i : ZMod 43) := by
    intro i
    have hQne : (Q_poly (d := 2) (abOfC_3 (fun i : Fin 3 => (example43_c i : ZMod 43))).2).eval
        (example43_x i : ZMod 43) ≠ 0 := by
      rw [Q_poly_3]
      simp [example43_c]
      decide
    rw [eq_div_iff hQne, P_poly_3, Q_poly_3]
    fin_cases i <;>
      simp [example43_x, example43_y, example43_c, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      decide
  have hpts : ∀ i : Fin 3,
      Point.mk (example43_onCurve i) =
        Point.mk (onCurve_of_H2 example43_x_inj example43_xR_ne hH2 i) := by
    intro i
    congr 1
    exact hy_eq i
  simp_rw [hpts]
  exact hsum

theorem example43_half_dim_matches :
    m3_a1 example43_xR (fun i => (example43_x i : ZMod 43)) 38 = 29 ∧
    m3_a0 example43_xR example43_yR (fun i => (example43_x i : ZMod 43)) 38 = 41 ∧
    collapsedP (d := 2) example43_xR (fun i => (example43_x i : ZMod 43)) ![38] =
      P_poly (abOfC_3 (fun i => (example43_c i : ZMod 43))).1 := by
  have ha1 : m3_a1 example43_xR (fun i => (example43_x i : ZMod 43)) 38 = 29 := by
    unfold m3_a1 esym3_1
    rw [div_eq_iff (by decide : (2 : ZMod 43) ≠ 0)]
    simp [example43_xR, example43_x]
    decide
  have ha0 : m3_a0 example43_xR example43_yR (fun i => (example43_x i : ZMod 43)) 38 = 41 := by
    unfold m3_a0
    rw [ha1]
    simp [example43_xR, example43_yR]
    decide
  refine ⟨ha1, ha0, ?_⟩
  let ab := abOfC_3 (fun i : Fin 3 => (example43_c i : ZMod 43))
  have hb_eq : ab.2 = ![38] := by
    ext i
    fin_cases i
    simp [ab, abOfC_3, example43_c]
  have hH2 : H2 (P_poly ab.1) (Q_poly (d := 2) ![38]) example43_xR
      (fun i => (example43_x i : ZMod 43)) := by
    have hH2_raw : H2 (P_poly ab.1) (Q_poly (d := 2) ab.2) example43_xR
        (fun i => (example43_x i : ZMod 43)) := example43_H1_H2.2
    rwa [hb_eq] at hH2_raw
  have hP_top : ∀ m, 2 ≤ m →
      ((P_poly ab.1) ^ 2 -
        collapsedTarget (d := 2) example43_xR (fun i => (example43_x i : ZMod 43))
          (![38] : Fin 1 → ZMod 43)).coeff m = 0 := by
    have hdiff : (P_poly ab.1) ^ 2 -
        collapsedTarget (d := 2) example43_xR (fun i => (example43_x i : ZMod 43))
          (![38] : Fin 1 → ZMod 43) = 0 := by
      unfold collapsedTarget
      have hF : (P_poly ab.1) ^ 2 - (Q_poly (d := 2) ![38]) ^ 2 * (X ^ 3 + C 7) =
          targetPoly example43_xR (fun i => (example43_x i : ZMod 43)) := hH2
      calc
        (P_poly ab.1) ^ 2 - (targetPoly example43_xR (fun i => (example43_x i : ZMod 43)) +
            (Q_poly (d := 2) ![38]) ^ 2 * (X ^ 3 + C 7))
          = ((P_poly ab.1) ^ 2 - (Q_poly (d := 2) ![38]) ^ 2 * (X ^ 3 + C 7)) -
              targetPoly example43_xR (fun i => (example43_x i : ZMod 43)) := by ring
        _ = 0 := sub_eq_zero.mpr hF
    intro m _
    simp [hdiff]
  have h2 : (2 : ZMod 43) ≠ 0 := by decide
  have hH_mon := collapsedTarget_monic (d := 2) (by norm_num) example43_xR
    (fun i => (example43_x i : ZMod 43)) (![38] : Fin 1 → ZMod 43)
  have hH_deg := collapsedTarget_natDegree (d := 2) (by norm_num) example43_xR
    (fun i => (example43_x i : ZMod 43)) (![38] : Fin 1 → ZMod 43)
  exact approxSqrt_unique h2
    (approxSqrt_monic h2 hH_mon hH_deg) (approxSqrt_natDegree h2 hH_mon hH_deg)
    (P_poly_monic ab.1) (P_poly_natDegree ab.1)
    (approxSqrt_sq_sub_coeff_ge h2 hH_mon hH_deg) hP_top

end ConcreteExample43

end QRR
