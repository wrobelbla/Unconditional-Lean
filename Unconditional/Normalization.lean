module

public import Unconditional.Kernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Normalization of the fourth-power kernel used in Section 5. -/

noncomputable section
namespace Unconditional
open Real MeasureTheory Set

private def quartic (x : ℝ) := (1 + x ^ 4)⁻¹
private def cauchyShift (b x : ℝ) := (1 + (√2 * x + b) ^ 2)⁻¹

private theorem split_quartic (x : ℝ) :
    quartic x + x ^ 2 * quartic x = cauchyShift 1 x + cauchyShift (-1) x := by
  have hr : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
  let a := 1 + (√2 * x + 1) ^ 2
  let b := 1 + (√2 * x + -1) ^ 2
  have ha : a = 2 * (1 + x ^ 2 + √2 * x) := by
    unfold a
    rw [add_sq, mul_pow, hr]
    ring
  have hb : b = 2 * (1 + x ^ 2 - √2 * x) := by
    unfold b
    rw [add_sq, mul_pow, hr]
    ring
  have hs : b + a = 4 * (1 + x ^ 2) := by rw [ha, hb]; ring
  have hp : a * b = 4 * (1 + x ^ 4) := by
    rw [ha, hb, mul_mul_mul_comm, ← sq_sub_sq, mul_pow, hr]
    ring
  change _ = a⁻¹ + b⁻¹
  rw [← one_div, ← one_div b,
    div_add_div 1 1 (by unfold a; positivity : a ≠ 0) (by unfold b; positivity : b ≠ 0),
    one_mul, mul_one, hs, hp, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  unfold quartic
  rw [div_eq_mul_inv, add_mul, one_mul]

private theorem cauchyShift_int (b : ℝ) : Integrable (cauchyShift b) :=
  (integrable_inv_one_add_sq.comp_add_right b).comp_mul_left' (by positivity)

private theorem cauchyShift_value (b : ℝ) : (∫ x, cauchyShift b x) = (√2)⁻¹ * π := by
  rw [show cauchyShift b = fun x => (1 + (√2 * x + b) ^ 2)⁻¹ from rfl,
    Measure.integral_comp_mul_left (fun x => (1 + (x + b) ^ 2)⁻¹) (√2),
    integral_add_right_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) b,
    integral_univ_inv_one_add_sq, abs_of_pos (by positivity), smul_eq_mul]

private theorem even_half {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x) :
    (∫ x, f x) = 2 * ∫ x in Ioi 0, f x := by
  have h := integral_comp_neg_Ioi 0 f
  simp_rw [neg_zero, he] at h
  rw [two_mul, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn, h]

private theorem quartic_value : (∫ x, quartic x) = (√2)⁻¹ * π := by
  have hi : Integrable (fun x => quartic x + x ^ 2 * quartic x) := by
    simp_rw [split_quartic]
    exact (cauchyShift_int _).add (cauchyShift_int _)
  have hf : Continuous quartic :=
    by unfold quartic; fun_prop (disch := intros; positivity)
  have hn (x : ℝ) : 0 ≤ quartic x := by unfold quartic; positivity
  have hi₀ : Integrable quartic := by
    refine hi.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hn _)]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hn _))
  have hi₂ : Integrable (fun x => x ^ 2 * quartic x) := by
    refine hi.mono' ((continuous_id.pow 2).mul hf).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn _))]
    exact le_add_of_nonneg_left (hn _)
  have hinv : (∫ x in Ioi 0, x ^ 2 * quartic x) = ∫ x in Ioi 0, quartic x := by
    refine Eq.trans ?_ (integral_comp_rpow_Ioi quartic (by norm_num : (-1 : ℝ) ≠ 0))
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have hx' : 0 < x := hx
    simp only [quartic, smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_one,
      show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx'.le, Real.rpow_two]
    field_simp
    ring
  have heq : (∫ x, x ^ 2 * quartic x) = ∫ x, quartic x := by
    rw [even_half hi₂ (by intro x; unfold quartic; ring),
      even_half hi₀ (by intro x; unfold quartic; ring),
      hinv]
  have h := integral_add hi₀ hi₂
  simp only [split_quartic, integral_add (cauchyShift_int 1) (cauchyShift_int (-1)),
    cauchyShift_value, heq] at h
  linarith

theorem integral_varphi {t : ℝ} (ht : 0 < t) : (∫ y, varphi t y) = 1 := by
  have he (y : ℝ) : varphi t y = (t⁻¹ * (√2 / π)) * quartic (y / t) := by
    unfold varphi quartic
    rw [div_mul_eq_div_div, div_eq_mul_inv (√2 / π), mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos ht, smul_eq_mul, quartic_value]
  field_simp

theorem integrable_varphi {t : ℝ} (ht : 0 < t) : Integrable (varphi t) :=
  Integrable.of_integral_ne_zero (by rw [integral_varphi ht]; exact one_ne_zero)

end Unconditional
