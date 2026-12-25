module

public import Unconditional.Bernoulli
public import Unconditional.Defs
public import Unconditional.Normalization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
namespace Unconditional
open Real MeasureTheory Set Finset

/-! The real Fourier multiplier of the quartic kernel used for the smoothing
operators in §5. Its second moment is one, by inversion on the positive half-line.
The estimate in Lemma 6.1 follows with a fully explicit constant. -/

def φhat (x : ℝ) : ℝ := ∫ y, varphi 1 y * cos (2 * π * x * y)

private theorem half_integral {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x) :
    (∫ x, f x) = 2 * ∫ x in Ioi 0, f x := by
  have h := integral_comp_neg_Ioi 0 f
  simp_rw [neg_zero, he] at h
  rw [two_mul, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn, h]

theorem varphi_even (t x : ℝ) : varphi t (-x) = varphi t x := by
  unfold varphi
  rw [neg_div, Even.neg_pow (show Even 4 by decide)]


/-- The Fourier transform of the unscaled kernel is real by evenness. -/
theorem φhat_complex (x : ℝ) :
    (∫ y : ℝ, (varphi 1 y : ℂ) * Complex.exp (-↑(2 * π * x * y) * Complex.I)) =
      (φhat x : ℂ) := by
  let f := fun y : ℝ => (varphi 1 y : ℂ) * Complex.exp (-↑(2 * π * x * y) * Complex.I)
  have hi : Integrable f := by
    refine (integrable_varphi one_pos).mono' (by
      unfold f
      have h := continuous_varphi 1
      apply Continuous.aestronglyMeasurable
      fun_prop) (ae_of_all _ fun y => ?_)
    dsimp only [f]
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (varphi_nonneg one_pos _)]
  have he (y : ℝ) : ↑(varphi 1 y * cos (2 * π * x * y)) = (f y + f (-y)) / 2 := by
    simp only [f, varphi_even, mul_neg, Complex.ofReal_mul, Complex.ofReal_cos,
      Complex.ofReal_neg, neg_neg, Complex.cos]
    ring
  change (∫ y, f y) = _
  rw [φhat, ← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_div, integral_add hi hi.comp_neg, integral_neg_eq_self]
  ring

/-- The transform of the scaled kernel is the dilation of φhat. -/
theorem varphi_fourier {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, (varphi t y : ℂ) * Complex.exp (-↑(2 * π * x * y) * Complex.I)) =
      (φhat (t * x) : ℂ) := by
  let f := fun z : ℝ => (varphi 1 z : ℂ) * Complex.exp (-↑(2 * π * (t * x) * z) * Complex.I)
  have he (y : ℝ) :
      (varphi t y : ℂ) * Complex.exp (-↑(2 * π * x * y) * Complex.I) =
      (↑t : ℂ)⁻¹ * f (y / t) := by
    dsimp only [f]
    rw [show 2 * π * (t * x) * (y / t) = 2 * π * x * y by field_simp]
    simp only [varphi, div_one, inv_one, one_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_div f, abs_of_pos ht,
    Complex.real_smul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  exact φhat_complex (t * x)

theorem varphi_second_moment : (∫ x, x ^ 2 * varphi 1 x) = 1 := by
  have hinv : (∫ x in Ioi 0, x ^ 2 * varphi 1 x) = ∫ x in Ioi 0, varphi 1 x := by
    refine Eq.trans ?_ (integral_comp_rpow_Ioi (varphi 1) (by norm_num : (-1 : ℝ) ≠ 0))
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have hx' : 0 < x := hx
    simp only [varphi, smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_one,
      show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx'.le, Real.rpow_two, inv_one, div_one]
    field_simp
    ring

  have he : ∀ x : ℝ, (-x) ^ 2 * varphi 1 (-x) = x ^ 2 * varphi 1 x :=
    fun x => by rw [neg_sq, varphi_even]
  have hpos : (∫ x in Ioi 0, x ^ 2 * varphi 1 x) = 1 / 2 := by
    rw [hinv]
    have h := half_integral (integrable_varphi one_pos) (varphi_even 1)
    rw [integral_varphi one_pos] at h
    linarith
  have hneg : (∫ x in Iic 0, x ^ 2 * varphi 1 x) = 1 / 2 := by
    have h := integral_comp_neg_Ioi 0 (fun x : ℝ => x ^ 2 * varphi 1 x)
    simp only [neg_zero, he, hpos] at h
    exact h.symm
  have hi : IntegrableOn (fun x : ℝ => x ^ 2 * varphi 1 x) (Iic 0) :=
    Integrable.of_integral_ne_zero (by rw [hneg]; norm_num)
  have hj : IntegrableOn (fun x : ℝ => x ^ 2 * varphi 1 x) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hpos]; norm_num)
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi hj, hneg, hpos]
  norm_num


@[fun_prop] theorem continuous_φhat : Continuous φhat := by
  refine continuous_of_dominated
    (F := fun x y : ℝ => varphi 1 y * cos (2 * π * x * y))
    ?_ ?_ (integrable_varphi one_pos) ?_
  · intro x
    exact ((continuous_varphi 1).mul (by fun_prop)).aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun y => ?_
    rw [norm_mul, Real.norm_of_nonneg (varphi_nonneg one_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (varphi_nonneg one_pos _) (abs_cos_le_one _)
  · exact ae_of_all _ fun y => by fun_prop

@[fun_prop] theorem measurable_φhat : Measurable φhat :=
  continuous_φhat.measurable

theorem abs_φhat_le_one (x : ℝ) : |φhat x| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_varphi one_pos) ?_).trans_eq
    (integral_varphi one_pos))
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [abs_mul, abs_of_nonneg (varphi_nonneg one_pos _)]
  exact mul_le_of_le_one_right (varphi_nonneg one_pos _) (abs_cos_le_one _)

theorem one_sub_φhat_le (x : ℝ) : |1 - φhat x| ≤ (2 * π ^ 2) * x ^ 2 := by
  have hi : Integrable (fun y : ℝ => y ^ 2 * varphi 1 y) :=
    Integrable.of_integral_ne_zero (by rw [varphi_second_moment]; norm_num)
  have hc : Integrable (fun y => varphi 1 y * cos (2 * π * x * y)) := by
    refine (integrable_varphi one_pos).mono'
      ((continuous_varphi 1).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_mul, norm_of_nonneg (varphi_nonneg one_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (varphi_nonneg one_pos _) (abs_cos_le_one _)
  rw [abs_of_nonneg (sub_nonneg.mpr (le_of_abs_le (abs_φhat_le_one x)))]
  calc
    _ = ∫ y, varphi 1 y - varphi 1 y * cos (2 * π * x * y) := by
      rw [integral_sub (integrable_varphi one_pos) hc, integral_varphi one_pos, φhat]
    _ ≤ ∫ y, ((2 * π ^ 2) * x ^ 2) * (y ^ 2 * varphi 1 y) := by
      apply integral_mono ((integrable_varphi one_pos).sub hc) (hi.const_mul _)
      intro y
      simp only [Pi.sub_apply]
      have h := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := 2 * π * x * y))
        (varphi_nonneg one_pos y)
      linarith only [h]
    _ = _ := by rw [integral_const_mul, varphi_second_moment, mul_one]

/-- The Λ square estimate in §6 with the actual Fourier factors and
a uniform constant 2π². -/
theorem lambda_symbol_bound : ∃ A : ℝ, 0 < A ∧ ∀ {d : ℕ} (s : Finset (Fin d)) (t : ℝ),
    0 < t → t ≤ 1 → ∀ ξ : Point d,
    (∑ i ∈ s, ‖(1 - ∏ j ∈ s.erase i, φhat (t * ξ j)) *
      ((1 - Real.exp (-Real.pi * ξ i ^ 2)) *
        (∏ j ∈ s.erase i, Real.exp (-Real.pi * ξ j ^ 2)))‖ ^ 2) ≤ (A * t ^ 2) ^ 2 := by
  refine ⟨2 * π ^ 2, by positivity, ?_⟩
  intro d s t _ _ ξ
  have h := Bernoulli.lambda_square_le s ξ (fun j => φhat (t * ξ j))
    (B := (2 * π ^ 2) * t ^ 2) (fun _ _ => abs_φhat_le_one _) (by
      intro j _
      exact (one_sub_φhat_le (t * ξ j)).trans_eq (by ring))
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs, mul_comm]
  rfl

end Unconditional
