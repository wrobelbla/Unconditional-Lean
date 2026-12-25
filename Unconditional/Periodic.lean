module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open Real MeasureTheory

namespace Unconditional

/-- The absolute cosine has integral 2 over every interval of length π. -/
theorem abs_cos_period_integral (a : ℝ) :
    (∫ x in a..a + π, |cos x|) = 2 := by
  have hp : Function.Periodic (fun x => |cos x|) π := by
    intro x
    simp [Real.cos_add_pi]
  rw [hp.intervalIntegral_add_eq a (-(π / 2)), show -(π / 2) + π = π / 2 by ring]
  calc
    _ = ∫ x in -(π / 2)..π / 2, cos x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)
    _ = 2 := by rw [integral_cos, sin_neg, sin_pi_div_two]; norm_num

/-- Pointwise-in-the-section integral estimate used in Proposition 3.3.
Cover the rescaled interval by ceil(4 λ s) periods. -/
theorem periodic_cos_bound {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    (∫ x in -s..s, |cos (2 * π * l * x)|) ≤ 4 / π * (s + l⁻¹) := by
  let c := 2 * π * l
  let n : ℤ := ⌈4 * l * s⌉
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : 4 * l * s ≤ (n : ℝ) := Int.le_ceil _
  have hn' : (n : ℝ) ≤ 4 * l * s + 1 := (Int.ceil_lt_add_one _).le
  have hp : Function.Periodic (fun x => |cos x|) π := by
    intro x
    simp [Real.cos_add_pi]
  have hi : ∀ a b, IntervalIntegrable (fun x => |cos x|) volume a b :=
    fun a b => Real.continuous_cos.abs.intervalIntegrable a b
  have hab : c * -s ≤ c * s := mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hbd : c * s ≤ c * -s + n • π := by
    rw [zsmul_eq_mul]
    dsimp [c]
    linarith [mul_le_mul_of_nonneg_right hn Real.pi_pos.le]
  change (∫ x in -s..s, |cos (c * x)|) ≤ _
  rw [intervalIntegral.integral_comp_mul_left (fun x => |cos x|) hc.ne', smul_eq_mul]
  calc
    _ ≤ c⁻¹ * ∫ x in c * -s..c * -s + n • π, |cos x| := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      exact intervalIntegral.integral_mono_interval le_rfl hab hbd
        (ae_of_all _ fun x => abs_nonneg _) (hi _ _)
    _ = c⁻¹ * ((n : ℝ) * 2) := by
      rw [hp.intervalIntegral_add_zsmul_eq n _ hi, abs_cos_period_integral, zsmul_eq_mul]
    _ ≤ c⁻¹ * ((4 * l * s + 1) * 2) := by gcongr
    _ ≤ _ := by
      dsimp [c]
      field_simp [Real.pi_pos]
      linarith


/-- The domination on each centred interval, in a form that can be iterated
over coordinates without introducing lower-dimensional Lebesgue measures. -/
theorem periodic_cos_indicator_bound {l s : ℝ} (hl : l ≠ 0) (hs : 0 ≤ s) :
    (∫ x in Set.Icc (-s) s, |cos (2 * π * l * x)|) ≤
      ∫ x in Set.Icc (-s) s, (2 / π + if |x| ≤ |l|⁻¹ then (1 : ℝ) else 0) := by
  let r := |l|⁻¹
  have hr : 0 < r := inv_pos.mpr (abs_pos.mpr hl)
  have he (x : ℝ) : (if |x| ≤ |l|⁻¹ then (1 : ℝ) else 0) =
      (Set.Icc (-r) r).indicator (fun _ => (1 : ℝ)) x := by
    simp [Set.indicator, Set.mem_Icc, abs_le, r]
  simp_rw [he]
  have hi (a : ℝ) : IntegrableOn (fun _ => a) (Set.Icc (-s) s) volume :=
    continuous_const.integrableOn_Icc
  rw [integral_add (hi (2 / π)) ((hi 1).indicator measurableSet_Icc),
    setIntegral_const, setIntegral_indicator measurableSet_Icc, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith : -s ≤ s)]
  rcases le_total s r with h | h
  · rw [Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc (neg_le_neg h) h)]
    refine le_add_of_nonneg_of_le (mul_nonneg (by linarith) (by positivity)) ?_
    have hf : Continuous (fun x : ℝ => |cos (2 * π * l * x)|) := by fun_prop
    exact integral_mono hf.integrableOn_Icc (hi 1) (fun _ => Real.abs_cos_le_one _)
  · rw [Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc (neg_le_neg h) h),
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : -r ≤ r)]
    have heq (x : ℝ) : |cos (2 * π * l * x)| = |cos (2 * π * |l| * x)| := by
      rcases le_total 0 l with hp | hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn, mul_neg, neg_mul, cos_neg]
    simp_rw [heq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -s ≤ s)]
    apply (periodic_cos_bound (abs_pos.mpr hl) hs).trans
    change 4 / π * (s + r) ≤ _
    have hp : 4 / π ≤ 2 := (div_le_iff₀ pi_pos).mpr (by linarith [Real.pi_gt_three])
    calc
      _ = (s - -s) * (2 / π) + 4 / π * r := by ring
      _ ≤ (s - -s) * (2 / π) + 2 * r :=
        add_le_add_right (mul_le_mul_of_nonneg_right hp hr.le) _
      _ = _ := by ring

end Unconditional
