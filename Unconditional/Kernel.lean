module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One-dimensional kernel comparison in Lemma 5.3

Integrating over an interval of length `min g t` at either endpoint gives
the desired bound with the explicit constant 9.
-/

noncomputable section
namespace Unconditional
open Real MeasureTheory Set

/-- The kernel in Section 5 with the scale and prefactor of the paper. -/
def varphi (t y : ℝ) : ℝ := t⁻¹ * (√2 / (π * (1 + (y / t) ^ 4)))

theorem varphi_nonneg {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 ≤ varphi t y := by
  unfold varphi
  positivity

theorem continuous_varphi (t : ℝ) : Continuous (varphi t) := by
  unfold varphi
  fun_prop (disch := intros; positivity)

private theorem fourth_power_shift (x z : ℝ) (hz : |z| ≤ 1) :
    1 + (x + z) ^ 4 ≤ 9 * (1 + x ^ 4) := by
  have h : (x + z) ^ 2 ≤ 2 * (x ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (x - z)]
  have h1 := pow_le_pow_left₀ (sq_nonneg _) h 2
  have h2 : z ^ 4 ≤ 1 := by
    simpa only [one_pow, ← abs_pow, abs_of_nonneg (show 0 ≤ z ^ 4 by positivity)] using
      pow_le_pow_left₀ (abs_nonneg z) hz 4
  linarith only [h1, h2, sq_nonneg (x ^ 2 - z ^ 2), show 0 ≤ x ^ 4 by positivity]

theorem varphi_shift {t v : ℝ} (ht : 0 < t) (hv : |v| ≤ t) (u : ℝ) :
    varphi t u ≤ 9 * varphi t (u + v) := by
  have h := fourth_power_shift (u / t) (v / t) (by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul]
    exact hv)
  rw [← add_div] at h
  unfold varphi
  rw [mul_left_comm 9, ← mul_div_assoc 9]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ √2 * π by positivity) using 1 <;> ring

/-- Section 5, kernel estimate with a positive integral over the full section. -/
theorem endpoint_kernel {g t ε : ℝ} (hg : 0 ≤ g) (ht : 0 < t)
    (he : ε = -1 ∨ ε = 1) (y : ℝ) :
    varphi t (y + ε * g) * min g t ≤ 9 * ∫ s in Icc (-g) g, varphi t (y - s) := by
  let l := min g t
  have hl : 0 ≤ l := le_min hg ht.le
  have hlg : l ≤ g := min_le_left _ _
  have hlt : l ≤ t := min_le_right _ _
  obtain ⟨a, ha, hb, hv⟩ : ∃ a : ℝ, -g ≤ a ∧ a + l ≤ g ∧
      ∀ s ∈ Icc a (a + l), |-(ε * g) - s| ≤ t := by
    rcases he with rfl | rfl
    · refine ⟨g - l, by linarith, by linarith, ?_⟩
      rintro s ⟨hs, hs'⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine ⟨-g, le_rfl, by linarith, ?_⟩
      rintro s ⟨hs, hs'⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : Icc a (a + l) ⊆ Icc (-g) g := Icc_subset_Icc ha hb
  have hcont : Continuous (fun s => varphi t (y - s)) :=
    (continuous_varphi t).comp (continuous_const.sub continuous_id)
  have hi : IntegrableOn (fun s => varphi t (y - s)) (Icc (-g) g) volume :=
    hcont.integrableOn_Icc
  calc
    _ = ∫ _s in Icc a (a + l), varphi t (y + ε * g) := by
      rw [setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left hl,
        smul_eq_mul, mul_comm]
    _ ≤ ∫ s in Icc a (a + l), 9 * varphi t (y - s) := by
      refine setIntegral_mono_on continuous_const.integrableOn_Icc
        ((hi.mono_set hsub).const_mul _) measurableSet_Icc ?_
      intro s hs
      have h := varphi_shift ht (hv s hs) (y + ε * g)
      rwa [show y + ε * g + (-(ε * g) - s) = y - s by ring] at h
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hi (ae_of_all _ fun s => varphi_nonneg ht _)
          (ae_of_all _ fun _ => @hsub _)) (by norm_num)

theorem weighted_endpoint_kernel {g t ε : ℝ} (hg : 0 ≤ g) (ht : 0 < t)
    (ht' : t ≤ 1) (he : ε = -1 ∨ ε = 1) (y : ℝ) :
    varphi t (y + ε * g) * min g 1 ≤ (9 / t) * ∫ s in Icc (-g) g, varphi t (y - s) := by
  have hw : min g 1 * t ≤ min g t :=
    le_min ((mul_le_of_le_one_right (le_min hg zero_le_one) ht').trans (min_le_left _ _))
      (mul_le_of_le_one_left ht.le (min_le_right _ _))
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hw (varphi_nonneg ht _)).trans (endpoint_kernel hg ht he y)

/-- Apply the kernel comparison to a nonnegative function of the selected
coordinate. Translation gives the integral at the selected endpoint. -/
theorem integral_endpoint_kernel {g t ε : ℝ} (hg : 0 ≤ g) (ht : 0 < t)
    (ht' : t ≤ 1) (he : ε = -1 ∨ ε = 1) (F : ℝ → ℝ) (hF : ∀ y, 0 ≤ F y)
    (hi : Integrable (fun y => F y * ∫ s in Icc (-g) g, varphi t (y - s))) :
    (∫ y, F (y - ε * g) * varphi t y * min g 1) ≤
      (9 / t) * ∫ y, F y * ∫ s in Icc (-g) g, varphi t (y - s) := by
  rw [← integral_add_right_eq_self (fun y => F (y - ε * g) * varphi t y * min g 1) (ε * g),
    ← integral_const_mul]
  apply integral_mono_of_nonneg _ (hi.const_mul _)
  · refine ae_of_all _ fun y => ?_
    simp only [add_sub_cancel_right]
    rw [mul_assoc, mul_left_comm (9 / t)]
    exact mul_le_mul_of_nonneg_left (weighted_endpoint_kernel hg ht ht' he y) (hF _)
  · exact ae_of_all _ fun _ =>
      mul_nonneg (mul_nonneg (hF _) (varphi_nonneg ht _)) (le_min hg zero_le_one)

/-- Tonelli's rearrangement in the nonnegative setting can be expressed
using Bochner integrals when both product integrals are finite. -/
theorem integral_endpoint_fubini {g t ε : ℝ} (hg : 0 ≤ g) (ht : 0 < t)
    (ht' : t ≤ 1) (he : ε = -1 ∨ ε = 1) (F : ℝ → ℝ) (hF : ∀ y, 0 ≤ F y)
    (hi : Integrable (fun p : ℝ × ℝ => F p.1 * varphi t (p.1 - p.2))
      (volume.prod (volume.restrict (Icc (-g) g))))
    (hj : Integrable (fun p : ℝ × ℝ => varphi t p.1 * F (p.1 + p.2))
      (volume.prod (volume.restrict (Icc (-g) g)))) :
    (∫ y, F (y - ε * g) * varphi t y * min g 1) ≤
      (9 / t) * ∫ y, varphi t y * ∫ s in Icc (-g) g, F (y + s) := by
  have h₁ : Integrable (fun y => F y * ∫ s in Icc (-g) g, varphi t (y - s)) := by
    simp_rw [← integral_const_mul]
    exact hi.integral_prod_left
  refine (integral_endpoint_kernel hg ht ht' he F hF h₁).trans_eq ?_
  congr 1
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  conv_rhs => rw [integral_integral_swap hj]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun y => F y * varphi t (y - s)) s]
  simp_rw [add_sub_cancel_right, mul_comm (varphi t _)]

end Unconditional
