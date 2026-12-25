module

public import Unconditional.Affine
public import Unconditional.Mixture
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-!
# Passing from a smaller exponent to a larger one

The pointwise estimate uses the probability-space inclusion Lʳ ⊆ L¹ for
`r = p/q`. Raising the norm inequality to the power `p` avoids a separate
continuity or measurability claim about uncountable suprema.
-/

namespace Unconditional
open MeasureTheory Filter
open scoped ENNReal

/-- Jensen's inequality for one average. The zero convention for a
non-integrable input does not affect the upper bound. -/
theorem avg_power_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℝ} (hr : 1 ≤ r) (f : Ω → ℂ)
    (hi : Integrable (fun y => ((‖f y‖ ^ r : ℝ) : ℂ)) μ) :
    ‖∫ y, f y ∂μ‖ₑ ^ r ≤ ‖∫ y, ((‖f y‖ ^ r : ℝ) : ℂ) ∂μ‖ₑ := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  by_cases hf : Integrable f μ
  · have hi' : Integrable (fun y => ‖f y‖ ^ r) μ := hi.re
    have hn : 0 ≤ᵐ[μ] (fun y => ‖f y‖ ^ r) :=
      Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hmono := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f)
      (ENNReal.one_le_ofReal.mpr hr)
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] at hmono
    have h := ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm f).trans hmono) hr'.le
    rw [norm_pow_eq hr' hf.aestronglyMeasurable] at h
    refine h.trans_eq ?_
    rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg_of_ae hn), ofReal_integral_eq_lintegral_ofReal hi' hn]
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'.le, ofReal_norm]
  · rw [integral_undef hf, eNorm_zero, ENNReal.zero_rpow_of_pos hr']
    exact bot_le

/-- Transfer to `g = |f|^r`, with the same sup over all positive real scales. -/
theorem maximal_power_le {d : ℕ} (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 1 ≤ r) (f : Point d → ℂ) (x : Point d)
    (hi : ∀ t : ℝ, 0 < t →
      Integrable (fun y => ((‖f (x - t • y)‖ ^ r : ℝ) : ℂ)) μ) :
    maximal μ f x ^ r ≤ maximal μ (fun z => ((‖f z‖ ^ r : ℝ) : ℂ)) x := by
  have hr' := zero_lt_one.trans_le hr
  apply (ENNReal.le_rpow_inv_iff hr').mp
  refine iSup_le fun t => iSup_le fun ht => (ENNReal.le_rpow_inv_iff hr').mpr ?_
  exact (avg_power_le hr (fun y => f (x - t • y)) (hi t ht)).trans
    (avg_le_maximal μ (fun z => ((‖f z‖ ^ r : ℝ) : ℂ)) ht x)

/-- Passing from `L^q` to `L^p` for `q ≤ p` preserves every constant at
least one. The measurability and integrability conditions are separate
because `μ` may be singular and the radii form an uncountable set. -/
theorem strongBound_mono {d : ℕ} (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    {q p C : ℝ} (hq : 1 < q) (hqp : q ≤ p) (hC : 1 ≤ C) (h : StrongBound q C μ)
    (hm : ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
      AEStronglyMeasurable (maximal μ f) volume)
    (hi : ∀ g : Point d → ℂ, MemLp g (ENNReal.ofReal q) volume →
      ∀ᵐ x ∂volume, ∀ t : ℝ, 0 < t → Integrable (fun y => g (x - t • y)) μ) :
    StrongBound p C μ := by
  intro f hf
  let r := p / q
  have hq' := zero_lt_one.trans hq
  have hp := hq'.trans_le hqp
  have hr : 1 ≤ r := (one_le_div hq').mpr hqp
  have hr' := zero_lt_one.trans_le hr
  have hrq : r * q = p := div_mul_cancel₀ _ hq'.ne'
  let g : Point d → ℂ := fun z => ((‖f z‖ ^ r : ℝ) : ℂ)
  have he : eLpNorm (fun z => ‖f z‖ ^ r) (ENNReal.ofReal q) volume =
      eLpNorm f (ENNReal.ofReal p) volume ^ r := by
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable hr', ← ENNReal.ofReal_mul hq'.le, mul_comm q r, hrq]
  have hg₀ : MemLp (fun z => ‖f z‖ ^ r) (ENNReal.ofReal q) volume := by
    rw [memLp_iff]
    rw [he]
    exact ENNReal.rpow_lt_top_of_nonneg hr'.le hf.eLpNorm_lt_top.ne
  have hg : MemLp g (ENNReal.ofReal q) volume := hg₀.ofReal
  have hge : eLpNorm g (ENNReal.ofReal q) volume =
      eLpNorm f (ENNReal.ofReal p) volume ^ r := by
    refine Eq.trans (eLpNorm_congr_eNorm_ae hg.aestronglyMeasurable hg₀.aestronglyMeasurable ?_) he
    exact Eventually.of_forall fun z => by
      simp only [g, ← ofReal_norm, Complex.norm_real]
  refine ⟨hm f hf, (ENNReal.rpow_le_rpow_iff hp).mp ?_⟩
  have hb := ENNReal.rpow_le_rpow (h g hg).2 hq'.le
  rw [hge, ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ← ENNReal.rpow_mul, hrq] at hb
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right
    (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hC) hqp) bot_le))
  rw [norm_pow_eq hp (hm f hf), norm_pow_eq hq' (h g hg).1]
  apply lintegral_mono_ae
  filter_upwards [hi g hg] with x hx
  have hx' := ENNReal.rpow_le_rpow (maximal_power_le μ hr f x hx) hq'.le
  rw [← ENNReal.rpow_mul, hrq] at hx'
  simpa only [eNorm_eq_self] using hx'

/-- For normalized volume on a convex body, integrability of the averages
holds simultaneously at all positive radii and centres. -/
theorem strongBound_mono_body {d : ℕ} (G : Body d) {q p C : ℝ}
    (hq : 1 < q) (hqp : q ≤ p) (hC : 1 ≤ C) (h : StrongBound q C G.uniform)
    (hm : ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
      AEStronglyMeasurable (maximal G.uniform f) volume) :
    StrongBound p C G.uniform := by
  apply strongBound_mono G.uniform hq hqp hC h hm
  intro g hg
  refine Eventually.of_forall fun x t ht => ?_
  have hmem : MemLp (fun y => g (x - t • y)) (ENNReal.ofReal q) G.uniform :=
    ((affine_memLp hg x ht.ne').restrict G.carrier).smul_measure
      (ENNReal.inv_ne_top.mpr G.volume_pos.ne')
  exact hmem.integrable (ENNReal.one_le_ofReal.mpr hq.le)


/-- The subcritical range suffices for Theorem 1.1. The constant may be
enlarged to be at least one, prior to choosing any body or dimension. -/
theorem bodyTheorem_of_below_two
    (hm : ∀ (d : ℕ), 0 < d → ∀ G : Body d, ∀ p : ℝ, 1 < p →
      ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
        AEStronglyMeasurable (maximal G.uniform f) volume)
    (h : ∀ p : ℝ, 1 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 0 < d → ∀ G : Body d, StrongBound p C G.uniform) : BodyTheorem := by
  intro p hp
  rcases lt_or_ge p 2 with hp₂ | hp₂
  · exact h p hp hp₂
  obtain ⟨C, _, hC⟩ := h (3 / 2) (by norm_num) (by norm_num)
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro d hd G
  apply strongBound_mono_body G (q := 3 / 2) (by norm_num) (by linarith)
    (le_max_right C 1) _ (hm d hd G p hp)
  intro f hf
  obtain ⟨hmeas, hbound⟩ := hC d hd G f hf
  exact ⟨hmeas, hbound.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_max_left C 1)) bot_le)⟩

end Unconditional
