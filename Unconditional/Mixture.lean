module

public import Unconditional.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! The transfer in §1. The probability on levels absorbs the volume of each
superlevel set. Tonelli and the probability-space inclusion Lᵖ ⊆ L¹ yield
the same constant. No regularity is inferred from taking an uncountable supremum. -/

noncomputable section
namespace Unconditional
open MeasureTheory
open scoped ENNReal

theorem norm_pow_eq {X E : Type*} [MeasurableSpace X] [TopologicalSpace E] [ENorm E]
    {p : ℝ} (hp : 0 < p) {μ : Measure X} {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, one_div,
    ENNReal.rpow_inv_rpow hp.ne']

/-- A pointwise majorant by a probability mixture preserves a uniform Lᵖ bound. -/
theorem mixture_bound {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} [SFinite μ] {ν : Measure S} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) (g : X → ℝ≥0∞) (F : X → S → ℝ≥0∞) (B : ℝ≥0∞)
    (hg : AEStronglyMeasurable g μ)
    (hm : Measurable (Function.uncurry F))
    (hdom : ∀ᵐ x ∂μ, g x ≤ ∫⁻ s, F x s ∂ν)
    (hbound : ∀ᵐ s ∂ν, eLpNorm (fun x => F x s) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [norm_pow_eq hp0 hg]
  have hpow : Measurable (Function.uncurry (fun x s => F x s ^ p)) :=
    hm.pow_const p
  calc
    _ ≤ ∫⁻ x, ∫⁻ s, F x s ^ p ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hdom] with x hx
      have hx' : Measurable (F x) := hm.comp (measurable_const.prodMk measurable_id)
      have hh := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := F x)
        (ENNReal.one_le_ofReal.mpr hp)
      rw [eLpNorm_one_eq_lintegral_eNorm hx'.aestronglyMeasurable] at hh
      simp only [eNorm_eq_self] at hh ⊢
      have key := ENNReal.rpow_le_rpow (hx.trans hh) hp0.le
      rw [norm_pow_eq hp0 hx'.aestronglyMeasurable] at key
      simpa only [eNorm_eq_self] using key
    _ = ∫⁻ s, ∫⁻ x, F x s ^ p ∂μ ∂ν := lintegral_lintegral_swap hpow.aemeasurable
    _ ≤ ∫⁻ _ : S, B ^ p ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with s hs
      have key := ENNReal.rpow_le_rpow hs hp0.le
      have hxs : Measurable (fun x => F x s) := hm.comp (measurable_id.prodMk measurable_const)
      rw [norm_pow_eq hp0 hxs.aestronglyMeasurable] at key
      simpa only [eNorm_eq_self] using key
    _ = _ := by simp

variable {d : ℕ}

/-- Layer-cake transfer. The decomposition of the averages and the
measurability conditions are explicit. The parameter space can for example be
the interval of positive levels with probability density |G(s)|. -/
theorem strongBound_of_mixture {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure (Point d)}
    {p C : ℝ} (hp : 1 ≤ p) (G : S → Body d)
    (hG : ∀ s, StrongBound p C (G s).uniform)
    (hrep : ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
      AEStronglyMeasurable (maximal μ f) volume ∧
      Measurable (fun z : Point d × S => maximal (G z.2).uniform f z.1) ∧
      ∀ᵐ x ∂volume, ∀ t : ℝ, 0 < t →
        avg μ f t x = ∫ s, avg (G s).uniform f t x ∂ν) :
    StrongBound p C μ := by
  intro f hf
  obtain ⟨hmeas, hjoint, havg⟩ := hrep f hf
  refine ⟨hmeas, mixture_bound (ν := ν) hp _ (fun x s => maximal (G s).uniform f x)
    _ hmeas hjoint ?_ (Filter.Eventually.of_forall fun s => (hG s f hf).2)⟩
  filter_upwards [havg] with x hx
  refine iSup_le fun t => iSup_le fun ht => ?_
  rw [hx t ht]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  exact lintegral_mono fun s => avg_le_maximal (G s).uniform f ht x

end Unconditional
