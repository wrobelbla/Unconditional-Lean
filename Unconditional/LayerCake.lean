module

public import Unconditional.Affine
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace Unconditional
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {d : ℕ}

def densityLaw (ρ : Point d → ℝ) : Measure (Point d) :=
  volume.withDensity (fun y => ENNReal.ofReal (ρ y))

def levelLaw (ρ : Point d → ℝ) (M : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 M)).withDensity (fun s => volume {y | s ≤ ρ y})

private theorem level_length {r M : ℝ} (hr : r ≤ M) :
    (volume.restrict (Set.Ioo (0 : ℝ) M)) (Set.Iic r) = ENNReal.ofReal r := by
  have he : Set.Iic r ∩ Set.Ioc (0 : ℝ) M = Set.Ioc 0 r := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hr⟩⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_apply measurableSet_Iic,
    he, Real.volume_Ioc, sub_zero]

/-- Tonelli identifies the total mass of the volume-weighted law of the levels. -/
theorem levelLaw_probability {ρ : Point d → ℝ} {M : ℝ} [IsProbabilityMeasure (densityLaw ρ)]
    (hm : Measurable ρ) (hr : ∀ y, ρ y ∈ Set.Icc (0 : ℝ) M) :
    IsProbabilityMeasure (levelLaw ρ M) := by
  let ν := volume.restrict (Set.Ioo (0 : ℝ) M)
  let f := fun (s : ℝ) (y : Point d) => if s ≤ ρ y then (1 : ℝ≥0∞) else 0
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (p := fun z : ℝ × Point d => z.1 ≤ ρ z.2)
      (measurableSet_le measurable_fst (hm.comp measurable_snd))
      measurable_const measurable_const
  have h₁ (s : ℝ) : ∫⁻ y, f s y ∂volume = volume {y | s ≤ ρ y} := by
    exact lintegral_indicator_one (μ := volume)
      (measurableSet_le (measurable_const (a := s)) hm)
  have h₂ (y : Point d) : ∫⁻ s, f s y ∂ν = ENNReal.ofReal (ρ y) := by
    rw [← level_length (hr y).2]
    exact lintegral_indicator_one (μ := ν) (measurableSet_Iic (a := ρ y))
  constructor
  rw [levelLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ s, volume {y | s ≤ ρ y} ∂ν) = 1
  simp_rw [← h₁]
  rw [lintegral_lintegral_swap (f := f) hf.aemeasurable]
  simp_rw [h₂]
  have h := measure_univ (μ := densityLaw ρ)
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h

private theorem level_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r M : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) M) (z : E) :
    (∫ s in Set.Ioo (0 : ℝ) M, if s ≤ r then z else 0) = r • z := by
  have h := integral_indicator_const (μ := volume.restrict (Set.Ioo (0 : ℝ) M)) z
    (measurableSet_Iic (a := r))
  rw [measureReal_def, level_length hr.2, ENNReal.toReal_ofReal hr.1] at h
  simpa [Set.indicator] using h

/-- Fubini with the actual superlevel sets, including the normalization
by the volume of each level. No measurability of a body-valued map is assumed. -/
theorem integral_densityLaw {ρ : Point d → ℝ} {M : ℝ}
    (hm : Measurable ρ) (hr : ∀ y, ρ y ∈ Set.Icc (0 : ℝ) M)
    (G : ℝ → Body d) (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})
    (u : Point d → ℂ) (hu : AEStronglyMeasurable u volume) (hi : Integrable u (densityLaw ρ)) :
    (∫ y, u y ∂densityLaw ρ) = ∫ s, ∫ y, u y ∂(G s).uniform ∂levelLaw ρ M := by
  let ν := volume.restrict (Set.Ioo (0 : ℝ) M)
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let f := fun (y : Point d) (s : ℝ) => if s ≤ ρ y then u y else 0
  have hf : AEStronglyMeasurable (Function.uncurry f) (volume.prod ν) := by
    have H := (hu.comp_fst (ν := ν)).indicator
      (measurableSet_le measurable_snd (hm.comp measurable_fst))
    simpa [Function.uncurry, f, Set.indicator] using! H
  have hd : Measurable (fun y => ENNReal.ofReal (ρ y)) := hm.ennreal_ofReal
  have hd' : ∀ᵐ y ∂volume, ENNReal.ofReal (ρ y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hif : Integrable (Function.uncurry f) (volume.prod ν) := by
    apply (integrable_prod_iff hf).mpr
    constructor
    · refine ae_of_all _ fun y => ?_
      have h := (integrable_const (μ := ν) (u y)).indicator
        (measurableSet_Iic (a := ρ y))
      simpa [f, Function.uncurry, Set.indicator] using! h
    · have h := (integrable_withDensity_iff_integrable_smul' hd hd').mp hi.norm
      refine h.congr (ae_of_all _ fun y => ?_)
      change (ENNReal.ofReal (ρ y)).toReal • ‖u y‖ =
        ∫ s in Set.Ioo (0 : ℝ) M, ‖if s ≤ ρ y then u y else 0‖
      rw [ENNReal.toReal_ofReal (hr y).1, ← level_int (hr y) ‖u y‖]
      simp only [apply_ite norm, norm_zero]
  have hv : Measurable (fun s => volume {y | s ≤ ρ y}) := by
    apply Antitone.measurable
    exact fun _ _ hab => measure_mono fun _ hy => hab.trans hy
  have hv' : ∀ᵐ s ∂ν, volume {y | s ≤ ρ y} < ⊤ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs => ?_)
    rw [← hG s hs]
    exact (G s).compact.measure_lt_top
  rw [densityLaw, integral_withDensity_eq_integral_toReal_smul hd hd', levelLaw,
    integral_withDensity_eq_integral_toReal_smul hv hv']
  calc
    _ = ∫ y, ∫ s, f y s ∂ν ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change (ENNReal.ofReal (ρ y)).toReal • u y = ∫ s, f y s ∂ν
      rw [ENNReal.toReal_ofReal (hr y).1]
      exact (level_int (hr y) (u y)).symm
    _ = ∫ s, ∫ y, f y s ∂volume ∂ν := integral_integral_swap hif
    _ = _ := by
      apply integral_congr_ae
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
      have hV := (ENNReal.toReal_pos (G s).volume_pos.ne' (G s).compact.measure_lt_top.ne).ne'
      change (∫ y, f y s ∂volume) =
        (volume {y | s ≤ ρ y}).toReal • ∫ y, u y ∂(G s).uniform
      rw [← hG s hs, Body.uniform, integral_smul_measure, ENNReal.toReal_inv,
        smul_inv_smul₀ hV]
      rw [hG s hs, ← integral_indicator (measurableSet_le (measurable_const (a := s)) hm)]
      rfl

/-- The layer-cake representation at all positive radii, with no exceptional
set of base points and no choice of a particular measurable representative. -/
theorem avg_densityLaw {ρ : Point d → ℝ} {M p : ℝ} [IsProbabilityMeasure (densityLaw ρ)]
    (hm : Measurable ρ) (hr : ∀ y, ρ y ∈ Set.Icc (0 : ℝ) M)
    (G : ℝ → Body d) (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})
    (f : Point d → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) (hp : 1 < p)
    (x : Point d) (t : ℝ) (ht : 0 < t) :
    avg (densityLaw ρ) f t x = ∫ s, avg (G s).uniform f t x ∂levelLaw ρ M := by
  obtain ⟨hu, hi⟩ := affine_integrable f hf hp ρ hm (fun y => (hr y).2)
    (show IsProbabilityMeasure (densityLaw ρ) from inferInstance) x t ht
  exact integral_densityLaw hm hr G hG _ hu hi

end
end Unconditional
