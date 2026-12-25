module

public import Unconditional.SliceMeasurable
public import Unconditional.Exponents

@[expose] public section

/-! A probability-space form of the Gaussian derivative argument in §5.
Orthogonality will be used before integrating over the spatial variable. -/
noncomputable section
namespace Unconditional
open MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pulling a function back by random translations preserves its Lᵖ norm. -/
theorem random_translation {p : ℝ} (hp : 0 < p) {f : Point d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) {u : Ω → Point d} (hu : Measurable u) :
    let F (z : Point d × Ω) := f (z.1 - u z.2)
    MemLp F (ENNReal.ofReal p) (volume.prod μ) ∧
      eLpNorm F (ENNReal.ofReal p) (volume.prod μ) = eLpNorm f (ENNReal.ofReal p) volume := by
  intro F
  have ha : QuasiMeasurePreserving (fun z : Point d × Ω => z.1 - u z.2)
      (volume.prod μ) volume := by
    refine QuasiMeasurePreserving.prod_of_left (measurable_fst.sub (hu.comp measurable_snd)).aemeasurable ?_
    refine ae_of_all _ fun y => ?_
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Point d)) (-(u y))).quasiMeasurePreserving
  have hm : AEStronglyMeasurable F (volume.prod μ) := hf.aestronglyMeasurable.comp_quasiMeasurePreserving ha
  have he : eLpNorm F (ENNReal.ofReal p) (volume.prod μ) =
      eLpNorm f (ENNReal.ofReal p) volume := by
    apply (ENNReal.orderIsoRpow p hp).injective
    change eLpNorm F (ENNReal.ofReal p) (volume.prod μ) ^ p = eLpNorm f (ENNReal.ofReal p) volume ^ p
    rw [norm_pow_eq hp hm, lintegral_prod_symm _ (hm.eNorm.pow_const p)]
    have hv (y : Ω) : (∫⁻ x, ‖F (x,y)‖ₑ ^ p) = eLpNorm f (ENNReal.ofReal p) volume ^ p := by
      have hh := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) hf.aestronglyMeasurable
        (measurePreserving_add_right (volume : Measure (Point d)) (-(u y)))
      rw [← hh, norm_pow_eq hp (hf.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_right (volume : Measure (Point d)) (-(u y))))]
      simp only [Function.comp_apply, F, sub_eq_add_neg]
    simp_rw [hv]
    simp
  exact ⟨he.trans_lt hf.eLpNorm_lt_top, he⟩

theorem point_energy {p M : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M) {w : ℝ}
    {g : Ω → ℂ} (hg : MemLp g (ENNReal.ofReal p) μ)
    (h : w ^ 2 ≤ M ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ) :
    ‖w‖ₑ ≤ ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal p) μ := by
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (eLpNorm_le_eLpNorm_of_exponent_le hp') bot_le)
  have he := (hg.mono_exponent hp').eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [he, ENNReal.toReal_ofNat]
  simp only [Real.rpow_two, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_mul hM, ← ofReal_norm, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

/-- A pointwise square bound on the auxiliary probability space implies
the full Lᵖ bound with the same constant. -/
theorem vector_transfer {p M : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    {u : Ω → Point d} (hu : Measurable u) (w : Point d → ℝ)
    (hw : AEStronglyMeasurable w volume)
    (h : ∀ x, MemLp (fun ω => f (x - u ω)) 2 μ →
      w x ^ 2 ≤ M ^ 2 * ∫ ω, ‖f (x - u ω)‖ ^ 2 ∂μ) :
    eLpNorm w (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨hF, he⟩ := random_translation (μ := μ) hp0 hf hu
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [norm_pow_eq hp0 hw, ← he, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    norm_pow_slices hp0 hF.aestronglyMeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [memLp_slices_ae hp0 hF] with x hx
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  exact ENNReal.rpow_le_rpow (point_energy hp hM hx (h x (hx.mono_exponent hp'))) hp0.le

end Unconditional
