module

public import Unconditional.Measurable

@[expose] public section

/-!
# Invariance under invertible linear changes of variables (§2)

The Jacobian enters twice in the operator estimate and cancels. All
transport identities are proved for the concrete uniform body measures.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Unconditional.Body

variable {d : ℕ} (G H : Body d) (e : Point d ≃L[ℝ] Point d)

/-- The factor for the pushforward of Lebesgue measure. -/
def jacobianInv : ℝ≥0∞ :=
  ENNReal.ofReal |(LinearMap.det e.toLinearEquiv.toLinearMap)⁻¹|

theorem jacobianInv_pos : 0 < jacobianInv e := by
  apply ENNReal.ofReal_pos.mpr
  exact abs_pos.mpr (inv_ne_zero e.toLinearEquiv.isUnit_det'.ne_zero)

theorem volume_map_linear : Measure.map e volume = jacobianInv e • volume :=
  volume.map_linearMap_addHaar_eq_smul_addHaar
    (f := e.toLinearEquiv.toLinearMap) e.toLinearEquiv.isUnit_det'.ne_zero

theorem volume_image (hH : H.carrier = e '' G.carrier) :
    volume G.carrier = jacobianInv e * volume H.carrier := by
  have he := Measure.map_apply (μ := volume) e.continuous.measurable H.compact.measurableSet
  rw [volume_map_linear, smul_apply, smul_eq_mul, hH, e.injective.preimage_image] at he
  rw [hH]
  exact he.symm

theorem restrict_image (hH : H.carrier = e '' G.carrier) :
    Measure.map e (volume.restrict G.carrier) =
      jacobianInv e • volume.restrict H.carrier := by
  have he := Measure.restrict_map (μ := volume) e.continuous.measurable H.compact.measurableSet
  rw [volume_map_linear, Measure.restrict_smul, hH, e.injective.preimage_image] at he
  rw [hH]
  exact he.symm

theorem integral_image (hH : H.carrier = e '' G.carrier)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Point d → E) :
    (∫ x in G.carrier, f (e x)) =
      |(LinearMap.det e.toLinearEquiv.toLinearMap)⁻¹| • ∫ y in H.carrier, f y := by
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← he.integral_map, G.restrict_image H e hH, integral_smul_measure, jacobianInv,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The Jacobian cancels when the bodies carry uniform probability. -/
theorem uniform_image (hH : H.carrier = e '' G.carrier) :
    MeasurePreserving e G.uniform H.uniform := by
  refine ⟨e.continuous.measurable, ?_⟩
  have h0 := (jacobianInv_pos e).ne'
  have ht : jacobianInv e ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [uniform, uniform, Measure.map_smul, G.restrict_image H e hH,
    G.volume_image H e hH, smul_smul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht),
    mul_comm _ (jacobianInv e), ENNReal.mul_inv_cancel_left h0 ht]
  exact e.continuous.aemeasurable

theorem avg_transport (hμ : MeasurePreserving e G.uniform H.uniform)
    (f : Point d → ℂ) (t : ℝ) (x : Point d) :
    avg G.uniform (f ∘ e) t x = avg H.uniform f t (e x) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  simpa only [avg, Function.comp_apply, map_sub, map_smul] using
    hμ.integral_comp he (fun y => f (e x - t • y))

theorem maximal_transport (hμ : MeasurePreserving e G.uniform H.uniform)
    (f : Point d → ℂ) : maximal G.uniform (f ∘ e) = maximal H.uniform f ∘ e := by
  funext x
  simp only [Function.comp_apply, maximal, G.avg_transport H e hμ]

/-- The same Lᵖ constant works for a transported operator. The scale of
Lebesgue measure is arbitrary, so long as it is positive and finite. -/
theorem strongBound_transport (hμ : MeasurePreserving e G.uniform H.uniform)
    {a : ℝ≥0∞} (h0 : 0 < a) (ht : a ≠ ⊤)
    (hmap : Measure.map e volume = a • volume) {p C : ℝ}
    (hb : StrongBound p C G.uniform) : StrongBound p C H.uniform := by
  intro f hf
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hfe : MemLp (f ∘ e) (ENNReal.ofReal p) volume := by
    rw [← he.memLp_map_measure_iff, hmap]
    exact hf.smul_measure ht
  obtain ⟨hm, hnorm⟩ := hb _ hfe
  rw [G.maximal_transport H e hμ, ← he.aestronglyMeasurable_map_iff, hmap] at hm
  refine ⟨hm.mono_ac (Measure.absolutelyContinuous_smul h0.ne'), ?_⟩
  rw [G.maximal_transport H e hμ, ← he.eLpNorm_map_measure, ← he.eLpNorm_map_measure,
    hmap, eLpNorm_smul_measure_of_ne_zero h0.ne', eLpNorm_smul_measure_of_ne_zero h0.ne',
    smul_eq_mul, smul_eq_mul, mul_left_comm (ENNReal.ofReal C)] at hnorm
  let b := a ^ (1 / ENNReal.ofReal p).toReal
  have hb0 : b ≠ 0 := (ENNReal.rpow_pos h0 ht).ne'
  have hbt : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ht
  have hcancel := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ b⁻¹ from bot_le)
  rwa [ENNReal.inv_mul_cancel_left hb0 hbt, ENNReal.inv_mul_cancel_left hb0 hbt] at hcancel

theorem strongBound_image (hH : H.carrier = e '' G.carrier) {p C : ℝ}
    (hb : StrongBound p C G.uniform) : StrongBound p C H.uniform :=
  G.strongBound_transport H e (G.uniform_image H e hH) (jacobianInv_pos e)
    ENNReal.ofReal_ne_top (volume_map_linear e) hb

theorem strongBound_iff_image (hH : H.carrier = e '' G.carrier) {p C : ℝ} :
    StrongBound p C G.uniform ↔ StrongBound p C H.uniform := by
  refine ⟨G.strongBound_image H e hH, H.strongBound_image G e.symm ?_⟩
  rw [hH, Set.image_image]
  simp

end Unconditional.Body
