module

public import Unconditional.LinearHeatKernel
public import Unconditional.ContractHeat

@[expose] public section

/-! The two Gaussian convolution identities, including the derivative
along a coordinate. This closes all fields of HeatRegularity. -/
noncomputable section
namespace Unconditional.DoubleSum
open MeasureTheory Filter HeatKernel
open scoped ENNReal ComplexConjugate
variable {d n : ℕ} {R q : ℝ}

private theorem score_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hR : 0 < R) (F : Point d → E) :
    (∫ z, F z ∂scoreMeasure d R) = ∫ z, K R z • F z := by
  have he : scoreMeasure d R = volume.withDensity
      (fun z : Point d => ENNReal.ofReal (K R z)) := score_density d hR
  rw [he, integral_withDensity_eq_integral_toReal_smul (k_cont R).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (k_pos hR _).le]

private theorem weighted_of_memLp (hR : 0 < R) (hq : 2 ≤ q)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    Weighted R f := by
  have hr : 0 < R / 2 := by positivity
  obtain ⟨C,hC,H⟩ := translated_bound d (R/2) q hr hq f hf
  refine ⟨hf.aestronglyMeasurable, C.toReal, ?_⟩
  intro x
  have hm := heat_localSq d (R/2) q hr hq f hf x
  have hi := (hm.integrable (by norm_num)).norm
  have he : scoreMeasure d (R/2) = volume.withDensity
      (fun z : Point d => ENNReal.ofReal (K (R/2) z)) := score_density d hr
  constructor
  · rw [he, integrable_withDensity_iff_integrable_smul' (k_cont _).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
    have hu := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x))
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (k_pos hr _).le,
      sub_sub_cancel, smul_eq_mul] using hu
  · have hb := (eLpNorm_le_eLpNorm_of_exponent_le (show (1:ℝ≥0∞) ≤ 2 by norm_num)).trans (H x)
    rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable] at hb
    have hg : (∫ z, ‖f (x-z)‖ ∂scoreMeasure d (R/2)) ≤ C.toReal := by
      rw [← ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _)),
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)]
      simp only [ofReal_norm]
      exact ENNReal.toReal_mono hC hb
    rw [score_integral hr, ← integral_sub_left_eq_self _ volume x] at hg
    simpa only [sub_sub_cancel, smul_eq_mul] using hg

private theorem average_eq (hR : 0 < R) (f : Point d → ℂ) :
    heatAverage R f = conv (K R) f := by
  funext x
  rw [heatAverage, score_integral hR, ← integral_sub_left_eq_self _ volume x]
  simp only [conv, sub_sub_cancel]

private theorem derivative_eq (hR : 0 < R) (f : Point d → ℂ) (i : Fin d) :
    heatDerivative R f i = conv (D R i) f := by
  funext x
  rw [heatDerivative, score_integral hR, ← integral_sub_left_eq_self _ volume x, conv]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [sub_sub_cancel, score, Complex.conj_ofReal, Complex.real_smul, D]
  simp only [Complex.ofReal_mul]
  ring

theorem heat_regularity : HeatRegularity where
  localSq := heat_localSq
  productSq := heat_productSq
  heat := by
    intro d R q hR hq f hf
    rw [average_eq hR]
    exact kernel_regular hR (weighted_of_memLp hR hq hf)
  derivative := by
    intro n R q hR hq f hf i
    rw [average_eq hR, derivative_eq hR]
    exact HeatKernel.derivative hR (weighted_of_memLp hR hq hf) i

end Unconditional.DoubleSum
