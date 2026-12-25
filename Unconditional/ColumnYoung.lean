module

public import Unconditional.ColumnFacts
public import Unconditional.VectorTransfer
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-! Young's inequality for weighted images of probability measures.
The auxiliary density 1 + ‖b‖ avoids a special case for a vanishing weight.
Only existence and boundedness of the convolution operator are needed. -/
noncomputable section
namespace Unconditional.ColumnCalc
open Filter MeasureTheory
open scoped ENNReal

variable {d : ℕ} {q : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {z : Ω → Point d} {b : Ω → ℂ}

private def kernelAverage (μ : Measure Ω) (z : Ω → Point d) (b : Ω → ℂ)
    (f : Point d → ℂ) (x : Point d) : ℂ := ∫ y, b y * f (x - z y) ∂μ

private theorem density_majorant (hb : Integrable b μ) :
    ∃ (M : ℝ≥0∞) (ν : Measure Ω), M ≠ ⊤ ∧ IsProbabilityMeasure ν ∧
      ∀ f : Ω → ℂ, Measurable f →
        (∫⁻ y, ‖b y * f y‖ₑ ∂μ) ≤ M * ∫⁻ y, ‖f y‖ₑ ∂ν := by
  let w (y : Ω) : ℝ≥0∞ := 1 + ‖b y‖ₑ
  let M := ∫⁻ y, w y ∂μ
  have hw : AEMeasurable w μ := aemeasurable_const.add hb.1.eNorm
  have he : M = 1 + ∫⁻ y, ‖b y‖ₑ ∂μ := by
    unfold M w
    rw [lintegral_add_left measurable_const]
    simp
  have hM : M ≠ ⊤ := by
    rw [he]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, (hasFiniteIntegral_iff_eNorm.mp hb.2).ne⟩
  have h₀ : M ≠ 0 := by rw [he]; simp
  let ν := M⁻¹ • μ.withDensity w
  refine ⟨M, ν, hM, ⟨?_⟩, ?_⟩
  · rw [show ν = _ from rfl, smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h₀ hM
  · intro f hf
    unfold ν
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h₀ hM, one_mul,
      lintegral_withDensity_eq_lintegral_mul₀ hw hf.eNorm.aemeasurable]
    apply lintegral_mono
    intro y
    change ‖b y * f y‖ₑ ≤ (1 + ‖b y‖ₑ) * ‖f y‖ₑ
    rw [eNorm_mul, add_mul, one_mul]
    exact le_add_of_nonneg_left bot_le

private theorem average_congr {f g : Point d → ℂ}
    (h : f =ᵐ[volume] g) (hz : Measurable z) :
    kernelAverage μ z b f =ᵐ[volume] kernelAverage μ z b g := by
  have hm : QuasiMeasurePreserving (fun u : Point d × Ω => u.1 - z u.2)
      (volume.prod μ) volume := by
    refine QuasiMeasurePreserving.prod_of_left (measurable_fst.sub (hz.comp measurable_snd)).aemeasurable ?_
    refine ae_of_all _ fun y => ?_
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Point d)) (-(z y))).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hm.ae h)] with x hx
  exact integral_congr_ae (hx.mono fun y hy => congrArg (b y * ·) hy)

private theorem average_estimate (hq : 1 < q) (hz : Measurable z) (hb : Integrable b μ)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hd : ∀ a : Ω → ℂ, Measurable a →
        (∫⁻ y, ‖b y * a y‖ₑ ∂μ) ≤ M * ∫⁻ y, ‖a y‖ₑ ∂ν) (f : Point d → ℂ)
    (hfp : MemLp f (lpIndex q) volume) (hf : Measurable f) :
    MemLp (kernelAverage μ z b f) (lpIndex q) volume ∧
    eLpNorm (kernelAverage μ z b f) (lpIndex q) volume ≤ M * eLpNorm f (lpIndex q) volume ∧
    ∀ᵐ x ∂volume, Integrable (fun y => b y * f (x - z y)) μ := by
  have hp := zero_lt_one.trans hq
  rw [lpIndex_eq hq.le] at hfp ⊢
  let g := fun x y => f (x - z y)
  have hg (x) : Measurable (g x) := hf.comp (measurable_const.sub hz)
  have ha := ENNReal.one_le_ofReal.mpr hq.le
  obtain ⟨hF, hF'⟩ := random_translation (μ := ν) hp hfp hz
  have hs := memLp_slices_ae hp hF
  have hm : AEStronglyMeasurable
      (fun u : Point d × Ω => b u.2 * f (u.1 - z u.2)) (volume.prod μ) :=
    hb.1.comp_snd.mul (hf.comp (measurable_fst.sub (hz.comp measurable_snd))).aestronglyMeasurable
  have he : eLpNorm (kernelAverage μ z b f) (ENNReal.ofReal q) volume ≤
      M * eLpNorm f (ENNReal.ofReal q) volume := by
    apply (ENNReal.rpow_le_rpow_iff hp).mp
    rw [norm_pow_eq (f := kernelAverage μ z b f) hp hm.integral_prod_right', ← hF', ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      norm_pow_slices hp hF.aestronglyMeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hM)]
    apply lintegral_mono_ae
    filter_upwards [hs] with x hx
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    apply ENNReal.rpow_le_rpow _ hp.le
    have hh := (lintegral_eNorm_le_eLpNorm_one (f := g x) (μ := ν)).trans
      (eLpNorm_le_eLpNorm_of_exponent_le ha)
    exact (eNorm_integral_le_lintegral_eNorm _).trans ((hd (g x) (hg x)).trans
      (mul_le_mul_of_nonneg_left hh bot_le))
  refine ⟨he.trans_lt (ENNReal.mul_lt_top hM.lt_top hfp.eLpNorm_lt_top), he, ?_⟩
  filter_upwards [hs] with x hx
  exact ⟨hb.1.mul (hg x).aestronglyMeasurable, (hd (g x) (hg x)).trans_lt
    (ENNReal.mul_lt_top hM.lt_top (hasFiniteIntegral_iff_eNorm.mp (hx.integrable ha).2))⟩


/-- Every weighted random translation with integrable complex weight
induces a bounded complex-linear operator, consistently on representatives. -/
theorem weighted_young {d : ℕ} {q : ℝ} (hq : 1 < q)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → Point d) (b : Ω → ℂ) (hz : Measurable z) (hb : Integrable b μ) :
    ∃ U : End d q, ∀ (f : X d q) (g : Point d → ℂ), (f : Point d → ℂ) =ᵐ[volume] g →
      (U f : Point d → ℂ) =ᵐ[volume] fun x => ∫ y, b y * g (x - z y) ∂μ := by
  obtain ⟨M, ν, hM, hν, hd⟩ := density_majorant hb
  let : IsProbabilityMeasure ν := hν
  have H (f : X d q) := average_estimate hq hz hb hM hd f (Lp.memLp f)
    (Lp.stronglyMeasurable f).measurable
  let T (f : X d q) : X d q := (H f).1.toLp _
  have ht (f : X d q) : (T f : Point d → ℂ) =ᵐ[volume] kernelAverage μ z b f :=
    (H f).1.coeFn_toLp
  let L : X d q →ₗ[ℂ] X d q := {
    toFun := T
    map_add' := by
      intro f g
      apply Lp.ext
      refine ((ht _).trans (average_congr (Lp.coeFn_add f g) hz)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
      filter_upwards [ht f, ht g, (H f).2.2, (H g).2.2] with x hx hy hf hg
      simp only [kernelAverage, Pi.add_apply, hx, hy, mul_add, integral_add hf hg]
    map_smul' := by
      intro c f
      apply Lp.ext
      refine ((ht _).trans (average_congr (Lp.coeFn_smul c f) hz)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
      filter_upwards [ht f] with x hx
      simp only [kernelAverage, Pi.smul_apply, hx, RingHom.id_apply, smul_eq_mul,
        mul_left_comm _ c, integral_const_mul] }
  have hn (f : X d q) : ‖L f‖ ≤ M.toReal * ‖f‖ := by
    change ‖T f‖ ≤ M.toReal * ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ht f), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hM (Lp.memLp f).eLpNorm_lt_top.ne) (H f).2.1
  refine ⟨L.mkContinuous M.toReal hn, ?_⟩
  intro f g hfg
  exact (ht f).trans (average_congr hfg hz)

end Unconditional.ColumnCalc
