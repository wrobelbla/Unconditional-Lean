module

public import Unconditional.Normalization
public import Unconditional.LongSections

@[expose] public section

/-!
# Integrability of the traces in the long-section argument

Bounded measurable profiles are enough. The estimates use the finite
measure of the projection, integrability of the half-length of a section
and integrability of the one-dimensional kernel.
-/

noncomputable section
namespace Unconditional
open MeasureTheory Set

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {g : Z → ℝ} {F : Z → ℝ → ℂ} {M r h t : ℝ}

private theorem shifted_varphi_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ => varphi t (p.1 - p.2)) (volume.prod μ) := by
  have hc : Continuous (fun p : ℝ × ℝ => varphi t (p.1 - p.2)) :=
    (continuous_varphi t).comp (continuous_fst.sub continuous_snd)
  refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine ae_of_all _ fun s => ?_
    simpa only [sub_eq_add_neg] using (integrable_varphi ht).comp_add_right (-s)
  · have hs (s : ℝ) : (∫ y, ‖varphi t (y - s)‖) = ∫ y, ‖varphi t y‖ := by
      simpa only [sub_eq_add_neg] using
        integral_add_right_eq_self (fun y => ‖varphi t y‖) (-s) (μ := volume)
    simp only [hs]
    exact integrable_const _

private theorem section_measurable (hm : Measurable g) (hF : Measurable (Function.uncurry F))
    (r : ℝ) : Measurable (fun p : Z × ℝ =>
      ∫ s in Icc (-(g p.1)) (g p.1), ‖F p.1 (p.2 + s)‖ ^ r) := by
  let A := {p : (Z × ℝ) × ℝ | p.2 ∈ Icc (-(g p.1.1)) (g p.1.1)}
  let H := fun p : (Z × ℝ) × ℝ => ‖F p.1.1 (p.1.2 + p.2)‖ ^ r
  have hg : Measurable (fun p : (Z × ℝ) × ℝ => g p.1.1) :=
    hm.comp (measurable_fst.comp measurable_fst)
  have hA : MeasurableSet A :=
    (measurableSet_le hg.neg measurable_snd).inter (measurableSet_le measurable_snd hg)
  have hH : Measurable H :=
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))).norm.pow_const _
  have hI : Measurable (fun p : Z × ℝ => ∫ s, A.indicator H (p,s)) :=
    (hH.indicator hA).stronglyMeasurable.integral_prod_right'.measurable
  convert hI using 1
  funext p
  rw [← integral_indicator measurableSet_Icc]
  rfl

/-- Every Fubini and trace hypothesis in the projected estimate follows
from boundedness and joint measurability, with no bound on the half-length. -/
theorem traceConditions_of_bounded (hm : Measurable g) (hi : Integrable g ν)
    (hn : ∀ z, 0 ≤ g z) (ht : 0 < t) (hr : 0 ≤ r)
    (hF : Measurable (Function.uncurry F)) (hb : ∀ z y, ‖F z y‖ ≤ M) :
    TraceConditions ν g F r t h := by
  have hw (z y) : ‖F z y‖ ^ r ≤ M ^ r := Real.rpow_le_rpow (norm_nonneg _) (hb z y) hr
  have hnw (z y) : 0 ≤ ‖F z y‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hk := (continuous_varphi t).measurable
  have hmF (ε y : ℝ) : Measurable (fun z => F z (y - ε * g z)) :=
    hF.comp (measurable_id.prodMk (measurable_const.sub (measurable_const.mul hm)))
  have hmw : Measurable (fun z => min (g z) 1) := hm.min measurable_const
  have hmw0 (z) : 0 ≤ min (g z) 1 := le_min (hn z) zero_le_one
  have hfin (z) : IsFiniteMeasure (volume.restrict (Icc (-(g z)) (g z))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  refine ⟨fun ε _ y => hmF ε y, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε _ y
    apply (integrable_const (M ^ r) (μ := ν)).integrableOn.mono'
      ((((hmF ε y).norm.pow_const r).mul hmw).aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hnw _ _) (hmw0 _))]
    exact (mul_le_of_le_one_right (hnw _ _) (min_le_right _ _)).trans (hw _ _)
  · intro ε _
    have hme : Measurable (fun p : ℝ × Z => F p.2 (p.1 - ε * g p.2)) :=
      hF.comp (measurable_snd.prodMk
        (measurable_fst.sub (measurable_const.mul (hm.comp measurable_snd))))
    have hme' : Measurable (Function.uncurry (endpointTerm g F r t ε)) :=
      ((hme.norm.pow_const r).mul (hk.comp measurable_fst)).mul (hmw.comp measurable_snd)
    apply ((integrable_varphi ht).mul_prod
      (integrable_const (M ^ r) (μ := ν.restrict {z | h ≤ g z}))).mono' hme'.aestronglyMeasurable
    refine ae_of_all _ ?_
    rintro ⟨y,z⟩
    simp only [Function.uncurry, endpointTerm]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hnw _ _) (varphi_nonneg ht _)) (hmw0 _)),
      mul_comm (varphi t _)]
    exact (mul_le_of_le_one_right (mul_nonneg (hnw _ _) (varphi_nonneg ht _))
      (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right (hw _ _) (varphi_nonneg ht _))
  · have hme : Measurable (Function.uncurry (sectionTerm g F r t)) :=
      (hk.comp measurable_snd).mul (section_measurable hm hF r)
    apply (((hi.const_mul 2).mul_const (M ^ r)).mul_prod
      (integrable_varphi ht)).mono' hme.aestronglyMeasurable
    refine ae_of_all _ ?_
    rintro ⟨z,y⟩
    have := hfin z
    have hs : (∫ s in Icc (-(g z)) (g z), ‖F z (y + s)‖ ^ r) ≤ 2 * g z * M ^ r := by
      calc
        _ ≤ ∫ _s in Icc (-(g z)) (g z), M ^ r :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => hnw _ _) (integrable_const _)
            (ae_of_all _ fun _ => hw _ _)
        _ = _ := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (neg_le_self (hn z)),
            sub_neg_eq_add, ← two_mul, smul_eq_mul]
    simp only [Function.uncurry, sectionTerm]
    rw [Real.norm_of_nonneg (mul_nonneg (varphi_nonneg ht _)
      (integral_nonneg fun _ => hnw _ _)), mul_comm (varphi t _)]
    exact mul_le_mul_of_nonneg_right hs (varphi_nonneg ht _)
  · intro z
    have := hfin z
    have hmz : Measurable (fun p : ℝ × ℝ => F z p.1) :=
      hF.comp (measurable_const.prodMk measurable_fst)
    have hme := (hmz.norm.pow_const r).mul (hk.comp (measurable_fst.sub measurable_snd))
    refine ((shifted_varphi_integrable (μ := volume.restrict (Icc (-(g z)) (g z))) ht).const_mul
      (M ^ r)).mono' hme.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hnw _ _) (varphi_nonneg ht _))]
    exact mul_le_mul_of_nonneg_right (hw _ _) (varphi_nonneg ht _)
  · intro z
    have := hfin z
    have hmz : Measurable (fun p : ℝ × ℝ => F z (p.1 + p.2)) :=
      hF.comp (measurable_const.prodMk (measurable_fst.add measurable_snd))
    have hme := (hk.comp measurable_fst).mul (hmz.norm.pow_const r)
    apply ((integrable_varphi ht).mul_prod
      (integrable_const (M ^ r) (μ := volume.restrict (Icc (-(g z)) (g z))))).mono'
      hme.aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    rw [Pi.mul_apply, Function.comp_apply, Real.norm_of_nonneg (mul_nonneg (varphi_nonneg ht _) (hnw _ _))]
    exact mul_le_mul_of_nonneg_left (hw _ _) (varphi_nonneg ht _)

end Unconditional
