module

public import Unconditional.Measurable
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
namespace Unconditional
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise

variable {d : ℕ}

def smoothAvg (G : Body d) (ν : Measure (Point d)) (f : Point d → ℂ)
    (n : ℕ) (t : ℝ) (x : Point d) : ℂ :=
  ∫ y, avg G.uniform f t (x - (t / (2:ℝ)^n) • y) ∂ν

/-- For each fixed positive radius the average is continuous in the
spatial variable, for arbitrary representatives of the Lᵖ class. -/
theorem Body.continuous_avg_space (G : Body d) {p : ℝ} (hp : 1 < p)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    {t : ℝ} (ht : 0 < t) : Continuous (avg G.uniform f t) := by
  let K := t • G.carrier
  have hk : IsCompact K := G.compact.smul t
  let S := fun x : Point d => (fun y => x-y) ⁻¹' K
  have hs : ∀ x, MeasurableSet (S x) :=
    fun x => hk.measurableSet.preimage (measurable_const.sub measurable_id)
  have he : avg G.uniform f t = fun x =>
      (volume G.carrier).toReal⁻¹ • (t ^ Module.finrank ℝ (Point d))⁻¹ •
        ∫ y, (S x).indicator f y ∂volume := by
    funext x
    rw [G.avg_dilate f x ht, ← integral_indicator hk.measurableSet,
      ← integral_sub_left_eq_self ((S x).indicator f) volume x]
    congr 2
    apply integral_congr_ae
    filter_upwards with y
    have hy : x-y ∈ S x ↔ y ∈ K := by
      change x-(x-y) ∈ K ↔ y ∈ K
      rw [sub_sub_cancel]
    by_cases h : y ∈ K
    · rw [indicator_of_mem h, indicator_of_mem (hy.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hy.mp h)]
  rw [he]
  suffices hc : Continuous (fun x : Point d => ∫ y, (S x).indicator f y ∂volume) from
    (hc.const_smul ((t ^ Module.finrank ℝ (Point d))⁻¹)).const_smul (volume G.carrier).toReal⁻¹
  apply continuous_iff_continuousAt.mpr
  intro x
  let U := (fun z : Point d × Point d => z.1 - z.2) '' (Metric.closedBall x 1 ×ˢ K)
  have hu : IsCompact U :=
    ((isCompact_closedBall x 1).prod hk).image (continuous_fst.sub continuous_snd)
  have hi : Integrable (U.indicator (fun y => ‖f y‖)) volume :=
    (integrable_indicator_iff hu.measurableSet).mpr
      ((hf.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le)).integrableOn_isCompact hu).norm
  refine continuousAt_of_dominated ?_ ?_ hi ?_
  · exact Eventually.of_forall fun z => hf.aestronglyMeasurable.indicator (hs z)
  · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with z hz
    filter_upwards with y
    by_cases hy : y ∈ S z
    · have hzy : y ∈ U := ⟨(z,z-y), ⟨hz, hy⟩, sub_sub_cancel z y⟩
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hzy, le_refl]
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) y
  · have hn : ∀ᵐ y ∂volume, y ∉ frontier K := by
      simpa [ae_iff] using (G.convex.smul t).addHaar_frontier volume
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hn]
      with y hy
    have hc : ContinuousAt (fun z : Point d => z-y) x :=
      continuousAt_id.sub continuousAt_const
    by_cases hm : x-y ∈ K
    · have hi : x-y ∈ interior K := by_contra fun h => hy ⟨subset_closure hm, h⟩
      refine (continuousAt_const (y := f y)).congr ?_
      filter_upwards [hc (mem_interior_iff_mem_nhds.mp hi)] with z hz
      exact (Set.indicator_of_mem (show y ∈ S z from hz) f).symm
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hc (hk.isClosed.isOpen_compl.mem_nhds hm)] with z hz
      exact (Set.indicator_of_notMem (show y ∉ S z from hz) f).symm

/-- Only finiteness of the uniform-in-x bound is needed. The elementary
estimate a ≤ 1 + a^p avoids any dependence on a maximal theorem. -/
theorem Body.avg_space_bound (G : Body d) {p : ℝ} (hp : 1 < p)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    {t : ℝ} (ht : 0 < t) : ∃ C : ℝ, ∀ x, ‖avg G.uniform f t x‖ ≤ C := by
  let K := t • G.carrier
  have hk : IsCompact K := G.compact.smul t
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) K volume :=
    (integrableOn_const_iff (by finiteness)).mpr (Or.inr hk.measure_lt_top)
  refine ⟨‖(volume G.carrier).toReal⁻¹‖ * (‖(t ^ Module.finrank ℝ (Point d))⁻¹‖ *
    ((∫ _y in K, (1 : ℝ)) + (∫ y, ‖f y‖ ^ p))), ?_⟩
  intro x
  have hxf := hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hi : Integrable (fun y => ‖f (x-y)‖ ^ p) volume := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal hp0.le] using
      hxf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [G.avg_dilate f x ht, norm_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∫ y in K, ‖f (x-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in K, 1 + ‖f (x-y)‖ ^ p := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (h1.add hi.restrict) (ae_of_all _ fun y => ?_)
      change ‖f (x-y)‖ ≤ 1 + ‖f (x-y)‖ ^ p
      rcases le_total ‖f (x-y)‖ 1 with h | h
      · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
      · have he := Real.rpow_le_rpow_of_exponent_le h hp.le
        rw [Real.rpow_one] at he
        exact he.trans (le_add_of_nonneg_left zero_le_one)
    _ = (∫ _y in K, (1 : ℝ)) + ∫ y in K, ‖f (x-y)‖ ^ p :=
      integral_add h1 hi.restrict
    _ ≤ (∫ _y in K, (1 : ℝ)) + ∫ y, ‖f (x-y)‖ ^ p :=
      add_le_add le_rfl (setIntegral_le_integral hi
        (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by rw [integral_sub_left_eq_self (fun y => ‖f y‖ ^ p) volume x]

/-- Every probability law, in particular the standard Gaussian, yields
pointwise recovery of the original averages at each positive radius. -/
theorem tendsto_smoothAvg (G : Body d) (ν : Measure (Point d)) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 < p) (f : Point d → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    {t : ℝ} (ht : 0 < t) (x : Point d) :
    Tendsto (fun n => smoothAvg G ν f n t x) atTop (𝓝 (avg G.uniform f t x)) := by
  let F := fun (n : ℕ) (y : Point d) => avg G.uniform f t (x - (t / 2^n) • y)
  have hc := G.continuous_avg_space hp hf ht
  obtain ⟨C, hC⟩ := G.avg_space_bound hp hf ht
  have he : (∫ _y, avg G.uniform f t x ∂ν) = avg G.uniform f t x := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (F := F) (fun _ => C) ?_
    (integrable_const C) ?_ ?_
  · intro n
    have hc₁ : Continuous (fun y : Point d => x - (t / 2^n) • y) := by fun_prop
    exact (hc.comp hc₁).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hC _
  · refine ae_of_all _ fun y => ?_
    have htend : Tendsto (fun n : ℕ => t / (2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hx : Tendsto (fun n : ℕ => x - (t / (2 : ℝ)^n) • y) atTop (𝓝 x) := by
      simpa only [zero_smul, sub_zero] using
        (tendsto_const_nhds (x := x)).sub (htend.smul (tendsto_const_nhds (x := y)))
    exact (hc.tendsto x).comp hx

end Unconditional
end
