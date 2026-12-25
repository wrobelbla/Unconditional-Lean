module

public import Unconditional.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Measurability and the positive-rational reduction in §1
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace Unconditional

variable {d : ℕ} {μ : Measure (Point d)} {f : Point d → ℂ}

/-- For a fixed spatial point, continuity in the positive radius permits
a countable supremum. This remains true when the maximal function is infinite. -/
theorem maximal_eq_iSup_rat {x : Point d}
    (hc : ∀ t : ℝ, 0 < t → ContinuousAt (fun r => avg μ f r x) t) :
    maximal μ f x = ⨆ q : ℚ, ⨆ (_ : 0 < (q : ℝ)), ‖avg μ f q x‖ₑ := by
  apply le_antisymm
  · apply iSup_le
    intro t
    apply iSup_le
    intro ht
    by_contra! h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (continuousAt_const.eventually_lt (hc t ht).eNorm h)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show t < t + ε by linarith)
    have hd : dist (q : ℝ) t < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
      linarith
    exact not_le_of_gt (hball hd) (le_iSup_of_le q (le_iSup_of_le (ht.trans hq) le_rfl))
  · exact iSup_le fun q => iSup_le fun hq => avg_le_maximal μ f hq x

/-- A parameter may affect both the averaging law and the point at which the
average is evaluated. For layer-cake mixtures use (x,s) ↦ (μ_{G(s)},x). -/
theorem measurable_maximal_family {Z : Type*} [MeasurableSpace Z]
    (ν : Z → Measure (Point d)) (x : Z → Point d)
    (hc : ∀ z t, 0 < t → ContinuousAt (fun r => avg (ν z) f r (x z)) t)
    (hm : ∀ q : ℚ, 0 < (q : ℝ) → Measurable (fun z => avg (ν z) f q (x z))) :
    Measurable (fun z => maximal (ν z) f (x z)) := by
  simp_rw [fun z => maximal_eq_iSup_rat (hc z)]
  exact Measurable.iSup fun q => Measurable.iSup fun hq => (hm q hq).eNorm

theorem measurable_maximal_of_rat
    (hc : ∀ x t, 0 < t → ContinuousAt (fun r => avg μ f r x) t)
    (hm : ∀ q : ℚ, 0 < (q : ℝ) → Measurable (avg μ f q)) :
    Measurable (maximal μ f) :=
  measurable_maximal_family (fun _ => μ) id hc hm

/-- For a fixed law the numerator is a measurable parameter integral. -/
theorem measurable_avg [SFinite μ] (hf : Measurable f) (t : ℝ) :
    Measurable (avg μ f t) := by
  have hm : Measurable (fun z : Point d × Point d => f (z.1 - t • z.2)) :=
    hf.comp (measurable_fst.sub (measurable_snd.const_smul t))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

namespace Body

variable (G : Body d)

/-- Only points on the dilated boundary can obstruct pointwise continuity
of the moving indicator. -/
theorem continuousAt_indicator_dilate_ae (g : Point d → ℂ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y ∂volume, ContinuousAt (fun r : ℝ => (r • G.carrier).indicator g y) t := by
  have hn : ∀ᵐ y ∂volume, y ∉ frontier G.carrier := by
    simpa [ae_iff] using G.convex.addHaar_frontier volume
  filter_upwards [(volume.quasiMeasurePreserving_smul (inv_ne_zero ht.ne')).ae hn] with y hy
  have hc : ContinuousAt (fun r : ℝ => r⁻¹ • y) t :=
    (continuousAt_id.inv₀ ht.ne').smul continuousAt_const
  by_cases hm : t⁻¹ • y ∈ G.carrier
  · have hi : t⁻¹ • y ∈ interior G.carrier :=
      by_contra fun h => hy ⟨subset_closure hm, h⟩
    refine (continuousAt_const (y := g y)).congr ?_
    filter_upwards [lt_mem_nhds ht, hc (mem_interior_iff_mem_nhds.mp hi)] with r hr hmem
    exact (Set.indicator_of_mem ((mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mpr hmem) g).symm
  · have hi : G.carrierᶜ ∈ 𝓝 (t⁻¹ • y) :=
      G.compact.isClosed.isOpen_compl.mem_nhds hm
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [lt_mem_nhds ht, hc hi] with r hr hmem
    exact (Set.indicator_of_notMem
      (mt (mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mp hmem) g).symm

/-- Continuity of the integral on dilates, without a regularity requirement
on the integrand beyond local integrability. -/
theorem continuousAt_integral_dilate {g : Point d → ℂ} (hg : LocallyIntegrable g volume)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun r : ℝ => ∫ y in r • G.carrier, g y) t := by
  let K := Icc (0 : ℝ) (t + 1) • G.carrier
  have hK : IsCompact K := isCompact_Icc.smul_set G.compact
  have hbound : Integrable (K.indicator fun y => ‖g y‖) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (hg.integrableOn_isCompact hK).norm
  have hci : ContinuousAt
      (fun r : ℝ => ∫ y, (r • G.carrier).indicator g y) t := by
    apply continuousAt_of_dominated _ _ hbound (G.continuousAt_indicator_dilate_ae g ht)
    · exact Eventually.of_forall fun r =>
        hg.aestronglyMeasurable.indicator (G.compact.smul r).measurableSet
    · filter_upwards [Icc_mem_nhds ht (show t < t + 1 by linarith)] with r hr
      filter_upwards with y
      by_cases hy : y ∈ r • G.carrier
      · have hy' : y ∈ K := by
          obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp hy
          exact ⟨r, hr, z, hz, rfl⟩
        simp [hy, hy']
      · rw [indicator_of_notMem hy, norm_zero]
        exact indicator_nonneg (fun _ _ => norm_nonneg _) y
  exact hci.congr (Eventually.of_forall fun r =>
    integral_indicator (G.compact.smul r).measurableSet)

theorem avg_dilate (f : Point d → ℂ) (x : Point d) {t : ℝ} (ht : 0 < t) :
    avg G.uniform f t x = (volume G.carrier).toReal⁻¹ •
      (t ^ Module.finrank ℝ (Point d))⁻¹ • ∫ y in t • G.carrier, f (x - y) := by
  rw [avg_uniform, volume.setIntegral_comp_smul_of_pos (fun y => f (x - y)) _ ht]

/-- Every Lᵖ input, 1 ≤ p ≤ ∞, has continuous body averages as functions
of the positive radius, at every spatial point. -/
theorem continuousAt_avg {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume)
    (x : Point d) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun r => avg G.uniform f r x) t := by
  have hg : LocallyIntegrable (fun y => f (x - y)) volume :=
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).locallyIntegrable hp
  have hc : ContinuousAt (fun r : ℝ => (r ^ Module.finrank ℝ (Point d))⁻¹) t :=
    (continuousAt_id.pow _).inv₀ (pow_ne_zero _ ht.ne')
  apply ((continuousAt_const (y := (volume G.carrier).toReal⁻¹)).smul (hc.smul (G.continuousAt_integral_dilate hg ht))).congr
  filter_upwards [lt_mem_nhds ht] with r hr
  exact (G.avg_dilate f x hr).symm



/-- Body averages of a.e.-equal representatives agree at every x and
every positive radius. This is stronger than equality separately a.e. in x. -/
theorem avg_congr_ae {g : Point d → ℂ} (hfg : f =ᵐ[volume] g) (x : Point d)
    {t : ℝ} (ht : 0 < t) : avg G.uniform f t x = avg G.uniform g t x := by
  rw [G.avg_dilate f x ht, G.avg_dilate g x ht]
  have h := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hfg
  rw [integral_congr_ae (ae_restrict_of_ae h :
    (fun y => f (x - y)) =ᵐ[volume.restrict (t • G.carrier)] (fun y => g (x - y)))]

theorem maximal_congr_ae {g : Point d → ℂ} (hfg : f =ᵐ[volume] g) :
    maximal G.uniform f = maximal G.uniform g := by
  funext x
  apply iSup_congr
  intro t
  apply iSup_congr
  intro ht
  rw [G.avg_congr_ae hfg x ht]

theorem measurable_avg_of_ae (hf : AEStronglyMeasurable f volume)
    {t : ℝ} (ht : 0 < t) : Measurable (avg G.uniform f t) := by
  have heq : avg G.uniform f t = avg G.uniform (hf.mk f) t :=
    funext fun x => G.avg_congr_ae hf.ae_eq_mk x ht
  rw [heq]
  exact measurable_avg hf.stronglyMeasurable_mk.measurable t

/-- Borel measurability for the literal supremum over all positive real
radii, even if the input is originally just a Lebesgue a.e. representative. -/
theorem measurable_maximal {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume) :
    Measurable (maximal G.uniform f) :=
  measurable_maximal_of_rat (fun x _ ht => G.continuousAt_avg hp hf x ht)
    (fun _ hq => G.measurable_avg_of_ae hf.aestronglyMeasurable hq)

end Body

end Unconditional
