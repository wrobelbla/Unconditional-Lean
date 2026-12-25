module

public import Unconditional.Subspace
public import Unconditional.Measurable

@[expose] public section

/-! Continuity in the active variables suffices for the supremum over all
real radii in the ambient space. The exceptional set is controlled before
taking the uncountable supremum. -/

noncomputable section
namespace Unconditional
open MeasureTheory
open scoped ENNReal

variable {d k : ℕ}

theorem measurable_avg_ae (μ : Measure (Point d)) [SFinite μ]
    {f : Point d → ℂ} (hf : AEStronglyMeasurable f volume) (t : ℝ) :
    AEStronglyMeasurable (avg μ f t) volume := by
  let g (z : Point d × Point d) := z.1 - t • z.2
  have hg : QuasiMeasurePreserving g (volume.prod μ) volume := by
    refine QuasiMeasurePreserving.prod_of_left
      (measurable_fst.sub (measurable_snd.const_smul t)).aemeasurable ?_
    refine ae_of_all _ fun y => ?_
    simpa only [g, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Point d)) (-(t • y))).quasiMeasurePreserving
  exact (hf.comp_quasiMeasurePreserving hg).integral_prod_right'

theorem memLp_slices_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {p : ℝ} (hp : 0 < p)
    {f : X × Y → ℂ} (hf : MemLp f (ENNReal.ofReal p) (μ.prod ν)) :
    ∀ᵐ a ∂μ, MemLp (fun y => f (a,y)) (ENNReal.ofReal p) ν := by
  have hi := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable |>.mp hf
  have hm := hf.aestronglyMeasurable.eNorm.pow_const (ENNReal.ofReal p).toReal
  rw [lintegral_prod _ hm] at hi
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, ae_lt_top' hm.lintegral_prod_right' hi.ne] with a ha hb
  exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top ha).mpr hb

theorem Slice.measurable_maximal {μ : Measure (Point d)} [SFinite μ] {ν : Measure (Point k)}
    (D : Slice d k μ ν) (hj : MeasurableEmbedding D.join)
    {p : ℝ} (hp : 0 < p)
    (hc : ∀ g : Point k → ℂ, MemLp g (ENNReal.ofReal p) volume →
      ∀ x t, 0 < t → ContinuousAt (fun r => avg ν g r x) t)
    (f : Point d → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    AEStronglyMeasurable (maximal μ f) volume := by
  have h : ∀ᵐ z ∂volume, ∀ t : ℝ, 0 < t → ContinuousAt (fun r => avg μ f r z) t := by
    rw [← D.product.map_eq, hj.ae_map_iff]
    have hs := memLp_slices_ae hp (hf.comp_measurePreserving D.product)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with z hz
    intro t ht
    let g (x : Point k) := f (D.join (z.1, x))
    have he : (fun r => avg μ f r (D.join z)) = (fun r => avg ν g r z.2) := by
      funext r
      have hh := D.subspace.integral_comp D.emb (fun y => f (D.join (z.1,z.2) - r • y))
      simp_rw [D.translate] at hh
      exact hh.symm
    rw [he]
    exact hc g hz z.2 t ht
  have hr : AEMeasurable (fun z => ⨆ q : ℚ, ⨆ (_ : 0 < (q : ℝ)), ‖avg μ f q z‖ₑ)
      volume := AEMeasurable.iSup fun q =>
        AEMeasurable.iSup fun _ => (measurable_avg_ae μ hf.aestronglyMeasurable q).eNorm
  apply hr.aestronglyMeasurable.congr
  filter_upwards [h] with z hz
  exact (maximal_eq_iSup_rat hz).symm

end Unconditional
