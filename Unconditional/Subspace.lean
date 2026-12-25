module

public import Unconditional.Mixture

@[expose] public section

/-! Fubini transfer for a coordinate subspace and the degenerate point mass. -/
noncomputable section
namespace Unconditional
open MeasureTheory
open scoped ENNReal

theorem norm_pow_slices {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {p : ℝ} (hp : 0 < p) {f : X × Y → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f (ENNReal.ofReal p) (μ.prod ν) ^ p =
      ∫⁻ x, eLpNorm (fun y => f (x,y)) (ENNReal.ofReal p) ν ^ p ∂μ := by
  rw [norm_pow_eq hp hf, lintegral_prod _ (hf.eNorm.pow_const p)]
  apply lintegral_congr_ae
  filter_upwards [hf.prodMk_left] with x hx
  exact (norm_pow_eq hp hx).symm

variable {d k : ℕ}

/-- An embedding of the active coordinates and a volume-preserving arrangement
of all coordinates. The remaining block can be zero-dimensional. -/
structure Slice (d k : ℕ) (μ : Measure (Point d)) (ν : Measure (Point k)) where
  m : ℕ
  join : Point m × Point k → Point d
  incl : Point k → Point d
  emb : MeasurableEmbedding incl
  subspace : MeasurePreserving incl ν μ
  product : MeasurePreserving join (volume.prod volume) volume
  translate : ∀ a x y (t : ℝ), join (a,x) - t • incl y = join (a, x - t • y)

theorem Slice.maximal_eq {μ : Measure (Point d)} {ν : Measure (Point k)}
    (D : Slice d k μ ν) (f : Point d → ℂ) (a : Point D.m) (x : Point k) :
    maximal μ f (D.join (a,x)) = maximal ν (fun y => f (D.join (a,y))) x := by
  unfold maximal
  apply iSup_congr
  intro t
  apply iSup_congr
  intro _
  have h := D.subspace.integral_comp D.emb (fun y => f (D.join (a,x) - t • y))
  simp_rw [D.translate] at h
  exact congrArg (fun z : ℂ => ‖z‖ₑ) h.symm

theorem strongBound_of_slice {μ : Measure (Point d)} {ν : Measure (Point k)}
    (D : Slice d k μ ν) {p C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (hν : StrongBound p C ν)
    (hmeas : ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
      AEStronglyMeasurable (maximal μ f) volume) :
    StrongBound p C μ := by
  intro f hf
  have hm := hmeas f hf
  refine ⟨hm, ?_⟩
  rw [← eLpNorm_comp_measurePreserving hm D.product,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable D.product]
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  have hf' := hf.aestronglyMeasurable.comp_measurePreserving D.product
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    norm_pow_slices hp (hm.comp_measurePreserving D.product), norm_pow_slices hp hf']
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro a
  simp only [Function.comp_apply, D.maximal_eq]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  apply ENNReal.rpow_le_rpow _ hp.le
  let g : Point k → ℂ := fun y => f (D.join (a,y))
  by_cases hg : eLpNorm g (ENNReal.ofReal p) volume < ⊤
  · exact (hν g hg).2
  · change _ ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume
    rw [not_lt_top_iff.mp hg, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

theorem maximal_dirac_zero (f : Point d → ℂ) (x : Point d) :
    maximal (Measure.dirac 0) f x = ‖f x‖ₑ := by
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun _ => ?_
    simp [avg]
  · simpa [avg] using avg_le_maximal (Measure.dirac 0) f (t := 1) zero_lt_one x

theorem strongBound_dirac (d : ℕ) (p C : ℝ) (hC : 1 ≤ C) :
    StrongBound p C (Measure.dirac (0 : Point d)) := by
  intro f hf
  have hh : maximal (Measure.dirac 0) f = (fun x => ‖f x‖ₑ) := funext (maximal_dirac_zero f)
  rw [hh]
  refine ⟨hf.aestronglyMeasurable.eNorm.aestronglyMeasurable, ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr hC))
  exact eLpNorm_mono_eNorm hf.aestronglyMeasurable.eNorm.aestronglyMeasurable fun x => by simp

end Unconditional
