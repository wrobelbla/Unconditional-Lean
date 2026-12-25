module

public import Unconditional.UniformLaw
public import Unconditional.Geometry
public import Unconditional.Sections

@[expose] public section

namespace Unconditional.Body
open Set MeasureTheory Function
noncomputable section

variable {n : ℕ} (K : Body (n + 1)) (k : Fin (n + 1))

theorem basePoint_combination (z w : Point n) (a b : ℝ) :
    basePoint k (a • z + b • w) = a • basePoint k z + b • basePoint k w := by
  funext j
  by_cases hj : j = k
  · subst j
    simp [basePoint]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [basePoint]

theorem radius_concave : ConcaveOn ℝ (K.base k) (K.radius k) := by
  constructor
  · intro z hz w hw a b ha hb hsum
    change basePoint k (a • z + b • w) ∈ K.carrier
    rw [basePoint_combination]
    exact K.convex hz hw ha hb hsum
  · intro z hz w hw a b ha hb hsum
    unfold radius
    rw [basePoint_combination]
    exact (K.halfLength_concave k).2 hz hw ha hb hsum

theorem radius_ge_compact {s : ℝ} (hs : 0 ≤ s) :
    IsCompact {z ∈ K.base k | s ≤ K.radius k z} := by
  have he : {z ∈ K.base k | s ≤ K.radius k z} =
      K.base k ∩ ((fun z => update (basePoint k z) k s) ⁻¹' K.carrier) := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      refine ⟨hz, ?_⟩
      change s ∈ K.coordSection k (basePoint k z)
      rw [K.coordSection_eq_Icc k (K.coordSection_nonempty k hz)]
      exact ⟨(neg_nonpos.mpr (K.radius_nonneg k z)).trans hs, hz'⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨hz, K.le_halfLength k hz'⟩
  rw [he]
  refine (K.base_compact k).inter_right (K.compact.isClosed.preimage ?_)
  apply continuous_pi
  intro j
  by_cases hj : j = k
  · subst j
    simp only [update_self]
    exact continuous_const
  · simp only [update_of_ne hj]
    exact (continuous_apply j).comp (basePoint_continuous k)

/-- Multiplicative Brunn–Minkowski on compact sets implies log-concavity
of the distribution tail with respect to the intrinsic measure. -/
theorem radius_logConcave (hBM : BrunnMinkowski) :
    SectionLogConcave (sectionTail (volume.restrict (K.base k)) (K.radius k)) := by
  intro s t a b hs ht ha hb hab
  let L : ℝ → Set (Point n) := fun r => {z ∈ K.base k | r ≤ K.radius k z}
  have eq : ∀ r, sectionTail (volume.restrict (K.base k)) (K.radius k) r =
      volume.real (L r) := by
    intro r
    rw [sectionTail, measureReal_restrict_apply
      (measurableSet_le measurable_const (K.radius_measurable k)), inter_comm]
    rfl
  rw [eq, eq, eq, measureReal_def, measureReal_def, measureReal_def,
      ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  have hfin : volume (L (a*s+b*t)) ≠ ⊤ := (K.radius_ge_compact k
    (add_nonneg (mul_nonneg ha.le hs) (mul_nonneg hb.le ht))).measure_lt_top.ne
  apply ENNReal.toReal_mono hfin
  refine (hBM.compact (L s) (L t) (K.radius_ge_compact k hs) (K.radius_ge_compact k ht)
    a b ha hb hab).trans (measure_mono ?_)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hc := K.radius_concave k
  exact ⟨hc.1 hx.1 hy.1 ha.le hb.le hab,
    (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le)
      (mul_le_mul_of_nonneg_left hy.2 hb.le)).trans (hc.2 hx.1 hy.1 ha.le hb.le hab)⟩

/-- The measure of points lying on short sections, computed by Fubini. -/
theorem short_volume_eq (h : ℝ) :
    volume.real {x ∈ K.carrier | K.halfLength k x < h} =
    ∫ z in {z | K.radius k z < h}, 2 * K.radius k z ∂(volume.restrict (K.base k)) := by
  let S := {x | K.halfLength k x < h}
  let T := {z | K.radius k z < h}
  have hs : MeasurableSet S := measurableSet_lt (K.halfLength_measurable k) measurable_const
  have ht : MeasurableSet T := measurableSet_lt (K.radius_measurable k) measurable_const
  have hi : IntegrableOn (S.indicator (fun _ => (1 : ℝ))) K.carrier :=
    (integrable_indicator_iff hs).mpr
      ((integrableOn_const_iff (by finiteness)).mpr (Or.inr (by
        rw [Measure.restrict_apply' K.compact.measurableSet]
        exact lt_of_le_of_lt (measure_mono inter_subset_right) K.compact.measure_lt_top)))
  have he := (K.fubini_coordinate k hi).2
  have hslice : K.sliceIntegral k (S.indicator (fun _ => (1 : ℝ))) =
      T.indicator (fun z => 2 * K.radius k z) := by
    funext z
    have hu : ∀ t : ℝ, K.halfLength k (update (basePoint k z) k t) = K.radius k z :=
      fun t => by simp [halfLength, radius]
    by_cases hz : K.radius k z < h
    · simp [sliceIntegral, Set.indicator, S, T, hu, hz, coordSection_volume]
      rfl
    · simp [sliceIntegral, Set.indicator, S, T, hu, hz]
  rw [hslice, setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] at he
  rw [← integral_indicator ht]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    simp [Set.indicator, K.radius_outside k hz])]
  exact he

/-- Lemma 5.2 in the coordinates of the body. The only external input is
the multiplicative Brunn–Minkowski inequality for compact sets. The
dependence on the projected volume is kept explicit. -/
theorem radius_bounds (hBM : BrunnMinkowski) (hu : volume K.carrier = 1)
    {h β : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 ≤ β) (hb' : β < 1) :
    volume.real {z ∈ K.base k | K.radius k z < h} ≤ 2 * (volume.real (K.base k))^2 * h ∧
    volume.real {x ∈ K.carrier | K.halfLength k x < h} ≤ 4 * (volume.real (K.base k))^2 * h^2 ∧
    IntegrableOn (fun z => min (K.radius k z) 1 ^ (-β)) (K.base k) ∧
    (∫ z in K.base k, min (K.radius k z) 1 ^ (-β)) ≤
      volume.real (K.base k) + 4 * (volume.real (K.base k))^2 * (β / (1 - β)) ∧
    IntegrableOn (fun z => (min (K.radius k z) 1)⁻¹) {z ∈ K.base k | h ≤ K.radius k z} ∧
    (∫ z in {z ∈ K.base k | h ≤ K.radius k z}, (min (K.radius k z) 1)⁻¹) ≤
      volume.real (K.base k) + 4 * (volume.real (K.base k))^2 * Real.log (1/h) := by
  let : IsFiniteMeasure (volume.restrict (K.base k)) :=
    isFiniteMeasure_restrict.mpr (K.base_compact k).measure_lt_top.ne
  have hm := K.radius_measurable k
  have hi : Integrable (K.radius k) (volume.restrict (K.base k)) :=
    (K.radius_integral k).1.restrict
  have hn := K.radius_nonneg k
  have he := K.radius_normalization k hu
  have hl := K.radius_logConcave k hBM
  have h₁ := short_sections hm hi hn he hl hh
  have h₂ := short_sections_volume hm hi hn he hl hh
  have h₃ := short_sections_moment hm hi hn he hl hb hb'
  have h₄ := short_sections_log_moment hm hi hn he hl hh hh'
  rw [measureReal_restrict_apply (measurableSet_lt hm measurable_const), inter_comm] at h₁
  rw [K.short_volume_eq k]
  simp only [measureReal_restrict_apply_univ] at h₁ h₂ h₃ h₄
  have hm' : MeasurableSet {z | h ≤ K.radius k z} := measurableSet_le measurable_const hm
  simp only [IntegrableOn, Measure.restrict_restrict hm',
    inter_comm {z | h ≤ K.radius k z} (K.base k)] at h₄
  exact ⟨h₁, h₂, h₃.1, h₃.2, h₄.1, h₄.2⟩

end
end Unconditional.Body
