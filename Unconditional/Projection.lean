module

public import Unconditional.Decay
public import Unconditional.SectionGeometry

@[expose] public section

/-!
# Coordinate projection bound

A positive section threshold gives an embedded rectangular slab of thickness
twice the threshold. Bobkov–Nazarov controls its volume. The short-section
estimate removes the threshold without differentiating a marginal density.
-/

open MeasureTheory Set Function

noncomputable section
namespace Unconditional.Body

variable {n : ℕ} (K : Body (n + 1)) (k : Fin (n + 1))


/-- The box [-s,s] × {z ∈ Gₖ | s ≤ gₖ(z)} fits inside the central slab. -/
theorem slab_lower_bound (s : ℝ) (hs : 0 ≤ s) :
    2 * s * sectionTail (volume.restrict (K.base k)) (K.radius k) s ≤
      (volume.restrict K.carrier).real {x : Point (n + 1) | |x k| ≤ s} := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Point n)))
      volume := (volume_preserving_piFinSuccAbove (fun _ => ℝ) k).symm
  let L : Set (Point n) := {z | s ≤ K.radius k z} ∩ K.base k
  let W : Set (Point (n + 1)) := {x | |x k| ≤ s} ∩ K.carrier
  have hsub : (Icc (-s) s ×ˢ L) ⊆ e ⁻¹' W := by
    rintro ⟨t, z⟩ ⟨ht, hz, hz'⟩
    change e (t, z) ∈ W
    rw [show e (t, z) = update (basePoint k z) k t from insert_eq_update k t z]
    constructor
    · simp only [mem_ofPred_eq, update_self, abs_le]
      exact ht
    · change t ∈ K.coordSection k (basePoint k z)
      rw [K.coordSection_eq_Icc k (K.coordSection_nonempty k hz')]
      exact Icc_subset_Icc (neg_le_neg hz) hz ht
  have hW : volume W ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) K.compact.measure_lt_top).ne
  have hv := he.measure_preimage_emb e.measurableEmbedding W
  have hb := ENNReal.toReal_mono (ne_of_eq_of_ne hv hW) (measure_mono hsub)
  rw [Measure.prod_prod, ENNReal.toReal_mul, hv] at hb
  have hI : (volume (Icc (-s) s)).toReal = 2 * s := by
    change volume.real (Icc (-s) s) = 2 * s
    rw [Real.volume_real_Icc_of_le (neg_le_self hs)]
    ring
  rw [hI] at hb
  rw [sectionTail, Measure.real, Measure.restrict_apply' (K.base_compact k).measurableSet,
    Measure.real, Measure.restrict_apply' K.compact.measurableSet]
  exact hb

theorem sectionTail_le_distribution (D : ℝ) (hBN : DistributionBounds D)
    (hK : Isotropic K) {s : ℝ} (hs : 0 < s) :
    sectionTail (volume.restrict (K.base k)) (K.radius k) s ≤ D := by
  have h := (hBN (n + 1) (Nat.succ_pos n) K hK {k} (fun _ => s) (fun _ => hs.le)).1
  simp at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * s by positivity)
  exact ((K.slab_lower_bound k s hs.le).trans h).trans_eq (by ring)

/-- The area of the orthogonal projection is at most the constant in
the Bobkov–Nazarov small-coordinate estimate. -/
theorem base_volume_le_of_tail (D : ℝ) (hBN : DistributionBounds D)
    (hK : Isotropic K)
    (hl : SectionLogConcave (sectionTail (volume.restrict (K.base k)) (K.radius k))) :
    volume.real (K.base k) ≤ D := by
  let μ : Measure (Point n) := volume.restrict (K.base k)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (K.base_compact k).measure_lt_top.ne
  rw [← measureReal_restrict_apply_univ]
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := 2 * (μ.real univ) ^ 2
  have hc : 0 < C + 1 := by unfold C; positivity
  let s := ε / (C + 1)
  have hs : 0 < s := div_pos hε hc
  have he : (C + 1) * s = ε := mul_div_cancel₀ _ hc.ne'
  have hu : μ.real {z | K.radius k z < s} ≤ C * s :=
    short_sections (μ := μ) (K.radius_measurable k) (K.radius_integral k).1.integrableOn
      (K.radius_nonneg k) (K.radius_normalization k hK.1) hl hs
  have hv : μ.real {z | s ≤ K.radius k z} ≤ D :=
    K.sectionTail_le_distribution k D hBN hK hs
  have hcov : {z | s ≤ K.radius k z} ∪ {z | K.radius k z < s} = univ :=
    eq_univ_of_forall fun z => le_or_gt s (K.radius k z)
  rw [← hcov]
  exact (measureReal_union_le _ _).trans (add_le_add hv (hu.trans (by linarith)))


/-- The uniform coordinate-projection bound from the distribution estimates. -/
theorem base_volume_le (D : ℝ) (hBN : DistributionBounds D) (hBM : BrunnMinkowski)
    (hK : Isotropic K) : volume.real (K.base k) ≤ D :=
  K.base_volume_le_of_tail k D hBN hK (K.radius_logConcave k hBM)

/-- The geometric hypotheses of the short-section Gaussian estimate for
the actual coordinate sections of an isotropic unconditional body. -/
theorem projection_geometry (D : ℝ) (hBN : DistributionBounds D) (hBM : BrunnMinkowski)
    (hK : Isotropic K) :
    Measurable (K.radius k) ∧ Integrable (K.radius k) (volume.restrict (K.base k)) ∧
    (∀ z, 0 ≤ K.radius k z) ∧ 2 * (∫ z in K.base k, K.radius k z) = 1 ∧
    SectionLogConcave (sectionTail (volume.restrict (K.base k)) (K.radius k)) ∧
    (volume.restrict (K.base k)).real univ ≤ D := by
  rw [measureReal_restrict_apply_univ]
  exact ⟨K.radius_measurable k, (K.radius_integral k).1.restrict, K.radius_nonneg k,
    K.radius_normalization k hK.1, K.radius_logConcave k hBM, K.base_volume_le k D hBN hBM hK⟩

/-- Lemma 5.2 with constants expressed entirely through the dimension-free
distribution parameter. The integration measures in the two moment
inequalities are intrinsic n-dimensional Lebesgue measure. -/
theorem uniform_radius_bounds (D : ℝ) (hBN : DistributionBounds D) (hBM : BrunnMinkowski)
    (hK : Isotropic K) {h β : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 ≤ β) (hb' : β < 1) :
    volume.real {z ∈ K.base k | K.radius k z < h} ≤ 2 * D^2 * h ∧
    volume.real {x ∈ K.carrier | K.halfLength k x < h} ≤ 4 * D^2 * h^2 ∧
    IntegrableOn (fun z => min (K.radius k z) 1 ^ (-β)) (K.base k) ∧
    (∫ z in K.base k, min (K.radius k z) 1 ^ (-β)) ≤ D + 4 * D^2 * (β / (1 - β)) ∧
    IntegrableOn (fun z => (min (K.radius k z) 1)⁻¹) {z ∈ K.base k | h ≤ K.radius k z} ∧
    (∫ z in {z ∈ K.base k | h ≤ K.radius k z}, (min (K.radius k z) 1)⁻¹) ≤
      D + 4 * D^2 * Real.log (1/h) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := K.radius_bounds k hBM hK.1 hh hh' hb hb'
  have hD := K.base_volume_le k D hBN hBM hK
  have hsq := pow_le_pow_left₀ measureReal_nonneg hD 2
  have hfour := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 4 by norm_num)
  have he := Real.log_nonneg ((one_le_div hh).mpr hh')
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num)) hh.le),
    h₂.trans (mul_le_mul_of_nonneg_right hfour (sq_nonneg h)), h₃,
    h₄.trans (add_le_add hD (mul_le_mul_of_nonneg_right hfour
      (div_nonneg hb (sub_pos.mpr hb').le))), h₅,
    h₆.trans (add_le_add hD (mul_le_mul_of_nonneg_right hfour he))⟩

end Unconditional.Body
