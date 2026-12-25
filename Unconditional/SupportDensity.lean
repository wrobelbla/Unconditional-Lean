module

public import Unconditional.Support

@[expose] public section

/-! Deriving the superlevel formulation from an upper semicontinuous
log-concave density. Equality of measures under sign changes is upgraded
to pointwise symmetry of the density. -/
noncomputable section
namespace Unconditional
open MeasureTheory Set Topology Bornology
open scoped ENNReal Pointwise
variable {d : ℕ}

structure LogDensity (L : Law d) (ρ : Point d → ℝ) : Prop where
  law : L.μ = densityLaw ρ
  nonneg : ∀ x, 0 ≤ ρ x
  usc : UpperSemicontinuous ρ
  logConcave : ∀ x y, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    ρ x ^ a * ρ y ^ b ≤ ρ (a • x + b • y)

/-- The only geometric classification input, for full-dimensional laws.
No symmetry of the chosen representative or geometry of levels is postulated. -/
def BorellDensity : Prop :=
  ∀ k : ℕ, 0 < k → ∀ N : Law k, FullDimension N → ∃ ρ, LogDensity N ρ

namespace LogDensity
variable {L : Law d} {ρ : Point d → ℝ} (h : LogDensity L ρ)

private theorem level_compact {S : Set (Point d)} (hc : Convex ℝ S) (hcl : IsClosed S)
    (hi : (interior S).Nonempty) (hf : volume S ≠ ⊤) : IsCompact S := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let A := (1 / 2 : ℝ) • Metric.ball z r
  have ha : 0 < volume A := (Metric.isOpen_ball.smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)).measure_pos
    volume (Set.Nonempty.image _ ⟨z, Metric.mem_ball_self hr⟩)
  obtain ⟨K, _, hK, hsmall⟩ := hcl.measurableSet.exists_isCompact_sdiff_lt hf ha.ne'
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨C,hC⟩ := Metric.isBounded_ball (x := z) (r := r) |>.exists_norm_le
  apply (isCompact_closedBall (0 : Point d) (2 * B + C)).of_isClosed_subset hcl
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlarge
  apply not_le_of_gt hsmall
  rw [← measure_preimage_add_right volume ((1/2 : ℝ) • x) (S \ K)]
  apply measure_mono
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨hc (hball hy) hx (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro hxy
  have h₁ := hB _ hxy
  have h₂ := norm_sub_le ((1/2:ℝ) • y + (1/2:ℝ) • x) ((1/2:ℝ) • y)
  rw [add_sub_cancel_left] at h₂
  change ‖(1/2:ℝ) • y + (1/2:ℝ) • x‖ ≤ B at h₁
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at h₂
  linarith [hC y hy]

include h

theorem level_convex {s : ℝ} (hs : 0 < s) : Convex ℝ {x | s ≤ ρ x} := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb he
  change s ≤ ρ _
  calc
    _ = s ^ a * s ^ b := by rw [← Real.rpow_add hs, he, Real.rpow_one]
    _ ≤ ρ x ^ a * ρ y ^ b := mul_le_mul (Real.rpow_le_rpow hs.le hx ha.le)
      (Real.rpow_le_rpow hs.le hy hb.le) (Real.rpow_nonneg hs.le _)
      (Real.rpow_nonneg (h.nonneg x) _)
    _ ≤ _ := h.logConcave x y a b ha hb he

theorem levelLower {s : ℝ} {S : Set (Point d)} (hm : MeasurableSet S)
    (hs : ∀ x ∈ S, s ≤ ρ x) :
    ENNReal.ofReal s * volume S ≤ L.μ S := by
  rw [h.law, densityLaw, withDensity_apply _ hm, ← setLIntegral_const]
  exact setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal (hs x hx)

theorem levelFinite {s : ℝ} (hs : 0 < s) : volume {x | s ≤ ρ x} ≠ ⊤ := by
  have hm : MeasurableSet {x | s ≤ ρ x} := (h.usc.isClosed_preimage s).measurableSet
  exact (ENNReal.lt_top_of_mul_ne_top_right
    ((h.levelLower (s := s) hm fun _ hx => hx).trans_lt (measure_lt_top _ _)).ne
    (ENNReal.ofReal_pos.mpr hs).ne').ne

theorem some_level : ∃ t : ℝ, 0 < t ∧ (interior {x | t ≤ ρ x}).Nonempty := by
  by_contra! H
  have hz (n : ℕ) : volume {x | 1 / ((n : ℝ) + 1) ≤ ρ x} = 0 := by
    have hc := (h.level_convex (by positivity : 0 < 1 / ((n : ℝ) + 1))).addHaar_frontier volume
    rw [frontier, H _ (by positivity), Set.sdiff_empty] at hc
    exact measure_mono_null subset_closure hc
  have he : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[volume] fun _ => 0 := by
    have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, ¬ 1 / ((n : ℝ) + 1) ≤ ρ x := by
      apply ae_all_iff.mpr
      intro n
      rw [ae_iff]
      simpa only [not_not] using hz n
    filter_upwards [hall] with x hx
    apply ENNReal.ofReal_of_nonpos
    by_contra! hx'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
    exact hx n hn.le
  have hh : L.μ univ = 0 := by
    rw [h.law, densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_congr_ae he, lintegral_zero]
  exact one_ne_zero (measure_univ.symm.trans hh)

/-- Every neighbourhood of x contains a nonempty open subset on which
the density stays above any fixed positive threshold strictly below ρ x. -/
theorem inside_level {s : ℝ} (hs : 0 < s) {x : Point d} (hx : s < ρ x)
    {U : Set (Point d)} (hu : IsOpen U) (hxu : x ∈ U) :
    (U ∩ interior {y | s ≤ ρ y}).Nonempty := by
  obtain ⟨t, ht, z, hz⟩ := h.some_level
  have hc : Continuous (fun a : ℝ => t ^ a * ρ x ^ (1-a)) :=
    (Real.continuous_const_rpow ht.ne').mul
      ((Real.continuous_const_rpow (hs.trans hx).ne').comp (continuous_const.sub continuous_id))
  have hs' : ∀ᶠ a : ℝ in 𝓝 0, s < t ^ a * ρ x ^ (1-a) :=
    Filter.Tendsto.eventually_const_lt (by simpa using hx) (hc.tendsto 0)
  have hc' : Continuous (fun a : ℝ => a • z + (1-a) • x) :=
    (continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul continuous_const)
  have hu' : ∀ᶠ a : ℝ in 𝓝 0, a • z + (1-a) • x ∈ U :=
    (hc'.tendsto 0).eventually (hu.eventually_mem (by simpa using hxu))
  have hall := ((hs'.and hu').and (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨a, ⟨⟨ha', hau⟩, ha₁⟩, ha⟩ := (hall.and self_mem_nhdsWithin).exists
  change 0 < a at ha
  have hopen : IsOpen ((fun y : Point d => y + (1-a) • x) ''
      (a • interior {y | t ≤ ρ y})) :=
    isOpenMap_add_right _ _ (isOpen_interior.smul₀ ha.ne')
  refine ⟨_, hau, interior_maximal ?_ hopen ⟨_, ⟨z,hz,rfl⟩,rfl⟩⟩
  rintro _ ⟨_, ⟨y,hy,rfl⟩,rfl⟩
  have ht' : t ≤ ρ y := by
    have hh := interior_subset hy
    exact hh
  exact ha'.le.trans ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le ht' ha.le)
    (Real.rpow_nonneg (h.nonneg x) (1-a))).trans
      (h.logConcave _ _ a (1-a) ha (sub_pos.mpr ha₁) (by linarith)))

theorem reflect_le (ε : Fin d → Bool) (x : Point d) :
    ρ x ≤ ρ (reflect ε x) := by
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  obtain ⟨s,hbs,hs⟩ := exists_between hb'
  have hs' := (h.nonneg _).trans_lt (hb.trans hbs)
  let U := (reflect ε) ⁻¹' (ρ ⁻¹' Iio b)
  have hu : IsOpen U := by
    refine (h.usc.isOpen_preimage b).preimage ?_
    apply continuous_pi
    intro i
    cases he : ε i
    · simpa [reflect, he] using (continuous_apply i : Continuous fun y : Point d => y i)
    · simpa [reflect, he] using (continuous_apply i : Continuous fun y : Point d => y i).neg
  let V := U ∩ interior {y | s ≤ ρ y}
  have ho : IsOpen V := hu.inter isOpen_interior
  have hp := ho.measure_pos volume (h.inside_level hs' hs hu hb)
  have hm := ho.measurableSet
  have hlo : ENNReal.ofReal s * volume V ≤ L.μ V := by
    apply h.levelLower hm
    intro y hy
    have hhy := interior_subset hy.2
    exact hhy
  have hf : volume V ≠ ⊤ := (ENNReal.lt_top_of_mul_ne_top_right
    (hlo.trans_lt (measure_lt_top _ _)).ne (ENNReal.ofReal_pos.mpr hs').ne').ne
  have hi : L.μ V ≤ ENNReal.ofReal b * volume V := by
    have eq : volume (reflect ε '' V) = volume V := by
      rw [congrFun (Set.image_eq_preimage_of_inverse (f := reflect ε) (g := reflect ε)
        (reflect_twice ε) (reflect_twice ε)) V,
        (reflect_preserves ε).measure_preimage_emb (reflectEquiv ε).measurableEmbedding]
    have hV : MeasurableSet (reflect ε '' V) :=
      (reflectEquiv ε).measurableEmbedding.measurableSet_image' hm
    rw [← L.signs ε V hm, ← eq, h.law, densityLaw,
      withDensity_apply _ hV,
      ← setLIntegral_const]
    apply setLIntegral_mono' hV
    rintro _ ⟨y,hy,rfl⟩
    exact ENNReal.ofReal_le_ofReal (show ρ (reflect ε y) < b from hy.1).le
  exact not_le_of_gt ((ENNReal.mul_lt_mul_iff_left hp.ne' hf).mpr
    ((ENNReal.ofReal_lt_ofReal_iff hs').mpr hbs)) (hlo.trans hi)

theorem reflect_eq (ε : Fin d → Bool) (x : Point d) :
    ρ (reflect ε x) = ρ x := by
  apply le_antisymm _ (h.reflect_le ε x)
  simpa only [reflect_twice] using h.reflect_le ε (reflect ε x)

theorem peak (x : Point d) : ρ x ≤ ρ 0 := by
  by_cases hx : 0 < ρ x
  · have hn : ρ x ≤ ρ (-x) := by
      simpa only [show reflect (d := d) (fun _ => true) x = -x by ext i; simp [reflect]] using h.reflect_le (fun _ => true) x
    have hc := (h.level_convex hx).midpoint_mem
      (show x ∈ {y | ρ x ≤ ρ y} from le_refl (ρ x)) (show -x ∈ {y | ρ x ≤ ρ y} from hn)
    simpa [midpoint_eq_smul_add] using hc
  · exact (not_lt.mp hx).trans (h.nonneg _)

theorem peak_pos : 0 < ρ 0 := by
  obtain ⟨t, ht, x, hx⟩ := h.some_level
  have htx := interior_subset hx
  exact ht.trans_le (le_trans htx (h.peak x))

theorem levels (s : ℝ) (hs : s ∈ Ioo (0:ℝ) (ρ 0)) :
    ∃ G : Body d, G.carrier = {x | s ≤ ρ x} := by
  have hc := h.level_convex hs.1
  have hi : (interior {x | s ≤ ρ x}).Nonempty := by
    obtain ⟨x, _, hx⟩ := h.inside_level hs.1 hs.2 isOpen_univ (Set.mem_univ _)
    exact ⟨x,hx⟩
  have hcl : IsClosed {x | s ≤ ρ x} := h.usc.isClosed_preimage s
  exact ⟨⟨_, level_compact hc hcl hi (h.levelFinite hs.1), hc, hi,
    fun ε x hx => le_trans hx (h.reflect_le ε x)⟩, rfl⟩

end LogDensity

theorem borellFull_of_density (H : BorellDensity) : BorellFull := by
  intro k hk N hN
  obtain ⟨ρ, h⟩ := H k hk N hN
  obtain ⟨t, ht, ht'⟩ := exists_between h.peak_pos
  obtain ⟨G₀, _⟩ := h.levels t ⟨ht, ht'⟩
  have hg (s : ℝ) : ∃ G : Body k, s ∈ Ioo (0:ℝ) (ρ 0) → G.carrier = {x | s ≤ ρ x} := by
    by_cases hs : s ∈ Ioo (0:ℝ) (ρ 0)
    · obtain ⟨G,hG⟩ := h.levels s hs
      exact ⟨G, fun _ => hG⟩
    · exact ⟨G₀,fun he => (hs he).elim⟩
  choose G hG using hg
  exact ⟨ρ, ρ 0, G, h.law, h.usc.measurable, fun x => ⟨h.nonneg x, h.peak x⟩, hG⟩

theorem borellRepresentation_of_density (H : BorellDensity) : BorellRepresentation :=
  borellRepresentation_of_full (borellFull_of_density H)

theorem law_of_body_of_density (H : BorellDensity) (h : BodyTheorem) : LawTheorem :=
  law_of_body (borellRepresentation_of_density H) h

theorem main_equivalence_of_density (hBM : BrunnMinkowski) (H : BorellDensity) :
    BodyTheorem ↔ LawTheorem :=
  main_equivalence hBM (borellRepresentation_of_density H)

end Unconditional
