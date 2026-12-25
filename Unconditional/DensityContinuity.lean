module

public import Unconditional.LayerCake
public import Unconditional.Measurable
public import Unconditional.Affine

@[expose] public section

noncomputable section
namespace Unconditional
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise

variable {d : ℕ} {ρ : Point d → ℝ} {M p : ℝ}

/-- A point of discontinuity lies on the boundary of some rational
superlevel set. This uses the literal level sets of the chosen version
of ρ, not a continuity assumption on a density representative. -/
theorem density_continuous_ae (hr : ∀ y, ρ y ∈ Icc (0 : ℝ) M)
    (G : ℝ → Body d) (hG : ∀ s ∈ Ioo 0 M, (G s).carrier = {y | s ≤ ρ y}) :
    ∀ᵐ y ∂volume, ContinuousAt ρ y := by
  have hn : ∀ᵐ y ∂volume, ∀ q : ℚ, y ∉ frontier (G q).carrier := by
    refine ae_all_iff.mpr (fun q => ?_)
    simpa [ae_iff] using (G q).convex.addHaar_frontier volume
  filter_upwards [hn] with y hy
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    by_cases ha' : a < 0
    · exact Eventually.of_forall fun z => lt_of_lt_of_le ha' (hr z).1
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha
    have hqM : (q : ℝ) ∈ Ioo 0 M :=
      ⟨lt_of_le_of_lt (not_lt.mp ha') hq, lt_of_lt_of_le hq' (hr y).2⟩
    have hm : y ∈ (G q).carrier := by rw [hG _ hqM]; exact hq'.le
    have hi : y ∈ interior (G q).carrier :=
      by_contra fun h => hy q ⟨subset_closure hm, h⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with z hz
    rw [hG _ hqM] at hz
    exact hq.trans_le hz
  · intro b hb
    by_cases hb' : M < b
    · exact Eventually.of_forall fun z => lt_of_le_of_lt (hr z).2 hb'
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hb
    have hqM : (q : ℝ) ∈ Ioo 0 M :=
      ⟨lt_of_le_of_lt (hr y).1 hq, lt_of_lt_of_le hq' (not_lt.mp hb')⟩
    have hm : y ∉ (G q).carrier := by
      rw [hG _ hqM]
      exact not_le.mpr hq
    filter_upwards [(G q).compact.isClosed.isOpen_compl.mem_nhds hm] with z hz
    rw [hG _ hqM] at hz
    have hlt : ρ z < (q : ℝ) := lt_of_not_ge hz
    exact hlt.trans hq'

/-- Moving from y towards the origin can only increase the density. -/
theorem density_smul_le (hr : ∀ y, ρ y ∈ Icc (0 : ℝ) M)
    (G : ℝ → Body d) (hG : ∀ s ∈ Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})
    (y : Point d) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ρ y ≤ ρ (c • y) := by
  apply le_of_not_gt
  intro h
  obtain ⟨s, hs, hs'⟩ := exists_between h
  have hsM : s ∈ Ioo 0 M := ⟨lt_of_le_of_lt (hr _).1 hs, hs'.trans_le (hr _).2⟩
  have hy : y ∈ (G s).carrier := by rw [hG _ hsM]; exact hs'.le
  have hz := (G s).convex.smul_mem_of_zero_mem (G s).zero_mem hy hc
  rw [hG _ hsM] at hz
  exact (not_le.mpr hs) hz

/-- After changing variables only the density depends on the radius
inside the integral. The resulting kernels are locally dominated by
the one at the doubled radius, before the Jacobian factor. -/
theorem density_continuousAt [IsProbabilityMeasure (densityLaw ρ)]
    (hm : Measurable ρ) (hr : ∀ y, ρ y ∈ Set.Icc (0 : ℝ) M)
    (G : ℝ → Body d) (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})
    (hp : 1 < p) {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (x : Point d) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun r => avg (densityLaw ρ) f r x) t := by
  let F := fun (r : ℝ) (y : Point d) => ρ (r⁻¹ • y) • f (x-y)
  have hd : Measurable (fun y => ENNReal.ofReal (ρ y)) := hm.ennreal_ofReal
  have hfin : ∀ᵐ y ∂volume, ENNReal.ofReal (ρ y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi : ∀ r : ℝ, 0 < r → Integrable (F r) volume := by
    intro r hr'
    have h := (affine_integrable f hf hp ρ hm (fun y => (hr y).2)
      (show IsProbabilityMeasure (densityLaw ρ) from inferInstance) x r hr').2
    have hu := (integrable_withDensity_iff_integrable_smul' hd hfin).mp h
    apply (integrable_comp_smul_iff volume (F r) hr'.ne').mp
    simpa only [F, inv_smul_smul₀ hr'.ne', ENNReal.toReal_ofReal (hr _).1] using hu
  have hc : ContinuousAt (fun r => ∫ y, F r y ∂volume) t := by
    refine continuousAt_of_dominated ?_ ?_ (hi (2*t) (by linarith)).norm ?_
    · filter_upwards [lt_mem_nhds ht] with r hr'
      exact (hi r hr').aestronglyMeasurable
    · filter_upwards [lt_mem_nhds ht, gt_mem_nhds (show t < 2*t by linarith)] with r hr' hr''
      filter_upwards with y
      have ha : (2*t)⁻¹ * r ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [mul_comm, ← div_eq_mul_inv]
        exact (div_le_one (by linarith : 0 < 2*t)).mpr hr''.le
      have he := density_smul_le hr G hG (r⁻¹ • y) ha
      rw [mul_smul, smul_inv_smul₀ hr'.ne'] at he
      simp only [F, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr _).1]
      exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
    · filter_upwards [(volume.quasiMeasurePreserving_smul (inv_ne_zero ht.ne')).ae
        (density_continuous_ae hr G hG)] with y hy
      have hs : ContinuousAt (fun r : ℝ => r⁻¹ • y) t :=
        (continuousAt_id.inv₀ ht.ne').smul continuousAt_const
      have hy' : ContinuousAt (fun r : ℝ => ρ (r⁻¹ • y)) t := by
        exact Tendsto.comp (f := fun r : ℝ => r⁻¹ • y) (g := ρ) hy hs
      exact hy'.smul continuousAt_const
  have hJ : ContinuousAt (fun r : ℝ => (r ^ Module.finrank ℝ (Point d))⁻¹) t :=
    (continuousAt_id.pow _).inv₀ (pow_ne_zero _ ht.ne')
  apply (hJ.smul hc).congr
  filter_upwards [lt_mem_nhds ht] with r hr'
  change (r ^ Module.finrank ℝ (Point d))⁻¹ • (∫ y, F r y) = _
  rw [avg, densityLaw, integral_withDensity_eq_integral_toReal_smul hd hfin,
    ← volume.integral_comp_smul_of_nonneg (F r) r (hR := hr'.le)]
  simp only [F, inv_smul_smul₀ hr'.ne', ENNReal.toReal_ofReal (hr _).1]

end Unconditional
end
