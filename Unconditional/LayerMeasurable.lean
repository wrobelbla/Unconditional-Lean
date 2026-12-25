module

public import Unconditional.Measurable
public import Unconditional.Mixture
public import Unconditional.DensityContinuity
public import Unconditional.LayerCake

@[expose] public section

namespace Unconditional
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section

variable {d : ℕ}

def completedLayers (G : ℝ → Body d) (M s : ℝ) : Body d :=
  if s ∈ Set.Ioo 0 M then G s else G 0

theorem completedLayers_eq {ρ : Point d → ℝ} {M : ℝ} (G : ℝ → Body d)
    (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y}) :
    ∀ s ∈ Set.Ioo 0 M, (completedLayers G M s).carrier = {y | s ≤ ρ y} := by
  intro s hs
  rw [completedLayers, ite_eq_left hs, hG s hs]

/-- Joint measurability of membership in the level sets, with a fixed
body at parameters outside the open interval of levels. -/
theorem measurableSet_layers {ρ : Point d → ℝ} {M : ℝ} (hm : Measurable ρ)
    (G : ℝ → Body d) (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y}) :
    MeasurableSet {z : ℝ × Point d | z.2 ∈ (completedLayers G M z.1).carrier} := by
  have he : {z : ℝ × Point d | z.2 ∈ (completedLayers G M z.1).carrier} =
      (Prod.fst ⁻¹' Set.Ioo 0 M ∩ {z | z.1 ≤ ρ z.2}) ∪
      ((Prod.fst ⁻¹' Set.Ioo 0 M)ᶜ ∩ Prod.snd ⁻¹' (G 0).carrier) := by
    ext z
    by_cases hz : z.1 ∈ Set.Ioo 0 M
    · simp only [Set.mem_ofPred, completedLayers, ite_true, hG _ hz,
        Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, hz,
        not_true_eq_false, false_and, true_and, or_false]
    · simp only [Set.mem_ofPred, completedLayers, ite_false,
        Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, hz,
        not_false_eq_true, false_and, true_and, false_or]
  rw [he]
  have hi : MeasurableSet ((Prod.fst : ℝ × Point d → ℝ) ⁻¹' Set.Ioo 0 M) :=
    measurable_fst measurableSet_Ioo
  exact (hi.inter (measurableSet_le measurable_fst (hm.comp measurable_snd))).union
    (hi.compl.inter (measurable_snd (G 0).compact.measurableSet))

/-- A measurable membership relation suffices for joint measurability of
the normalized averages of a measurable function. -/
theorem measurable_avg_graph {S : Type*} [MeasurableSpace S] (G : S → Body d)
    (hG : MeasurableSet {z : S × Point d | z.2 ∈ (G z.1).carrier})
    {f : Point d → ℂ} (hf : Measurable f) (t : ℝ) :
    Measurable (fun z : Point d × S => avg (G z.2).uniform f t z.1) := by
  have hvol : Measurable (fun s => volume (G s).carrier) :=
    measurable_measure_prodMk_left hG
  have hmask : MeasurableSet {z : (Point d × S) × Point d | z.2 ∈ (G z.1.2).carrier} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hG
  have hnum : Measurable (fun z : (Point d × S) × Point d =>
      f (z.1.1 - t • z.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.const_smul t))
  have hi := ((hnum.indicator hmask).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  simp_rw [avg_uniform, ← integral_indicator (G _).compact.measurableSet]
  exact ((hvol.comp measurable_snd).ennreal_toReal.inv).smul hi

theorem measurable_avg_layers {ρ : Point d → ℝ} {M : ℝ} (hm : Measurable ρ)
    (G : ℝ → Body d) (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})
    {f : Point d → ℂ} (hf : AEStronglyMeasurable f volume) {t : ℝ} (ht : 0 < t) :
    Measurable (fun z : Point d × ℝ => avg (completedLayers G M z.2).uniform f t z.1) := by
  have he (z : Point d × ℝ) :=
    (completedLayers G M z.2).avg_congr_ae hf.ae_eq_mk z.1 ht
  simp_rw [he]
  exact measurable_avg_graph _ (measurableSet_layers hm G hG)
    hf.stronglyMeasurable_mk.measurable t

set_option maxHeartbeats 600000 in
theorem measurable_maximal_layers {ρ : Point d → ℝ} {M : ℝ} (hm : Measurable ρ)
    (G : ℝ → Body d) (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Point d → ℂ} (hf : MemLp f p volume) :
    Measurable (fun z : Point d × ℝ => maximal (completedLayers G M z.2).uniform f z.1) :=
  measurable_maximal_family (Z := Point d × ℝ) (d := d) (f := f) (fun z => (completedLayers G M z.2).uniform) Prod.fst
    (fun z _ ht => (completedLayers G M z.2).continuousAt_avg hp hf z.1 ht)
    (fun _ hq => measurable_avg_layers hm G hG hf.aestronglyMeasurable hq)

/-- At every positive radius the layer representation also gives Borel
measurability in the centre. This uses the a.e. representative of f. -/
theorem measurable_densityLaw_avg {ρ : Point d → ℝ} {M p : ℝ}
    [IsProbabilityMeasure (densityLaw ρ)] (hm : Measurable ρ)
    (hr : ∀ y, ρ y ∈ Set.Icc (0 : ℝ) M)
    (G : ℝ → Body d) (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})
    (hp : 1 < p) {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    {t : ℝ} (ht : 0 < t) : Measurable (avg (densityLaw ρ) f t) := by
  let := levelLaw_probability hm hr
  let H := completedLayers G M
  have he : avg (densityLaw ρ) f t = fun x => ∫ s, avg (H s).uniform f t x ∂levelLaw ρ M :=
    funext fun x => avg_densityLaw hm hr H (completedLayers_eq G hG) f hf hp x t ht
  rw [he]
  exact ((measurable_avg_layers hm G hG hf.aestronglyMeasurable ht).stronglyMeasurable.integral_prod_right'
    (ν := levelLaw ρ M)).measurable

set_option maxHeartbeats 600000 in
/-- For bounded measurable probability densities with unconditional
convex superlevel sets, the constant is unchanged. -/
theorem strongBound_densityLaw {ρ : Point d → ℝ} {M p C : ℝ}
    [IsProbabilityMeasure (densityLaw ρ)] (hm : Measurable ρ)
    (hr : ∀ y, ρ y ∈ Set.Icc (0 : ℝ) M)
    (G : ℝ → Body d) (hG : ∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})
    (hp : 1 < p) (hbody : ∀ B : Body d, StrongBound p C B.uniform) :
    StrongBound p C (densityLaw ρ) := by
  let := levelLaw_probability hm hr
  let H := completedLayers G M
  refine strongBound_of_mixture (ν := levelLaw ρ M) hp.le H (fun s => hbody (H s)) ?_
  intro f hf
  have ha (x : Point d) (t : ℝ) (ht : 0 < t) :=
    avg_densityLaw hm hr H (completedLayers_eq G hG) f hf hp x t ht
  refine ⟨?_, measurable_maximal_layers hm G hG (ENNReal.one_le_ofReal.mpr hp.le) hf,
    ae_of_all _ ha⟩
  have hc (x : Point d) (t : ℝ) (ht : 0 < t) :
      ContinuousAt (fun r => avg (densityLaw ρ) f r x) t :=
    density_continuousAt hm hr G hG hp hf x ht
  exact (measurable_maximal_of_rat hc
    (fun _ hq => measurable_densityLaw_avg hm hr G hG hp hf hq)).aestronglyMeasurable

end
end Unconditional
