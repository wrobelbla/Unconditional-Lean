module

public import Unconditional.Statement.Compare

@[expose] public section

/- Integrability and representative independence before taking a real supremum.
   None of the estimates for the maximal operator are used here. -/
noncomputable section
namespace Compare
open MeasureTheory Set Article Unconditional Filter
open scoped ENNReal
variable {d : ℕ} {p : ℝ} {f g : X d → ℂ}

theorem body_integrals (hp : 1 ≤ p) (G : Body d)
    (hf : MemLp f (ENNReal.ofReal p) volume) (x : X d) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun y => f (x - t • y)) G.carrier volume := by
  exact ((affine_memLp hf x ht.ne').locallyIntegrable
    (ENNReal.one_le_ofReal.mpr hp)).integrableOn_isCompact G.compact

theorem affine_congr (h : f =ᵐ[volume] g) (x : X d) {t : ℝ} (ht : 0 < t) :
    (fun y => f (x - t • y)) =ᵐ[volume] (fun y => g (x - t • y)) := by
  have ha := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  exact (ha.comp (volume.quasiMeasurePreserving_smul ht.ne')).ae_eq_comp h

/-- Includes p = 1 in the sentence defining the averages. No common set in f is needed. -/
theorem law_integrals (hrep : BorellRepresentation) (hd : 0 < d)
    (L : Law d) (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, 0 < t → Integrable (fun y => f (x - t • y)) L.μ := by
  rcases hrep d hd L with he | ⟨k, _, _, ρ, M, _, hprob, _, hr, _, D, hj⟩
  · rw [he]
    exact ae_of_all _ fun _ _ _ => integrable_dirac (by simp)
  have hdom : densityLaw ρ ≤ ENNReal.ofReal M • (volume : Measure (X k)) := by
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal (hr y).2)
  let : IsProbabilityMeasure (densityLaw ρ) := hprob
  rw [← D.product.map_eq, hj.ae_map_iff]
  have hs := memLp_slices_ae (lt_of_lt_of_le zero_lt_one hp) (hf.comp_measurePreserving D.product)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with z hz
  intro t ht
  apply (D.subspace.integrable_comp_emb D.emb).mp
  change Integrable (fun y => f (D.join (z.1,z.2) - t • D.incl y)) (densityLaw ρ)
  simp_rw [D.translate]
  let u := fun y : X k => f (D.join (z.1, y))
  have hu : MemLp u (ENNReal.ofReal p) volume := hz
  exact ((affine_memLp hu z.2 ht.ne').of_measure_le_smul ENNReal.ofReal_ne_top hdom).integrable
    (ENNReal.one_le_ofReal.mpr hp)

/-- The null set of spatial points does not depend on the positive radius.
    This also works for representatives which are not Borel functions. -/
theorem law_inputs_congr (hrep : BorellRepresentation) (hd : 0 < d)
    (L : Law d) (h : f =ᵐ[volume] g) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, 0 < t →
      (fun y => f (x - t • y)) =ᵐ[L.μ] (fun y => g (x - t • y)) := by
  rcases hrep d hd L with he | ⟨k, _, _, ρ, _, _, _, _, _, _, D, hj⟩
  · rw [he]
    filter_upwards [h] with x hx
    intro t _
    simp [Filter.EventuallyEq, ae_dirac_eq, hx]
  have hac : densityLaw ρ ≪ volume := withDensity_absolutelyContinuous _ _
  rw [← D.product.map_eq, hj.ae_map_iff]
  have hs := Measure.ae_ae_eq_curry_of_prod (D.product.quasiMeasurePreserving.ae_eq_comp h)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with z hz
  intro t ht
  let a := fun u : X k => f (D.join (z.1, u))
  let b := fun u : X k => g (D.join (z.1, u))
  have hab : a =ᵐ[volume] b := hz
  have hh := hac.ae_eq (affine_congr hab z.2 ht)
  suffices hh' : ∀ᵐ y ∂(densityLaw ρ).map D.incl,
    f (D.join (z.1,z.2) - t • y) = g (D.join (z.1,z.2) - t • y) by
    rw [D.subspace.map_eq] at hh'
    exact hh'
  rw [D.emb.ae_map_iff]
  simp_rw [D.translate]
  exact hh

theorem law_congr (hrep : BorellRepresentation) (hd : 0 < d)
    (L : Law d) (h : f =ᵐ[volume] g) :
    maximal L.μ f =ᵐ[volume] maximal L.μ g := by
  filter_upwards [law_inputs_congr hrep hd L h] with x hx
  unfold maximal
  exact iSup_congr fun t => iSup_congr fun ht =>
    congrArg (fun z : ℂ => ‖z‖ₑ) (integral_congr_ae (hx t ht))
end Compare
end
