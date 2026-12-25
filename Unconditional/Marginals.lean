module

public import Unconditional.Decay
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-! Proposition 2.2. The only facts used about the density of a marginal
are its symmetry, the midpoint inequality at zero, and the bound there.
The upper-tail estimate is kept as a separate Bobkov–Nazarov input. -/

noncomputable section
namespace Unconditional
open Finset MeasureTheory
open scoped ENNReal

variable {d : ℕ}

def coordinatesOn (J : Finset (Fin d)) (x : Point d) : J → ℝ := fun i => x i.val

/-- Symmetry and midpoint log-concavity imply the required global bound. -/
theorem marginal_le_origin {V : Type*} [Zero V] [Neg V] (ρ : V → ℝ)
    (h₀ : 0 ≤ ρ 0) (he : ∀ x, ρ (-x) = ρ x)
    (hm : ∀ x, ρ x * ρ (-x) ≤ ρ 0 ^ 2) (x : V) : ρ x ≤ ρ 0 := by
  have hx := hm x
  rw [he x, ← sq] at hx
  exact le_of_sq_le_sq hx h₀

/-- Small slabs, with no restriction on the dimension of the marginal. -/
theorem marginal_box_bound (μ : Measure (Point d)) (J : Finset (Fin d))
    (ρ : (J → ℝ) → ℝ)
    (hμ : μ.map (coordinatesOn J) = volume.withDensity (fun y => ENNReal.ofReal (ρ y)))
    {D : ℝ} (hD : 0 < D) (hρ : ∀ y, ρ y ≤ D ^ J.card)
    (u : Point d) (hu : ∀ i, 0 ≤ u i) :
    μ.real (⋂ i ∈ J, {x : Point d | |x i| ≤ u i}) ≤ ∏ i ∈ J, 2 * D * u i := by
  let a := coordinatesOn J u
  have ha : -a ≤ a := fun i => neg_le_self (hu i.val)
  have hc : Measurable (coordinatesOn J) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have he : (⋂ i ∈ J, {x : Point d | |x i| ≤ u i}) =
      coordinatesOn J ⁻¹' Set.Icc (-a) a := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, abs_le, Set.mem_preimage,
      Set.mem_Icc, Pi.le_def, Pi.neg_apply, a, coordinatesOn]
    exact ⟨fun h => ⟨fun i => (h i.val i.property).1, fun i => (h i.val i.property).2⟩,
      fun h i hi => ⟨h.1 ⟨i,hi⟩, h.2 ⟨i,hi⟩⟩⟩
  rw [he, measureReal_def, ← Measure.map_apply hc measurableSet_Icc, hμ,
    withDensity_apply _ measurableSet_Icc]
  have hb : (∫⁻ y in Set.Icc (-a) a, ENNReal.ofReal (ρ y)) ≤
      ENNReal.ofReal (D ^ J.card) * volume (Set.Icc (-a) a) := by
    rw [← setLIntegral_const]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hρ y)
  apply (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    isCompact_Icc.measure_lt_top.ne) hb).trans_eq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.volume_Icc_pi_toReal ha,
    univ_eq_attach J, ← prod_const (s := J) D, ← prod_attach J (fun _ => D),
    ← prod_mul_distrib, ← prod_attach J (fun i => 2 * D * u i)]
  apply prod_congr rfl
  intro i _
  simp only [Pi.neg_apply, a, coordinatesOn]
  ring

/-- Geometric inputs for the first part of Proposition 2.2, with D already
incorporating the universal lower bound on the isotropic constant. -/
def MarginalPeaks (D : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G → ∀ J : Finset (Fin d),
    ∃ ρ : (J → ℝ) → ℝ,
      (volume.restrict G.carrier).map (coordinatesOn J) =
        volume.withDensity (fun y => ENNReal.ofReal (ρ y)) ∧
      0 ≤ ρ 0 ∧ (∀ x, ρ (-x) = ρ x) ∧ (∀ x, ρ x * ρ (-x) ≤ ρ 0 ^ 2) ∧ ρ 0 ≤ D ^ J.card

def JointUpperTail : Prop :=
  ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G → ∀ J : Finset (Fin d),
    ∀ u : Point d, (∀ i, 0 ≤ u i) →
    (volume.restrict G.carrier).real (⋂ i ∈ J, {x : Point d | u i ≤ |x i|}) ≤
      Real.exp (-(2 / Real.sqrt 6) * ∑ i ∈ J, u i)

theorem distribution_of_marginals {D : ℝ} (hD : 0 < D)
    (hm : MarginalPeaks D) (ht : JointUpperTail) : DistributionBounds D := by
  intro d hd G hG J u hu
  obtain ⟨ρ, hμ, h₀, he, hmid, hpeak⟩ := hm d hd G hG J
  exact ⟨marginal_box_bound _ J ρ hμ hD
    (fun y => (marginal_le_origin ρ h₀ he hmid y).trans hpeak) u hu,
    ht d hd G hG J u hu⟩

end Unconditional
