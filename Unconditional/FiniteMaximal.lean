module

public import Unconditional.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Reduction to finite sets of rational radii

An estimate for every finite set of rational radii passes to all positive
real radii with the same constant. No dimension-dependent cover or mesh
is needed. The input may be any Lᵖ representative.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Unconditional

variable {d : ℕ}

def finiteMaximal (μ : Measure (Point d)) (f : Point d → ℂ) (S : Finset ℚ)
    (x : Point d) : ℝ≥0∞ :=
  ⨆ q ∈ S, ⨆ (_ : 0 < (q : ℝ)), ‖avg μ f q x‖ₑ

theorem finiteMaximal_mono (μ : Measure (Point d)) (f : Point d → ℂ) :
    Monotone (finiteMaximal μ f) := by
  intro S T h x
  exact iSup_le fun q => iSup_le fun hq =>
    le_iSup_of_le q (le_iSup_of_le (h hq) le_rfl)

theorem finiteMaximal_le_maximal (μ : Measure (Point d)) (f : Point d → ℂ) (S : Finset ℚ) :
    finiteMaximal μ f S ≤ maximal μ f := by
  intro x
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun hq => avg_le_maximal μ f hq x

private theorem iSup_rpow {ι : Type*} (u : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, u i) ^ p = ⨆ i, (u i) ^ p :=
  (ENNReal.orderIsoRpow p hp).map_iSup u

private theorem eLpNorm_real_index {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u : X → ℝ≥0∞} {p : ℝ} (hp : 0 < p) (hu : Measurable u) :
    eLpNorm u (ENNReal.ofReal p) ν = (∫⁻ x, (u x) ^ p ∂ν) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  rfl

namespace Body

variable (G : Body d) {f : Point d → ℂ}

theorem measurable_finiteMaximal (hf : AEStronglyMeasurable f volume) (S : Finset ℚ) :
    Measurable (finiteMaximal G.uniform f S) :=
  Measurable.iSup fun _ => Measurable.iSup fun _ => Measurable.iSup fun hq =>
    (G.measurable_avg_of_ae hf hq).eNorm

theorem maximal_eq_iSup_finite {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume)
    (x : Point d) : maximal G.uniform f x = ⨆ S : Finset ℚ, finiteMaximal G.uniform f S x := by
  refine le_antisymm ?_ (iSup_le fun S => finiteMaximal_le_maximal _ _ S x)
  rw [maximal_eq_iSup_rat (fun t ht => G.continuousAt_avg hp hf x ht)]
  apply iSup_le
  intro q
  exact le_iSup_of_le ({q} : Finset ℚ) (le_iSup_of_le q
    (le_iSup_of_le (Finset.mem_singleton_self q) le_rfl))

theorem maximal_norm_eq_iSup_finite {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (maximal G.uniform f) (ENNReal.ofReal p) volume =
      ⨆ S : Finset ℚ, eLpNorm (finiteMaximal G.uniform f S) (ENNReal.ofReal p) volume := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hpe : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let U := fun S : Finset ℚ => fun x => (finiteMaximal G.uniform f S x) ^ p
  have hm : ∀ S, Measurable (U S) := fun S =>
    ENNReal.continuous_rpow_const.measurable.comp
      (G.measurable_finiteMaximal hf.aestronglyMeasurable S)
  have hmono : Monotone U := fun _ _ h x =>
    ENNReal.rpow_le_rpow (finiteMaximal_mono G.uniform f h x) hp'.le
  have he : (fun x => (maximal G.uniform f x) ^ p) = fun x => ⨆ S, U S x := by
    funext x
    rw [G.maximal_eq_iSup_finite hpe hf, iSup_rpow _ hp']
  rw [eLpNorm_real_index hp' (G.measurable_maximal hpe hf)]
  simp_rw [fun S => eLpNorm_real_index (ν := (volume : Measure (Point d))) hp'
    (G.measurable_finiteMaximal hf.aestronglyMeasurable S)]
  rw [he, lintegral_iSup_directed_of_measurable hm hmono.directed_le,
    iSup_rpow _ (one_div_pos.mpr hp')]

theorem maximal_bound_of_finite {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) volume) {B : ℝ≥0∞}
    (hB : ∀ S : Finset ℚ, eLpNorm (finiteMaximal G.uniform f S) (ENNReal.ofReal p) volume ≤ B) :
    eLpNorm (maximal G.uniform f) (ENNReal.ofReal p) volume ≤ B := by
  rw [G.maximal_norm_eq_iSup_finite hp hf]
  exact iSup_le hB


/-- The finite-family formulation is equivalent to the full operator bound,
with no losses in C. -/
theorem strongBound_iff_finite {p C : ℝ} (hp : 1 ≤ p) :
    StrongBound p C G.uniform ↔
      ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume → ∀ S : Finset ℚ,
        eLpNorm (finiteMaximal G.uniform f S) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  constructor
  · intro fbound g hg S
    apply (le_iSup (fun T => eLpNorm (finiteMaximal G.uniform g T)
      (ENNReal.ofReal p) volume) S).trans
    rw [← G.maximal_norm_eq_iSup_finite hp hg]
    exact (fbound g hg).2
  · intro h g hg
    have hpe : 1 ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    exact ⟨(G.measurable_maximal hpe hg).aestronglyMeasurable,
      G.maximal_bound_of_finite hp hg (h g hg)⟩

end Body

end Unconditional
