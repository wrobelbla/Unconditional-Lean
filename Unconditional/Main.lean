module

public import Unconditional.First
public import Unconditional.Second
public import Unconditional.Laws
public import Unconditional.Approximation
public import Unconditional.Normalize
public import Unconditional.Exponents
public import Unconditional.Dyadic

@[expose] public section

/-!
# Conditional deduction of Theorems 1.1 and 1.2

The arguments below are implications. In particular, this file does not
supply an inhabitant of `AnalyticInputs`. Its fields and the two geometric
inputs name the remaining mathematical obligations.

The dyadic input is formulated for the approximants themselves, using
finite positive rational radii. Interpolation gives the exponent
−(1−θ)/2 + θε from the L² estimate and a subpower L^q estimate.
The geometric summation, the limiting arguments, the transformations of
coordinates, and the extension to p ≥ 2 are proved below or in the imports.
-/

noncomputable section
namespace Unconditional
open MeasureTheory
open scoped ENNReal

/-- Precisely the analytic inputs used after the distribution estimates. -/
structure AnalyticInputs (F : Operators) : Prop where
  realizes : Realizes F
  linear : LinearEstimate F
  interpolation : Interpolates F
  boundary : BoundaryInputs F
  dyadic : DyadicInput F

theorem subpower_from_inputs {D : ℝ} (hD : 0 < D) (hBN : DistributionBounds D)
    {F : Operators} (h : AnalyticInputs F) (p : ℝ) (hp : 1 < p) (hp₂ : p < 2) :
    Subpower F p :=
  subpower_of_estimates F h.linear (firstL2_of_distribution D hD hBN) h.interpolation
    (second_of_boundary F h.boundary) p hp hp₂

theorem finite_le_radii {d : ℕ} (G : Body d) (f : Point d → ℂ) (S : Finset ℚ)
    (x : Point d) :
    finiteMaximal G.uniform f S x ≤ ⨆ r : Radii S, ‖avg G.uniform f (r.val : ℝ) x‖ₑ :=
  iSup_le fun q => iSup_le fun hq => iSup_le fun ht =>
    le_iSup_of_le (⟨q, hq, ht⟩ : Radii S) le_rfl

/-- Reduction to isotropic bodies and to finite radius families, with
no dependence of the final constant on either the body or the dimension. -/
theorem body_of_subpower {F : Operators} (hreal : Realizes F)
    (hdy : DyadicInput F) (hsub : ∀ q : ℝ, 1 < q → q < 2 → Subpower F q) :
    BodyTheorem := by
  apply bodyTheorem_of_below_two (fun _ _ G _ hp _ hf =>
    (G.measurable_maximal (ENNReal.one_le_ofReal.mpr hp.le) hf).aestronglyMeasurable)
  intro p hp hp₂
  obtain ⟨q, θ, hq, hqp, hθ, hθ', heq, _⟩ := interpolation_parameters hp hp₂
  let ε := (1 - θ) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr hθ') (by norm_num)
  let b := (2 : ℝ) ^ (-(1 - θ) / 2 + θ * ε)
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb' : b < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    have hθε := mul_lt_of_lt_one_left he hθ'
    dsimp [ε] at hθε ⊢
    linarith
  obtain ⟨A, hA, H⟩ := dyadic_bounds hdy hreal p q θ hq hqp hp₂ hθ hθ' heq
    (hsub q hq (hqp.trans hp₂)) ε he
  refine ⟨A * (1 - b)⁻¹, mul_pos hA (inv_pos.mpr (sub_pos.mpr hb')), ?_⟩
  have hiso : ∀ i : Index, StrongBound p (A * (1 - b)⁻¹) i.G.uniform := by
    intro i
    let ν := scoreMeasure i.d 1
    apply (i.G.strongBound_iff_finite hp.le).mpr
    intro f hf S
    obtain ⟨g, hm, hn, hdom⟩ := H i f hf S
    have hs := dyadic_summation hp.le hA.le hb.le hb' (eLpNorm f (ENNReal.ofReal p) volume)
      g hm hn (fun (r : Radii S) x n => smoothAvg i.G ν f n (r.val : ℝ) x)
      (fun r x => avg i.G.uniform f (r.val : ℝ) x)
      (fun r => i.G.measurable_avg_of_ae hf.aestronglyMeasurable r.property.2)
      (fun r x => tendsto_smoothAvg i.G ν hp f hf r.property.2 x) hdom
    apply le_trans _ hs
    exact eLpNorm_mono_eNorm (i.G.measurable_finiteMaximal hf.aestronglyMeasurable S).aestronglyMeasurable fun x => by
      simp only [eNorm_eq_self]
      exact finite_le_radii i.G f S x
  intro d hd G
  obtain ⟨H', e, he', hH'⟩ := G.exists_isotropic hd
  exact (G.strongBound_iff_image H' e he').mpr (hiso ⟨d,hd,H',hH'⟩)

/-- Theorem 1.1 conditional on the displayed geometric and analytic inputs. -/
theorem body_from_inputs {D : ℝ} (hD : 0 < D) (hBN : DistributionBounds D)
    {F : Operators} (h : AnalyticInputs F) : BodyTheorem :=
  body_of_subpower h.realizes h.dyadic (subpower_from_inputs hD hBN h)

/-- Theorem 1.2 conditional on the same inputs and the density classification. -/
theorem law_from_inputs {D : ℝ} (hD : 0 < D) (hBN : DistributionBounds D)
    {F : Operators} (h : AnalyticInputs F) (hrep : BorellRepresentation) : LawTheorem :=
  law_of_body hrep (body_from_inputs hD hBN h)

end Unconditional
