module

public import Unconditional.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ComplexConjugate

noncomputable section
namespace Unconditional
variable {d : ℕ}


/-- Variance of the Gaussian of density exp(-πx²). -/
def heatVariance : ℝ≥0 := ⟨(2 * π)⁻¹, by positivity⟩

theorem heatVariance_pos : 0 < heatVariance := by
  change (0 : ℝ) < (2 * π)⁻¹
  positivity

theorem heat_density (x : ℝ) :
    gaussianPDFReal 0 heatVariance x = exp (-π * x ^ 2) := by
  have hp := pi_pos
  rw [gaussianPDFReal, sub_zero, show (heatVariance : ℝ) = (2 * π)⁻¹ from rfl,
    mul_inv_cancel₀ (by positivity), Real.sqrt_one, inv_one, one_mul]
  congr 1
  field_simp

/-- Independent copies of X / R with X of density exp(-πx²). -/
def scoreLine (R : ℝ) : Measure ℝ :=
  gaussianReal 0 (⟨(R⁻¹)^2, sq_nonneg _⟩ * heatVariance)

theorem scoreLine_map (R : ℝ) :
    scoreLine R = (gaussianReal 0 heatVariance).map (fun x => R⁻¹ * x) := by
  rw [gaussianReal_map_const_mul, mul_zero]
  rfl

instance scoreLine_prob (R : ℝ) : IsProbabilityMeasure (scoreLine R) := by
  unfold scoreLine
  infer_instance

def scoreMeasure (d : ℕ) (R : ℝ) : Measure (Point d) :=
  Measure.pi fun _ : Fin d => scoreLine R

instance scoreMeasure_prob (d : ℕ) (R : ℝ) : IsProbabilityMeasure (scoreMeasure d R) := by
  unfold scoreMeasure
  infer_instance

def score (R : ℝ) (i : Fin d) (z : Point d) : ℂ := Complex.ofReal (-2 * π * R ^ 2 * z i)

theorem score_eval (R : ℝ) (i : Fin d) :
    MeasurePreserving (fun z : Point d => z i) (scoreMeasure d R) (scoreLine R) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h := measurePreserving_piFinSuccAbove (α := fun _ => ℝ)
      (fun _ : Fin (n+1) => scoreLine R) i
    have hf : MeasurePreserving Prod.fst ((scoreLine R).prod (scoreMeasure n R))
        (scoreLine R) := ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    exact hf.comp h

private theorem heat_memLp : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 heatVariance) := by
  rw [memLp_two_iff_integrable_sq (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable,
    gaussianReal_of_var_ne_zero _ heatVariance_pos.ne',
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, heat_density]
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq pi_pos (show (-1 : ℝ) < 2 by norm_num)

theorem score_memLp (R : ℝ) (i : Fin d) : MemLp (score R i) 2 (scoreMeasure d R) := by
  have h : MemLp (fun x : ℝ => x) 2 (scoreLine R) := by
    rw [scoreLine_map, memLp_map_measure_iff (g := fun x : ℝ => x) (f := fun x => R⁻¹ * x) measurable_id.aestronglyMeasurable
      (measurable_const.mul measurable_id).aemeasurable]
    exact heat_memLp.const_mul R⁻¹
  exact ((h.comp_measurePreserving (score_eval R i)).const_mul (-2 * π * R ^ 2)).ofReal

private theorem scoreLine_neg (R : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (scoreLine R) (scoreLine R) := by
  refine ⟨measurable_id.neg, ?_⟩
  rw [scoreLine, gaussianReal_map_neg, neg_zero]

theorem score_orthogonal (R : ℝ) {i j : Fin d} (hij : i ≠ j) :
    (∫ z, conj (score R i z) * score R j z ∂scoreMeasure d R) = 0 := by
  let ε := fun k : Fin d => decide (k = i)
  let f (z : Point d) := conj (score R i z) * score R j z
  have hp : MeasurePreserving (reflect ε) (scoreMeasure d R) (scoreMeasure d R) := by
    apply measurePreserving_pi (α := fun _ : Fin d => ℝ) (β := fun _ => ℝ)
      (fun _ => scoreLine R) (fun _ => scoreLine R)
      (f := fun k x => if ε k then -x else x)
    intro k
    cases h : ε k
    · simpa only [h, Bool.false_eq_true, ite_false] using! MeasurePreserving.id (scoreLine R)
    · simpa only [h, ite_true] using scoreLine_neg R
  have hme : Measurable f := by
    unfold f score
    simp only [Complex.conj_ofReal]
    fun_prop
  have he := integral_map (μ := scoreMeasure d R) hp.measurable.aemeasurable hme.aestronglyMeasurable
  have hf (z : Point d) : f (reflect ε z) = -f z := by
    simp [f, score, ε, reflect, hij.symm]
  rw [hp.map_eq] at he
  simp_rw [hf, integral_neg] at he
  exact neg_eq_self.mp he.symm

/-- The constant involves only one fixed, unscaled one-dimensional law. -/
def scoreConstant : ℝ :=
  Real.sqrt (1 + 4 * π ^ 2 * (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 heatVariance))

theorem scoreConstant_pos : 0 < scoreConstant := by
  have hn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 heatVariance :=
    integral_nonneg fun _ => sq_nonneg _
  unfold scoreConstant
  positivity

theorem score_moment {R : ℝ} (hR : 0 < R) (i : Fin d) :
    (∫ z, ‖score R i z‖ ^ 2 ∂scoreMeasure d R) ≤ (scoreConstant * R) ^ 2 := by
  let f (x : ℝ) := ‖Complex.ofReal (-2 * π * R ^ 2 * x)‖ ^ 2
  have hm : Measurable f := by unfold f; fun_prop
  have he := integral_map (μ := scoreMeasure d R) (score_eval R i).measurable.aemeasurable hm.aestronglyMeasurable
  rw [(score_eval R i).map_eq] at he
  change (∫ z, f (z i) ∂scoreMeasure d R) ≤ _
  rw [← he, scoreLine_map, integral_map (φ := fun x : ℝ => R⁻¹ * x)
    (measurable_const.mul measurable_id).aemeasurable hm.aestronglyMeasurable]
  have hid (x : ℝ) : f (R⁻¹ * x) = 4 * π^2 * R^2 * x^2 := by
    unfold f
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  simp_rw [hid]
  have hn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 heatVariance :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_const_mul, mul_pow, scoreConstant, Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg R]

end Unconditional
