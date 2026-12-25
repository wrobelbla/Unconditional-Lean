module

public import Unconditional.PiBound
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Identification of the coordinate heat multipliers after projection
from the product Gaussian onto an arbitrary set of coordinates. -/
noncomputable section
namespace Unconditional
open Finset MeasureTheory ProbabilityTheory

variable {d : ℕ}

private theorem scoreLine_one : scoreLine 1 = gaussianReal 0 heatVariance := by
  simp only [scoreLine, inv_one, one_pow]
  exact congrArg (gaussianReal 0) (one_mul heatVariance)

private theorem heatLineFourier (u : ℝ) :
    (∫ y, Complex.exp (↑(-2 * Real.pi * u) * Complex.I * ↑(y : ℝ)) ∂scoreLine 1) =
      ↑(Real.exp (-Real.pi * u ^ 2)) := by
  rw [scoreLine_one]
  have h := complexMGF_id_gaussianReal (μ := 0) (v := heatVariance)
    ((↑(-2 * Real.pi * u) : ℂ) * Complex.I)
  refine h.trans ?_
  rw [Complex.ofReal_exp]
  congr 1
  change _ * (↑(0:ℝ) : ℂ) + ↑((2 * Real.pi)⁻¹ : ℝ) * _ / 2 = _
  rw [mul_pow, Complex.I_sq]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

private theorem scoreProduct (f : Fin d → ℝ → ℂ) :
    (∫ x, ∏ i, f i (x i) ∂scoreMeasure d 1) = ∏ i, ∫ y, f i y ∂scoreLine 1 := by
  let : IsProbabilityMeasure (scoreLine 1) := scoreLine_prob 1
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin d => scoreLine 1) f

theorem coordinateFourier (s : Finset (Fin d)) (ξ : Point d) :
    (∫ z, Complex.exp (↑(-2 * Real.pi * dot (fun i => if i ∈ s then z i else 0) ξ)
      * Complex.I) ∂scoreMeasure d 1) = ↑(∏ j ∈ s, Real.exp (-Real.pi * ξ j ^ 2)) := by
  let v (i : Fin d) := if i ∈ s then ξ i else 0
  let f (i : Fin d) (y : ℝ) := Complex.exp (↑(-2 * Real.pi * v i) * Complex.I * ↑y)
  have he (z : Point d) : Complex.exp
      (↑(-2 * Real.pi * dot (fun i => if i ∈ s then z i else 0) ξ) * Complex.I) =
      ∏ i, f i (z i) := by
    have hh : (↑(-2 * Real.pi * dot (fun i => if i ∈ s then z i else 0) ξ) : ℂ) *
        Complex.I = ∑ i, ↑(-2 * Real.pi * v i) * Complex.I * ↑(z i) := by
      rw [dot, mul_sum, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [v, ite_eq_left hi]
        push_cast
        ring
      · simp [v, hi]
    rw [hh, Complex.exp_sum]
  simp_rw [he]
  rw [scoreProduct f, Complex.ofReal_prod]
  rw [← prod_subset (subset_univ s) (f := fun i => ∫ y, f i y ∂scoreLine 1)]
  · exact prod_congr rfl fun i hi => by
      dsimp only [f]
      rw [heatLineFourier, show v i = ξ i from ite_eq_left hi]
  · intro i _ hi
    dsimp only [f]
    rw [heatLineFourier]
    simp [v, hi]

theorem heatOn_probability (s : Finset (Fin d)) :
    ∃ μ : Measure (Point d), IsProbabilityMeasure μ ∧
    (∀ (f : Point d → ℂ), StronglyMeasurable f → ∀ x : Point d,
      heatOn s f x = ∫ y, f (x-y) ∂μ) ∧
    (∀ ξ : Point d, (∫ y, Complex.exp (↑(-2 * Real.pi * dot y ξ) * Complex.I) ∂μ) =
      ↑(∏ j ∈ s, Real.exp (-Real.pi * ξ j ^ 2))) := by
  let u : Point d → Point d := fun z i => if i ∈ s then z i else 0
  have hu : Measurable u := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ s
    · simp only [u, ite_eq_left hi]
      exact measurable_pi_apply i
    · simp only [u, ite_eq_right hi]
      exact measurable_const
  refine ⟨(scoreMeasure d 1).map u, (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · intro f hf x
    exact (integral_map hu.aemeasurable
      (hf.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable).symm
  · intro ξ
    have hc : Continuous (fun y : Point d =>
        Complex.exp (↑(-2 * Real.pi * dot y ξ) * Complex.I)) := by
      unfold dot
      fun_prop
    rw [integral_map hu.aemeasurable hc.aestronglyMeasurable]
    exact coordinateFourier s ξ

private theorem scoreMomentAt (z : ℂ) :
    (∫ y : ℝ, (y : ℂ) * Complex.exp (z * y) ∂scoreLine 1) =
      (∫ y : ℝ, Complex.exp (z * y) ∂scoreLine 1) * (↑(heatVariance : ℝ) * z) := by
  rw [scoreLine_one]
  have hs : integrableExpSet id (gaussianReal 0 heatVariance) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun x => Real.exp (t * id x)) (gaussianReal 0 heatVariance)
    by_contra hn
    have hz := mgf_undef (X := id) (t := t) hn
    rw [mgf_gaussianReal (X := id) (μ := 0) (v := heatVariance) (p := gaussianReal 0 heatVariance)
      ⟨aemeasurable_id, Measure.map_id⟩] at hz
    exact (Real.exp_pos _).ne' hz
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 heatVariance)) := by
    rw [hs, interior_univ]
    trivial
  have hu := hasDerivAt_complexMGF hz
  have hv : complexMGF id (gaussianReal 0 heatVariance) = fun w : ℂ =>
      Complex.exp (↑(heatVariance : ℝ) * w ^ 2 / 2) := by
    funext w
    simp [complexMGF_id_gaussianReal]
  have hd : HasDerivAt (fun w : ℂ => ↑(heatVariance : ℝ) * w ^ 2 / 2)
      (↑(heatVariance : ℝ) * z) z := by
    convert (((hasDerivAt_id' z).pow 2).const_mul ((heatVariance : ℝ) : ℂ)).div_const (2:ℂ)
      using 1
    norm_num
    ring
  change _ = complexMGF id (gaussianReal 0 heatVariance) z * _
  rw [hv] at hu ⊢
  exact hu.unique hd.cexp

private theorem scoreLineFourier (u : ℝ) :
    (∫ y, ↑(-2 * Real.pi * y) * Complex.exp
      (↑(-2 * Real.pi * u) * Complex.I * ↑(y : ℝ)) ∂scoreLine 1) =
      ↑(2 * Real.pi * u) * Complex.I * ↑(Real.exp (-Real.pi * u ^ 2)) := by
  simp_rw [Complex.ofReal_mul (-2 * Real.pi) _, mul_assoc (↑(-2 * Real.pi) : ℂ) _ (Complex.exp _)]
  rw [integral_const_mul, scoreMomentAt, ← Complex.ofReal_mul (-2 * Real.pi) u, heatLineFourier]
  rw [show (heatVariance : ℝ) = (2 * Real.pi)⁻¹ from rfl]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem coordinateScoreFourier (s : Finset (Fin d)) {j : Fin d} (hj : j ∈ s)
    (ξ : Point d) :
    (∫ z, score 1 j z * Complex.exp (↑(-2 * Real.pi * dot (fun i => if i ∈ s then z i else 0) ξ)
      * Complex.I) ∂scoreMeasure d 1) =
      ↑(2 * Real.pi * ξ j) * Complex.I * ↑(∏ k ∈ s, Real.exp (-Real.pi * ξ k ^ 2)) := by
  let v (i : Fin d) := if i ∈ s then ξ i else 0
  let f (i : Fin d) (y : ℝ) := Complex.exp (↑(-2 * Real.pi * v i) * Complex.I * ↑y)
  let g (i : Fin d) (y : ℝ) := if i = j then ↑(-2 * Real.pi * y) * f i y else f i y
  have he (z : Point d) : score 1 j z * Complex.exp
      (↑(-2 * Real.pi * dot (fun i => if i ∈ s then z i else 0) ξ) * Complex.I) =
      ∏ i, g i (z i) := by
    have hh : (↑(-2 * Real.pi * dot (fun i => if i ∈ s then z i else 0) ξ) : ℂ) *
        Complex.I = ∑ i, ↑(-2 * Real.pi * v i) * Complex.I * ↑(z i) := by
      rw [dot, mul_sum, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [v, ite_eq_left hi]
        push_cast
        ring
      · simp [v, hi]
    rw [hh, Complex.exp_sum]
    change score 1 j z * (∏ i, f i (z i)) = ∏ i, g i (z i)
    rw [← mul_prod_erase univ (fun i => f i (z i)) (mem_univ j),
      ← mul_prod_erase univ (fun i => g i (z i)) (mem_univ j), ← mul_assoc]
    congr 1
    · simp [score, g]
    exact prod_congr rfl fun i hi => (ite_eq_right (mem_erase.mp hi).1).symm
  simp_rw [he]
  rw [scoreProduct g, Complex.ofReal_prod]
  rw [← prod_subset (subset_univ s) (f := fun i => ∫ y, g i y ∂scoreLine 1)]
  · rw [← mul_prod_erase s (fun i => ∫ y, g i y ∂scoreLine 1) hj,
      ← mul_prod_erase s (fun i => (Real.exp (-Real.pi * ξ i ^ 2) : ℂ)) hj,
      ← mul_assoc]
    congr 1
    · simp only [g, ite_true, f, v, ite_eq_left hj]
      exact scoreLineFourier (ξ j)
    apply prod_congr rfl
    intro i hi
    simp only [g, ite_eq_right (mem_erase.mp hi).1, f, v, ite_eq_left (mem_erase.mp hi).2]
    exact heatLineFourier (ξ i)
  · intro i _ hi
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [g, hij, f, v, hi]

end Unconditional
