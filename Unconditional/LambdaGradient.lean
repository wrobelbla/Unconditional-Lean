module

public import Unconditional.Scores
public import Unconditional.Orthogonal
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section

/-! Exact Fourier transforms for the Gaussian and its logarithmic derivative.
The weighted transform follows by differentiating the complex moment
generating function of a one-dimensional Gaussian and using independence. -/

noncomputable section
namespace Unconditional
open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ComplexConjugate
variable {d : ℕ}

private theorem lineMGF (v : ℝ≥0) (z : ℂ) :
    (∫ y : ℝ, (y : ℂ) * Complex.exp (z * y) ∂gaussianReal 0 v) =
      (↑(v : ℝ) : ℂ) * z * Complex.exp ((↑(v : ℝ) : ℂ) * z ^ 2 / 2) := by
  have hexp : integrableExpSet id (gaussianReal 0 v) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    apply Integrable.of_integral_ne_zero
    change mgf id (gaussianReal 0 v) t ≠ 0
    rw [mgf_gaussianReal (X := id) (μ := 0) (v := v) (p := gaussianReal 0 v)
      ⟨aemeasurable_id, Measure.map_id⟩]
    exact (Real.exp_pos _).ne'
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [hexp, interior_univ]
    trivial
  have h := hasDerivAt_complexMGF hz
  have he : complexMGF id (gaussianReal 0 v) =
      fun w : ℂ => Complex.exp ((↑(v : ℝ) : ℂ) * w^2 / 2) := by
    funext w
    simp [complexMGF_id_gaussianReal]
  rw [he] at h
  have h' := ((((hasDerivAt_id z).pow 2).const_mul (↑(v : ℝ) : ℂ)).div_const 2).cexp
  exact (h.unique h').trans (by dsimp; ring)

private def carrierArg (u : ℝ) : ℂ := ↑(-2 * π * u) * Complex.I
private def heatTerm (R u : ℝ) : ℂ := ↑(Real.exp (-π * u ^ 2 / R ^ 2))

private theorem linePair {R : ℝ} (hR : 0 < R) (u : ℝ) :
    (∫ x : ℝ, Complex.exp (carrierArg u * x) ∂scoreLine R) = heatTerm R u ∧
    (∫ x : ℝ, Complex.ofReal (-2 * π * R ^ 2 * x) * Complex.exp (carrierArg u * x) ∂scoreLine R) =
      ↑(2 * π * u) * Complex.I * heatTerm R u := by
  let v : ℝ≥0 := ⟨(R⁻¹)^2, sq_nonneg _⟩ * heatVariance
  have hv : (v : ℝ) = (R⁻¹)^2 * (2 * π)⁻¹ := rfl
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hr : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hE : Complex.exp (↑(v : ℝ) * carrierArg u ^ 2 / 2) = heatTerm R u := by
    rw [heatTerm, Complex.ofReal_exp, carrierArg, mul_pow, Complex.I_sq, hv]
    congr 1
    push_cast
    field_simp
  constructor
  · have h := complexMGF_id_gaussianReal (μ := 0) (v := v) (carrierArg u)
    simp only [Complex.ofReal_zero, mul_zero, zero_add] at h
    exact h.trans hE
  · have hh (x : ℝ) :
        Complex.ofReal (-2 * π * R ^ 2 * x) * Complex.exp (carrierArg u * x) =
        Complex.ofReal (-2 * π * R ^ 2) * ((x : ℂ) * Complex.exp (carrierArg u * x)) := by
      rw [Complex.ofReal_mul, mul_assoc]
    simp_rw [hh]
    rw [integral_const_mul, show scoreLine R = gaussianReal 0 v from rfl, lineMGF, hE, ← mul_assoc]
    congr 1
    rw [hv, carrierArg]
    push_cast
    field_simp

private theorem score_prod (R : ℝ) (f : Fin d → ℝ → ℂ) :
    (∫ z, ∏ k, f k (z k) ∂scoreMeasure d R) =
      ∏ k, ∫ z, f k z ∂scoreLine R := by
  let : IsProbabilityMeasure (scoreLine R) := scoreLine_prob R
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin d => scoreLine R) f


private def kernelPhase (ξ z : Point d) : ℂ :=
  Complex.exp (↑(-2 * π * dot z ξ) * Complex.I)

private theorem phase_add (ξ y z : Point d) :
    kernelPhase ξ (y + z) = kernelPhase ξ y * kernelPhase ξ z := by
  have he : dot (y + z) ξ = dot y ξ + dot z ξ := by
    simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
  rw [kernelPhase, kernelPhase, kernelPhase, he, mul_add, Complex.ofReal_add, add_mul,
    Complex.exp_add]

private theorem phase_prod (ξ z : Point d) :
    kernelPhase ξ z = ∏ k, Complex.exp (carrierArg (ξ k) * z k) := by
  rw [kernelPhase, dot, mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  apply prod_congr rfl
  intro k _
  rw [carrierArg]
  push_cast
  ring_nf

private theorem heat_prod (ξ : Point d) (R : ℝ) :
    (∏ k, heatTerm R (ξ k)) = (Real.exp (-π * (∑ k, ξ k ^ 2) / R^2) : ℂ) := by
  rw [mul_sum, sum_div, Real.exp_sum, Complex.ofReal_prod]
  rfl

theorem score_fourier {R : ℝ} (hR : 0 < R) (ξ : Point d) :
    (∫ z, Complex.exp (↑(-2 * π * dot z ξ) * Complex.I) ∂scoreMeasure d R) =
      (Real.exp (-π * (∑ k, ξ k ^ 2) / R^2) : ℂ) := by
  change (∫ z, kernelPhase ξ z ∂scoreMeasure d R) = _
  simp_rw [phase_prod]
  rw [score_prod R (fun k x => Complex.exp (carrierArg (ξ k) * x)), ← heat_prod ξ R]
  exact prod_congr rfl (fun k _ => (linePair hR (ξ k)).1)


private theorem score_weighted {R : ℝ} (hR : 0 < R) (ξ : Point d) (j : Fin d) :
    (∫ z, score R j z * kernelPhase ξ z ∂scoreMeasure d R) =
      ↑(2 * π * ξ j) * Complex.I * (Real.exp (-π * (∑ k, ξ k ^ 2) / R^2) : ℂ) := by
  let f := fun (k : Fin d) (x : ℝ) =>
    (if k = j then Complex.ofReal (-2 * π * R ^ 2 * x) else 1) * Complex.exp (carrierArg (ξ k) * x)
  have he (z : Point d) : score R j z * kernelPhase ξ z = ∏ k, f k (z k) := by
    unfold f
    rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _), phase_prod]
    rfl
  have hf (k : Fin d) : (∫ y, f k y ∂scoreLine R) =
      (if k = j then ↑(2 * π * ξ k) * Complex.I else 1) * heatTerm R (ξ k) := by
    by_cases h : k = j
    · simp only [f, h, ite_true]
      exact (linePair hR (ξ j)).2
    · simp only [f, ite_eq_right h, one_mul]
      exact (linePair hR (ξ k)).1
  simp_rw [he]
  rw [score_prod R f]
  simp_rw [hf]
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _), heat_prod]

/-- Exact action of the Gaussian derivative on Fourier characters. -/
theorem gradient_fourier (G : Body d) (hG : Isotropic G) {R : ℝ} (hR : 0 < R) (j : Fin d) :
    Integrable (fun ω : Point d × Point d => conj (coeffProd (fun _ _ => 1) (score R) j ω))
      (G.uniform.prod (scoreMeasure d R)) ∧
    (∀ ξ : Point d, (∫ ω, conj (coeffProd (fun _ _ => 1) (score R) j ω) *
      Complex.exp (↑(-2 * Real.pi * dot (ω.1 + ω.2) ξ) * Complex.I)
      ∂(G.uniform.prod (scoreMeasure d R))) =
      (↑(2 * Real.pi * ξ j) : ℂ) * Complex.I *
      ((Real.exp (-Real.pi * (∑ k, ξ k ^ 2) / R^2) : ℂ) * multiplier G ξ)) ∧
    (∀ ξ : Point d, (∫ ω, Complex.exp (↑(-2 * Real.pi * dot (ω.1 + ω.2) ξ) * Complex.I)
      ∂(G.uniform.prod (scoreMeasure d R))) =
      (Real.exp (-Real.pi * (∑ k, ξ k ^ 2) / R^2) : ℂ) * multiplier G ξ) := by
  have hw (ω : Point d × Point d) :
      conj (coeffProd (fun _ _ => 1) (score R) j ω) = score R j ω.2 := by
    simp only [coeffProd, one_mul, score, Complex.conj_ofReal]
  have hM (ξ : Point d) : (∫ y, kernelPhase ξ y ∂G.uniform) = multiplier G ξ := by
    rw [Body.uniform, hG.1, inv_one, one_smul]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hs : MeasurePreserving Prod.snd
        (G.uniform.prod (scoreMeasure d R)) (scoreMeasure d R) :=
      ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    simp_rw [hw]
    exact ((score_memLp R j).comp_measurePreserving hs).integrable (by norm_num)
  · intro ξ
    have e (ω : Point d × Point d) :
        conj (coeffProd (fun _ _ => 1) (score R) j ω) *
        Complex.exp (↑(-2 * Real.pi * dot (ω.1 + ω.2) ξ) * Complex.I) =
        kernelPhase ξ ω.1 * (score R j ω.2 * kernelPhase ξ ω.2) := by
      change _ * kernelPhase ξ (ω.1 + ω.2) = _
      rw [hw, phase_add, mul_left_comm]
    simp_rw [e]
    rw [integral_prod_mul (kernelPhase ξ) (fun z => score R j z * kernelPhase ξ z),
      hM, score_weighted hR]
    ring
  · intro ξ
    change (∫ ω, kernelPhase ξ (ω.1 + ω.2) ∂(G.uniform.prod (scoreMeasure d R))) = _
    simp_rw [phase_add]
    rw [integral_prod_mul (kernelPhase ξ) (kernelPhase ξ), hM, mul_comm]
    exact congrArg (fun z => z * multiplier G ξ) (score_fourier hR ξ)

end Unconditional
