module

public import Unconditional.VectorKernel
public import Unconditional.OrthogonalBody
public import Unconditional.Scores

@[expose] public section

/-! The Gaussian derivative argument of §5, in probability form.
The measure on the second variable has independent Gaussian coordinates.
Its logarithmic derivatives are the functions `score R i`.
The square function here precedes the final coordinate smoothings Lᵢ. -/
noncomputable section
namespace Unconditional
open MeasureTheory
open scoped ENNReal ComplexConjugate

variable {d : ℕ}

/-- The Gaussian derivative estimate for arbitrary coefficient functions. -/
theorem gaussian_derivative_bound (s : Finset (Fin d)) (G : Body d)
    (b : Fin d → Point d → ℂ) {A q R : ℝ} (hA : 0 ≤ A) (hq : 2 ≤ q) (hR : 0 < R)
    (hb : ∀ i ∈ s, MemLp (b i) 2 G.uniform ∧
      (∫ x, ‖b i x‖ ^ 2 ∂G.uniform) ≤ A ^ 2)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    let V := vectorConvolution s G.uniform (scoreMeasure d R) b (score R) f
    AEStronglyMeasurable V volume ∧ eLpNorm V (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (A * (scoreConstant * R)) * eLpNorm f (ENNReal.ofReal q) volume :=
  vector_convolution_bound s b (score R) hA (mul_pos scoreConstant_pos hR).le hq hb
    (fun i _ => ⟨score_memLp R i, score_moment hR i⟩)
    (fun _ _ _ _ hij => score_orthogonal R hij) hf

/-- Substituting the indicator of the thin part of the body gives the
factor R h for all real q ≥ 2 without choosing a measurable dual vector. -/
theorem short_derivative_bound (s : Finset (Fin d)) (G : Body d)
    {D q R h : ℝ} (hD : 0 < D) (hBN : DistributionBounds D) (hBM : BrunnMinkowski)
    (hG : Isotropic G) (hq : 2 ≤ q) (hR : 0 < R) (hh : 0 < h) (hh' : h ≤ 1)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    let V := vectorConvolution s G.uniform (scoreMeasure d R) (shortCoeff G h) (score R) f
    AEStronglyMeasurable V volume ∧ eLpNorm V (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((2 * D * scoreConstant) * (R * h)) * eLpNorm f (ENNReal.ofReal q) volume := by
  rw [show 2 * D * scoreConstant * (R * h) = 2 * D * h * (scoreConstant * R) by ring]
  exact gaussian_derivative_bound s G (shortCoeff G h) (by positivity) hq hR
    (fun i _ => shortCoeff_bound G i D hBN hBM hG hh hh') hf

end Unconditional
