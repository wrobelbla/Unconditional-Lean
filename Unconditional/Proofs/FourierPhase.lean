module

public import Unconditional.Paper

@[expose] public section

/-! Common characteristic function and the regularized symbol. -/

noncomputable section
namespace PilotLean.Phase
open MeasureTheory Unconditional
variable {d : ℕ}

def dilatedPhase (ν : Measure (Point d)) (t : ℝ) (ξ : Point d) :=
  ∫ x, Complex.exp (↑(-2 * Real.pi * dot (t • x) ξ) * Complex.I) ∂ν

def reg (ν : Measure (Point d)) (j : ℕ) (t : ℝ) (ξ : Point d) :=
  dilatedPhase ν t ξ * dilatedPhase (scoreMeasure d 1) (t / 2^j) ξ

theorem phase_le (ν : Measure (Point d)) [IsProbabilityMeasure ν] (t : ℝ) (ξ : Point d) :
    ‖dilatedPhase ν t ξ‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Complex.norm_exp_ofReal_mul_I,integral_const,probReal_univ,one_smul,le_rfl]

end PilotLean.Phase
end
