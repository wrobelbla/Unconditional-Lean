module

public import Unconditional.Proofs.MullerLow
public import Unconditional.Proofs.AlmostOrthogonality
public import Unconditional.Proofs.HeatMultiplier

@[expose] public section

/-! Uniform first-order decay gives the fractional estimate of Müller. -/

noncomputable section
namespace PilotLean.A.Input
open MeasureTheory Unconditional Unconditional.Reduction PilotLean.A.Fraction PilotLean.Phase
open scoped ENNReal
variable {d : ℕ}
open scoped Real
theorem uniform_first : Low.UniformFirst := by
  intro a ha
  refine ⟨max 2 (Real.sqrt (32*π) / a), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro d b ν hsym j ξ
  have hh := (PilotLean.D.radial PilotLean.A.solved ha hsym).decay ξ 1 le_rfl (by norm_num)
  rw [firstOrder,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    ← High.phase_one]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hh
  refine le_trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr ?_)) ?_
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) (by positivity)) (by positivity)
  · exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity)
      (by linarith [Real.pi_gt_three]))

end PilotLean.A.Input
end
namespace PilotLean.A
open Unconditional Unconditional.Reduction
theorem muller : Unconditional.Reduction.Muller :=
  Low.muller_of_inputs ⟨PilotLean.D.Heat.cowling, PilotLean.D.Interpolation.symbols⟩ Input.uniform_first

end PilotLean.A
