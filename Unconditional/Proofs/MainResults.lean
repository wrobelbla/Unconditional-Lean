module

public import Unconditional.ReductionBase
public import Unconditional.Proofs.MarginalBounds
public import Unconditional.Proofs.Riesz
public import Unconditional.Proofs.Density
public import Unconditional.Proofs.Bourgain
public import Unconditional.Proofs.MartingaleBounds
public import Unconditional.Proofs.Globalization
public import Unconditional.Proofs.Muller

@[expose] public section

/-! Assemble the estimates and discharge every input of the dimension-free bounds. -/

open Unconditional Unconditional.ColumnCalc Unconditional.DoubleSum Unconditional.Reduction

namespace PilotLean.Check

theorem geometry : GeometryResults :=
  A.Peak.geometry_of_borell B.Density.borell

theorem fourier :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G →
      ∀ ξ : Point d, ‖multiplier G ξ‖ ≤ Real.exp (-c * ∑ i, min 1 (ξ i ^ 2)) :=
  paper_fourier geometry

theorem upper : BoundarySquare (fun q => 2 ≤ q) :=
  paper_boundary_upper geometry C.Bourgain.bourgain B.General.diagonal

theorem full : BoundarySquare (fun q => 1 < q) :=
  paper_boundary geometry C.Bourgain.bourgain B.General.diagonal B.Dual.imaginary

theorem first : FirstTheorem := by
  obtain ⟨D₀,hD,hBN⟩ := geometry.base.distribution
  exact first_all_scales ⟨D.Heat.cowling, D.Interpolation.symbols⟩
    (firstL2_of_distribution D₀ hD hBN)

theorem classicalEstimates : ClassicalEstimates :=
  ⟨A.muller, D.Local.carbery, D.solved, D.Global.globalize⟩

/-- Optional conditional variant, independent of the direct proof below. -/
theorem originalRoute (hc : CowlingCalculus) : BodyTheorem ∧ LawTheorem :=
  paper_main geometry
    ⟨hc, C.fractional, D.Interpolation.symbols, B.General.diagonal, B.General.hilbert,
     B.Stein.stein, C.Bourgain.bourgain, C.solved, C.Tower.martingales⟩
    B.solved classicalEstimates

theorem facts {T : Rep} (ht : KernelAction T) : FourierFacts T :=
  ⟨ht, fourier_product ht, column_plancherel ht, column_interpolation ht B.General.hilbert,
    riesz_of_stein ht B.Stein.stein⟩

theorem linearInputs : LinearInputs := ⟨D.Heat.cowling, D.Interpolation.symbols⟩

/-- Corollary 6.2 with the same operator family as in the subpower estimate. -/
theorem operators :
    ∃ F : Operators, Reduction.Symbols F ∧ SecondEstimate F ∧ Reduction.Growth F := by
  obtain ⟨D₀,hD,hBN⟩ := geometry.base.distribution
  obtain ⟨F,hs,_,hlin,hint⟩ := operators_with_symbol linearInputs
  obtain ⟨T,ht⟩ := kernel_representation
  have h6 := norm_gain (facts ht) (rota_starr_of_product PilotLean.C.solved PilotLean.C.Tower.martingales)
    (double_sum_inputs PilotLean.C.Bourgain.bourgain B.General.diagonal) upper hs
  exact ⟨F,hs,h6,fun _ hp hp₂ => subpower_of_estimates F hlin
    (firstL2_of_distribution D₀ hD hBN) hint h6 _ hp hp₂⟩

theorem directRoute : BodyTheorem ∧ LawTheorem := by
  obtain ⟨F,hs,_,hg⟩ := operators
  have hb := Reduction.body_of_growth geometry.base classicalEstimates B.solved hs hg
  exact ⟨hb,law_of_body_of_density geometry.borell hb⟩

theorem result : BodyTheorem ∧ LawTheorem := directRoute
theorem body : BodyTheorem := result.1
theorem law : LawTheorem := result.2

open MeasureTheory
open scoped ENNReal

/-- All positive real radii. The constant precedes the dimension. -/
theorem body_expanded :
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ G : Body d,
    ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
      AEStronglyMeasurable (fun x => ⨆ t : ℝ, ⨆ (_ : 0 < t),
        ‖∫ y, f (x - t • y) ∂G.uniform‖ₑ) volume ∧
      eLpNorm (fun x => ⨆ t : ℝ, ⨆ (_ : 0 < t), ‖∫ y, f (x - t • y) ∂G.uniform‖ₑ)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume :=
  body

theorem law_expanded :
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ ν : Law d,
    ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
      AEStronglyMeasurable (fun x => ⨆ t : ℝ, ⨆ (_ : 0 < t),
        ‖∫ y, f (x - t • y) ∂ν.μ‖ₑ) volume ∧
      eLpNorm (fun x => ⨆ t : ℝ, ⨆ (_ : 0 < t), ‖∫ y, f (x - t • y) ∂ν.μ‖ₑ)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume :=
  law

end PilotLean.Check
