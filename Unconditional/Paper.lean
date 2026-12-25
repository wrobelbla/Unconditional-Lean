module

public import Unconditional.FirstAll
public import Unconditional.LocalReduction
public import Unconditional.KernelExistence
public import Unconditional.RieszSymbols
public import Unconditional.ScaleTransferColumn
public import Unconditional.SupportLower
public import Unconditional.LongVectorSlice
public import Unconditional.LongVectorInterpolation
public import Unconditional.LinearHeat
public import Unconditional.LambdaCompare
public import Unconditional.PiDual
public import Unconditional.Dilation

@[expose] public section

/-!
# Main results with external hypotheses

The endpoint statements are in Defs. The inputs below quantify over
classes of kernels, laws or operators. There is no input asserting
the Fourier decay of the body, the boundary square estimate, a bound
on either part of the splitting, or the subpower estimate.
-/
noncomputable section
namespace Unconditional
open ColumnCalc DoubleSum

/-- External results for §2. The isotropic lower bound is proved separately. -/
structure GeometryResults : Prop where
  bm : BrunnMinkowski
  borell : BorellDensity
  peak : ∃ C : ℝ, 0 < C ∧ BobkovPeak C
  tail : JointUpperTail

theorem GeometryResults.base (h : GeometryResults) : GeometricTheorems :=
  ⟨h.bm,h.borell,h.peak,⟨(Real.sqrt (2*Real.pi*Real.exp 1))⁻¹, by positivity, scale_lower⟩,
    h.tail⟩

/-- Theorem 3.1 with prefactor 1. -/
theorem paper_fourier (h : GeometryResults) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G →
      ∀ ξ : Point d, ‖multiplier G ξ‖ ≤ Real.exp (-c * ∑ i, min 1 (ξ i ^ 2)) := by
  obtain ⟨D,hD,hBN⟩ := h.base.distribution
  exact uniform_multiplier_decay_one D hD hBN

/-- Theorem 4.3. The range includes u = 0 and R < 1. -/
theorem paper_first (h : GeometryResults) (hc : CowlingCalculus)
    (hf : FractionalRegularity) (hi : RieszThorinSymbols) : FirstTheorem := by
  obtain ⟨D,hD,hBN⟩ := h.base.distribution
  exact first_all_scales ⟨cowling_heat hc hf,hi⟩ (firstL2_of_distribution D hD hBN)

/-- The full-coordinate statement of Bourgain's Lemma 7 is used before
the Fubini argument. No estimate for an arbitrary subset is assumed. -/
theorem double_sum_inputs (h7 : BourgainFull) (hi : DiagonalRieszThorin) :
    DoubleSumInputs :=
  ⟨doubleSum_of_bourgain (bourgain_subset h7), contract_product, contract_body,
    compare_lines, interpolate_smooth hi, interpolate_long hi, gaussianFTC_of_heat heat_regularity⟩

/-- Theorem 5.1 in the range needed for the main results. -/
theorem paper_boundary_upper (h : GeometryResults) (h7 : BourgainFull)
    (hi : DiagonalRieszThorin) : BoundarySquare (fun q => 2 ≤ q) := by
  obtain ⟨D,hD,hBN⟩ := h.base.distribution
  exact boundary_square_upper hD hBN h.bm (double_sum_inputs h7 hi)

/-- Theorem 5.1 for all 1 < q < ∞. -/
theorem paper_boundary (h : GeometryResults) (h7 : BourgainFull)
    (hi : DiagonalRieszThorin) (hd : ∀ T : Rep, KernelAction T → ImaginaryDuality T) :
    BoundarySquare (fun q => 1 < q) := by
  obtain ⟨T,ht⟩ := kernel_representation
  exact boundary_square_all ht (hd T ht) (paper_boundary_upper h h7 hi)

/-- External results needed for the multiplier bound in the range 1 < p < 2. -/
structure AnalysisResults : Prop where
  calculus : CowlingCalculus
  regularity : FractionalRegularity
  scalar : RieszThorinSymbols
  diagonal : DiagonalRieszThorin
  hilbert : HilbertRieszThorin
  riesz : SteinRiesz
  bourgain : BourgainFull
  averages : ProductAverages
  martingales : ProductMartingales

/-- The actual Lᵖ operators are constructed inside the proof. In particular
the growth bound is simultaneous in i (dimension and body) and R. -/
theorem paper_operators (h : GeometryResults) (ha : AnalysisResults) :
    ∃ F : Operators, Reduction.Symbols F ∧ SecondEstimate F ∧ Reduction.Growth F := by
  obtain ⟨D,hD,hBN⟩ := h.base.distribution
  obtain ⟨F,hs,_,hlin,hint⟩ := operators_with_symbol
    ⟨cowling_heat ha.calculus ha.regularity,ha.scalar⟩
  obtain ⟨T,ht⟩ := kernel_representation
  have hf : FourierFacts T := ⟨ht,fourier_product ht,column_plancherel ht,
    column_interpolation ht ha.hilbert,riesz_of_stein ht ha.riesz⟩
  have h6 := norm_gain hf (rota_starr_of_product ha.averages ha.martingales)
    (double_sum_inputs ha.bourgain ha.diagonal) (paper_boundary_upper h ha.bourgain ha.diagonal) hs
  exact ⟨F,hs,h6,fun _ hp hp₂ => subpower_of_estimates F hlin
    (firstL2_of_distribution D hD hBN) hint h6 _ hp hp₂⟩

/-- Theorems 1.1 and 1.2 with the same inputs. -/
theorem paper_main (h : GeometryResults) (ha : AnalysisResults)
    (hi : FiniteRieszThorin) (hm : Reduction.ClassicalEstimates) :
    BodyTheorem ∧ LawTheorem := by
  obtain ⟨F,hs,_,hg⟩ := paper_operators h ha
  have hb := Reduction.body_of_growth h.base hm hi hs hg
  exact ⟨hb,law_of_body_of_density h.borell hb⟩

end Unconditional
