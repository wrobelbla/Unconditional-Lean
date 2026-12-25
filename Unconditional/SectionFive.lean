module

public import Unconditional.DoubleSum
public import Unconditional.ShortTransferSigns

@[expose] public section

/-! The two components of Theorem 5.1 are combined here without assuming
either vector estimate from Corollary 5.5 or the implication VectorInputs. -/
noncomputable section
namespace Unconditional

theorem boundary_square_upper {D : ℝ} (hD : 0 < D) (hBN : DistributionBounds D)
    (hBM : BrunnMinkowski) (hB : DoubleSumInputs) :
    BoundarySquare (fun q => 2 ≤ q) := by
  apply square_of_vector_inputs hD hBN hBM
  intro q hq
  obtain ⟨A,hA,hL⟩ := long_vector_bound hD hBN hBM hB q hq
  obtain ⟨B,hB',hS⟩ := smoothing_vector_bound hB q hq
  obtain ⟨K,hK',hk⟩ := scalar_khintchine q (by linarith)
  exact ⟨A,B*K,hA,mul_pos hB' hK',vectorInputs_of_smoothing hq hB'.le hK'.le hS
    (signBound_of_khintchine (by linarith) hk) hL⟩

end Unconditional
