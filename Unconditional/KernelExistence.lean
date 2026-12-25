module

public import Unconditional.KernelModel
public import Unconditional.FTUnique
public import Unconditional.ColumnYoung
public import Unconditional.ColumnProduct
public import Unconditional.PiPlancherel

@[expose] public section

noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory

/-- Construction on Lᵖ from weighted Young, Fourier uniqueness on L¹,
density of simple functions and a linear extension from the graph.
The value on symbols outside the graph is irrelevant. -/
theorem kernel_representation : ∃ T : Rep, KernelAction T := by
  obtain ⟨T,ht⟩ := graph_rep (fun {_} f g hf hg he => ft_unique f g hf hg he)
  refine ⟨T,?_⟩
  intro d q hq Ω _ μ _ z b m hz hb hw
  obtain ⟨U,hu⟩ := weighted_young hq μ z b hz hb
  rw [ht hq (graph_of_kernel hz hb hw hu)]
  exact hu

end Unconditional.ColumnCalc
