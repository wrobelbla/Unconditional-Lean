module

public import Unconditional.Projection
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace Unconditional
open MeasureTheory
noncomputable section

variable {d : ℕ}

/-- The coefficient of the short sections in Lemma 5.6. Its integration
measure is the uniform probability on G, so no additional cutoff is needed. -/
def shortCoeff (G : Body d) (h : ℝ) (i : Fin d) : Point d → ℂ :=
  {x | G.halfLength i x < h}.indicator (fun _ => 1)

theorem shortCoeff_bound (G : Body d) (i : Fin d) (D : ℝ) (hBN : DistributionBounds D)
    (hBM : BrunnMinkowski) (hG : Isotropic G) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    MemLp (shortCoeff G h i) 2 G.uniform ∧
    (∫ x, ‖shortCoeff G h i x‖ ^ 2 ∂G.uniform) ≤ (2 * D * h)^2 := by
  let S := {x | G.halfLength i x < h}
  have hs : MeasurableSet S := measurableSet_lt (G.halfLength_measurable i) measurable_const
  have he (x : Point d) : ‖shortCoeff G h i x‖ ^ 2 = S.indicator (1 : Point d → ℝ) x := by
    change ‖S.indicator (fun _ => (1 : ℂ)) x‖ ^ 2 = _
    by_cases hxs : x ∈ S <;> simp [hxs]
  refine ⟨(memLp_const (1 : ℂ)).indicator hs.nullMeasurableSet, ?_⟩
  have hm : volume.real {x ∈ G.carrier | G.halfLength i x < h} ≤ 4 * D^2 * h^2 := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ n =>
      exact (G.uniform_radius_bounds i D hBN hBM hG hh hh' (β := 0) le_rfl zero_lt_one).2.1
  simp_rw [he]
  rw [integral_indicator_one hs, Body.uniform, hG.1, inv_one, one_smul,
    measureReal_restrict_apply hs, Set.inter_comm]
  exact hm.trans_eq (by ring)

end
end Unconditional
