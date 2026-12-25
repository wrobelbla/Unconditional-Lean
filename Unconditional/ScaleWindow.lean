module

public import Unconditional.ScaleTransfer

@[expose] public section

/-! Local-in-radius interpolation. The extra cutoff only replaces some
components of the compatible families by the zero operator. -/
noncomputable section
namespace Unconditional
open MeasureTheory ColumnCalc

def windowIncrement (i : Index) (j : ℕ) : ScaleFamily i :=
  fun f t x => if 1 ≤ t ∧ t ≤ 2 then heatIncrement i j f t x else 0

theorem window_interpolation (h : FiniteRieszThorin) :
    ∀ p q θ : ℝ, 1 < q → q < p → p < 2 → 0 < θ → θ < 1 →
      1 / p = (1 - θ) / 2 + θ / q → ∀ (i : Index) (j : ℕ) (A B : ℝ),
      0 < A → 0 < B → ScaleBound i (windowIncrement i j) 2 A →
      ScaleBound i (windowIncrement i j) q B →
      ScaleBound i (windowIncrement i j) p (A ^ (1-θ) * B ^ θ) := by
  apply scale_family_interpolation h windowIncrement
  intro p hp i n t
  by_cases ht : 1 ≤ t ∧ t ≤ 2
  · have he (g : Point i.d → ℂ) : windowIncrement i n g t = heatIncrement i n g t :=
      funext fun _ => ite_eq_left ht
    simp_rw [he]
    exact increment_op hp i n t
  · refine ⟨0, ?_⟩
    intro f g _
    have he : windowIncrement i n g t = 0 := funext fun _ => ite_eq_right ht
    rw [he, zero_apply]
    exact Lp.coeFn_zero ℂ (lpIndex p) volume

end Unconditional
