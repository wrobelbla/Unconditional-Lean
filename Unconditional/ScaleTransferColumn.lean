module

public import Unconditional.ScaleTransfer
public import Unconditional.ColumnProductSpan

@[expose] public section

/-! The ℓ² counterpart of the finite ℓ∞ interpolation reduction.
Compatibility of the scalar multipliers is proved on every intersection
from the action on convolution kernels alone. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Filter

variable {d : ℕ} {ι : Type} {q r : ℝ} {T : Rep}

def HilbertFamilyBound [Fintype ι] (A : ι → End d q) (K : ℝ) : Prop :=
  ∀ f : X d q, ‖vectorLp (fun j => A j f)‖ ≤ K * ‖f‖

/-- Riesz–Thorin with a finite-dimensional Hilbert space as the common
range of the values of the output functions. -/
def HilbertRieszThorin : Prop :=
  ∀ (d : ℕ) (ι : Type) [Fintype ι] (q r θ : ℝ), 2 ≤ q → q < r → 0 < θ → θ ≤ 1 →
    1 / q = θ / 2 + (1 - θ) / r →
    ∀ (U : ι → End d 2) (V : ι → End d r) (W : ι → End d q),
      AgreeOnIntersection U V → AgreeOnIntersection U W → AgreeOnIntersection V W →
      ∀ A B : ℝ, 0 < A → 0 < B → HilbertFamilyBound U A → HilbertFamilyBound V B →
        HilbertFamilyBound W (A ^ θ * B ^ (1-θ))

theorem compatible_kernels (h : KernelAction T) (hq : 1 < q) (hr : 1 < r)
    (m : ι → Sym d) (hm : ∀ i, FiniteSymbol (m i)) :
    AgreeOnIntersection (fun j => T d q (m j)) (fun j => T d r (m j)) := by
  intro i f g he
  suffices H : ∀ a : Sym d, KernelSpan a →
      (T d q a f : Point d → ℂ) =ᵐ[volume] T d r a g from H _ (finite_in_kernelSpan (hm i))
  intro a ha
  induction ha with
  | kernel μ z b m hz hb hw =>
    exact (h d q hq _ μ z b m hz hb hw f g he).trans
      (h d r hr _ μ z b m hz hb hw g g EventuallyEq.rfl).symm
  | sub _ _ ih ih' =>
    rw [map_sub, map_sub, sub_apply, sub_apply]
    exact (Lp.coeFn_sub _ _).trans ((ih.sub ih').trans (Lp.coeFn_sub _ _).symm)
  | smul v _ ih =>
    rw [map_smul, map_smul, smul_apply, smul_apply]
    exact (Lp.coeFn_smul v _).trans ((ih.const_smul v).trans (Lp.coeFn_smul v _).symm)

theorem column_interpolation (h : KernelAction T) (hriesz : HilbertRieszThorin) :
    ColumnInterpolation T := by
  intro d s m hm q r θ A B hq hr hθ hθ' heq hA hB ha hb
  have h2 : (1:ℝ) < 2 := by norm_num
  have hq' := h2.trans_le hq
  have hr' := hq'.trans hr
  let a := fun j : s => m j.val
  have hs : ∀ j, FiniteSymbol (a j) := fun j => hm j j.property
  exact hriesz d s q r θ hq hr hθ hθ' heq
    (fun j : s => T d 2 (a j)) (fun j : s => T d r (a j)) (fun j : s => T d q (a j))
    (compatible_kernels h h2 hr' a hs) (compatible_kernels h h2 hq' a hs)
    (compatible_kernels h hr' hq' a hs) A B hA hB ha hb

end Unconditional.ColumnCalc
