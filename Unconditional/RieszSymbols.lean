module

public import Unconditional.ColumnFacts

@[expose] public section

/-! The Fourier identities for the two uses of Stein's Riesz estimates.
The forward and adjoint inequalities are stated on arbitrary common
scalar multipliers and arbitrary finite convolution columns. The 2π
normalizations cancel in the composition. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset

variable {d : ℕ}

def length (ξ : Point d) := Real.sqrt (∑ j, ξ j ^ 2)
def firstRiesz (j : Fin d) (ξ : Point d) : ℂ :=
  ↑(2*Real.pi*ξ j) * Complex.I / ↑(length ξ)
def lastRiesz (j : Fin d) (ξ : Point d) : ℂ :=
  -(↑(ξ j) * Complex.I) / (↑(2*Real.pi) * ↑(length ξ))

def SteinRiesz : Prop :=
  ∀ (T : Rep), KernelAction T →
  ∀ p q : ℝ, 1 < p → 2 ≤ q → 1/p + 1/q = 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (m : Sym d) (n : Arr d) (U : MultiplierOp d (lpIndex p)),
      HasSymbol U m → (∀ j, FiniteSymbol (n j)) →
      ((∀ j ξ, n j ξ = firstRiesz j ξ * m ξ) → V T q univ n (C * ‖U‖)) ∧
      ((∀ ξ, m ξ = ∑ j, lastRiesz j ξ * n j ξ) →
        ∀ K : ℝ, V T q univ n K → ‖U‖ ≤ C * K)

private theorem component_zero {ξ : Point d} (he : length ξ = 0) (j : Fin d) : ξ j = 0 := by
  have hz : (∑ k, ξ k ^ 2) = 0 := by
    simpa [he] using (show (∑ k, ξ k ^ 2) = length ξ ^ 2 from
      (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm)
  have h := single_le_sum (f := fun k => ξ k ^ 2)
    (fun k _ => sq_nonneg _) (mem_univ j)
  exact sq_eq_zero_iff.mp (le_antisymm (h.trans hz.le) (sq_nonneg _))

theorem grad_first (a : Sym d) (j : Fin d) (ξ : Point d) :
    grad a j ξ = firstRiesz j ξ * (↑(length ξ) * a ξ) := by
  by_cases h : length ξ = 0
  · simp [grad,firstRiesz,h,component_zero h j]
  · unfold grad firstRiesz
    rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)]

theorem grad_last (a : Sym d) (ξ : Point d) :
    ↑(length ξ) * a ξ = ∑ j, lastRiesz j ξ * grad a j ξ := by
  by_cases h : length ξ = 0
  · simp [lastRiesz,h]
  have hl := Complex.ofReal_ne_zero.mpr h
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e (j : Fin d) : lastRiesz j ξ * grad a j ξ =
      (↑(ξ j ^ 2) : ℂ) * (a ξ / ↑(length ξ)) := by
    unfold lastRiesz grad
    push_cast
    field_simp
    linear_combination - (↑(ξ j) : ℂ)^2 * a ξ * Complex.I_sq
  simp_rw [e]
  rw [← sum_mul, ← Complex.ofReal_sum,
    show ∑ j, ξ j ^ 2 = length ξ ^ 2 from
      (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm,
    Complex.ofReal_pow]
  field_simp

theorem riesz_of_stein {T : Rep} (ht : KernelAction T) (h : SteinRiesz) : RieszComparison T := by
  intro p q hp hq he
  obtain ⟨C,hC,H⟩ := h T ht p q hp hq he
  refine ⟨C,hC,?_⟩
  intro d a U hs ha
  have h' := H d _ (grad a) U hs ha
  exact ⟨h'.1 (grad_first a), h'.2 (grad_last a)⟩

end Unconditional.ColumnCalc
