module

public import Unconditional.First
public import Unconditional.LinearCalculus

@[expose] public section

/-! Theorem 4.3 for all R > 0, including the zero step. -/
noncomputable section
namespace Unconditional
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap ENNReal

def FirstTheorem : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∀ N : ℕ, 0 < N →
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Index) (R u : ℝ),
      0 < R → 0 ≤ u → N * u ≤ 1 → R * u ^ ((N : ℝ) * (p-1) / 2) ≤ 1 →
      ∃ U : Op p i, HasSymbol U (firstSymbol i.G N R u) ∧ ‖U‖ ≤ C

private theorem first_large {F : Operators} (hlin : LinearEstimate F) (hL2 : FirstL2)
    (hint : Interpolates F) {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) :
    ∀ N : ℕ, 0 < N → ∃ A : ℝ, 0 < A ∧ ∀ i (R u : ℝ),
      1 ≤ R → 0 < u → N * u ≤ 1 → R * u ^ ((N : ℝ) * (p-1) / 2) ≤ 1 →
      ‖firstOp F p i N R u‖ ≤ A := by
  refine first_estimate hp hp₂ (F p) ?_
  intro q θ hq hqp hθ hθ' heq N hN
  obtain ⟨A, hA, ha⟩ := hL2 N hN
  obtain ⟨B, hB, hb⟩ := hlin q hq (hqp.trans hp₂)
  refine ⟨A, B, hA, hB, ?_⟩
  intro i R u hR hu hNu
  obtain ⟨T, hT, hinter⟩ := hint p q θ hq hqp hp₂ hθ hθ' heq i N R u hN hR hu hNu
  exact hinter.trans (mul_le_mul
    (Real.rpow_le_rpow (norm_nonneg _) (ha i R u hR hu hNu T hT)
      (sub_nonneg.mpr hθ'.le))
    (Real.rpow_le_rpow (norm_nonneg _) (crude_first_bound F q B hB hb i N R u hR hu.le hNu)
      hθ.le) (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))

theorem first_all_scales (hl : LinearInputs) (hL2 : FirstL2) : FirstTheorem := by
  intro p hp hp₂ N hN
  obtain ⟨F,hs,_,hlin,hint⟩ := operators_with_symbol hl
  obtain ⟨A,hA,hlarge⟩ := first_large hlin hL2 hint hp hp₂ N hN
  obtain ⟨B,hB,hsmall⟩ := smoothed_estimate hl p hp
  refine ⟨max A (2 ^ N * B), hA.trans_le (le_max_left _ _), ?_⟩
  intro i R u hR hu hNu hsave
  rcases hu.eq_or_lt with he|hu
  · subst u
    refine ⟨0, ?_, by rw [norm_zero]; exact hA.le.trans (le_max_left _ _)⟩
    intro f
    refine ⟨0, continuous_const, integrable_zero _ _ _, ?_, ⟨0, fun x => by simp⟩, ?_⟩
    · simp only [zero_apply]
      exact Lp.coeFn_zero _ _ _
    · cases N with
      | zero => exact (lt_irrefl _ hN).elim
      | succ n =>
        filter_upwards with ξ
        simp [firstSymbol,dif_succ,Real.fourier_eq']
  by_cases hr : 1 ≤ R
  · exact ⟨firstOp F p i N R u, finite_differences (i := i) hu hNu (F p i R)
      (fun v => hs p hp hp₂ i R v hr), (hlarge i R u hr hu hNu hsave).trans (le_max_left _ _)⟩
  have H (v : ℝ) : ∃ T : Op p i, 0 ≤ v → v ≤ 1 →
      ‖T‖ ≤ B ∧ HasSymbol T (smoothedSymbol i R v) := by
    by_cases hv : 0 ≤ v ∧ v ≤ 1
    · obtain ⟨T,ht,ht'⟩ := hsmall i (lpIndex p) (lpIndex_eq hp.le) R v hR hv.1 hv.2
      exact ⟨T,fun _ _ => ⟨ht.trans (mul_le_of_le_one_right hB.le (le_of_not_ge hr)),ht'⟩⟩
    · exact ⟨0,fun h₁ h₂ => False.elim (hv ⟨h₁,h₂⟩)⟩
  choose T hT using H
  refine ⟨_,finite_differences (i := i) (R := R) hu hNu T (fun v hv hv' => (hT v hv hv').2),
    le_trans ?_ (le_max_right _ _)⟩
  refine norm_binomial_sum_le N (range (N+1)) (fun n => T (n*u)) B (Subset.refl _) hB.le ?_
  intro n hn
  have h : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
  exact (hT _ (by positivity)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hu.le).trans hNu)).1

end Unconditional
