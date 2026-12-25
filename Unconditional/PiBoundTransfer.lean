module

public import Unconditional.PiBoundKernel
public import Unconditional.ColumnFacts

@[expose] public section

/-! The two coordinate heat bounds used in Lemma 6.1.
The derivative bound is obtained directly by Bessel on the projected
product Gaussian. No estimate for a Riesz transform is needed in this step. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

variable {d : ℕ} {q : ℝ} {T : Rep}

def mask (s : Finset (Fin d)) (z : Point d) : Point d := fun i => if i ∈ s then z i else 0

theorem mask_measurable (s : Finset (Fin d)) : Measurable (mask s) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ s
  · simp only [mask, ite_eq_left hi]
    exact measurable_pi_apply i
  · simp only [mask, ite_eq_right hi]
    exact measurable_const

theorem weighted_H (s : Finset (Fin d)) :
    Weighted (scoreMeasure d 1) (mask s) (fun _ => 1) (H s) := by
  intro ξ
  simp only [one_mul, H_apply]
  exact coordinateFourier s ξ

theorem finite_H (s : Finset (Fin d)) : FiniteSymbol (H s) :=
  FiniteSymbol.kernel _ _ _ _ (mask_measurable s) (integrable_const _) (weighted_H s)

theorem weighted_grad_H (s : Finset (Fin d)) {i : Fin d} (hi : i ∈ s) :
    Weighted (scoreMeasure d 1) (mask s) (score 1 i) (grad (H s) i) := by
  intro ξ
  rw [grad, H_apply]
  exact coordinateScoreFourier s hi ξ

theorem finite_grad_H (s : Finset (Fin d)) {i : Fin d} (hi : i ∈ s) :
    FiniteSymbol (grad (H s) i) :=
  FiniteSymbol.kernel _ _ _ _ (mask_measurable s)
    ((score_memLp 1 i).integrable (by norm_num)) (weighted_grad_H s hi)

theorem heat_apply (h : KernelAction T) (hq : 1 < q) (s : Finset (Fin d)) (f : X d q) :
    (T d q (H s) f : Point d → ℂ) =ᵐ[volume] heatOn s f := by
  simpa only [one_mul] using! h d q hq _ (scoreMeasure d 1) (mask s) (fun _ => 1) (H s)
    (mask_measurable s) (integrable_const _) (weighted_H s) f f (Filter.EventuallyEq.rfl)

private theorem vector_estimate {s : Finset (Fin d)} {f : X d q} {C : ℝ}
    (hq : 1 < q) (hC : 0 < C) (v : s → X d q) (g : Column d)
    (he : ∀ j : s, (v j : Point d → ℂ) =ᵐ[volume] g j.val)
    (h : eLpNorm (squareFn s g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume) :
    ‖vectorLp v‖ ≤ C * ‖f‖ := by
  rw [vector_norm s hq.le v g he, Lp.norm_def]
  rw [← lpIndex_eq hq.le] at h ⊢
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h

theorem pi_transfer (h : KernelAction T) {C : ℝ} (hq : 1 < q) (hC : 0 < C)
    (hp : PiBound q C) (d : ℕ) (s : Finset (Fin d)) : V T q s (proj s) C := by
  intro f
  have hf : MemLp (f : Point d → ℂ) (ENNReal.ofReal q) volume := by
    rw [← lpIndex_eq hq.le]
    exact Lp.memLp f
  refine vector_estimate (f := f) (s := s) hq hC _ (piColumn s f) ?_ (hp d s f hf).2.2
  intro j
  rw [proj_eq j.property, map_sub, sub_apply]
  exact (Lp.coeFn_sub _ _).trans ((heat_apply h hq (s.erase j.val) f).sub (heat_apply h hq s f))

theorem heat_gradient (h : KernelAction T) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℝ), 2 ≤ q → ∀ d : ℕ, ∀ s : Finset (Fin d),
      V T q s (grad (H s)) A := by
  refine ⟨scoreConstant, scoreConstant_pos, ?_⟩
  intro q hq d s f
  have hq' : 1 < q := by linarith
  have hf : MemLp (f : Point d → ℂ) (ENNReal.ofReal q) volume := by
    rw [← lpIndex_eq hq'.le]
    exact Lp.memLp f
  let g : Column d := fun i x => ∫ y, score 1 i y * f (x - mask s y) ∂scoreMeasure d 1
  let v : s → X d q := fun j => T d q (grad (H s) j.val) f
  have heq : ∀ j : s, (v j : Point d → ℂ) =ᵐ[volume] g j.val := by
    intro j
    exact h d q hq' _ (scoreMeasure d 1) (mask s) (score 1 j.val) _
      (mask_measurable s) ((score_memLp 1 j.val).integrable (by norm_num))
      (weighted_grad_H s j.property) f f Filter.EventuallyEq.rfl
  refine vector_estimate (f := f) (s := s) hq' scoreConstant_pos v g heq ?_
  refine vector_transfer (μ := scoreMeasure d 1) hq scoreConstant_pos.le hf
    (mask_measurable s) (squareFn s g) (squareFn_of_lp_column s v g heq).1 ?_
  intro x hx
  rw [squareFn, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have he (i : Fin d) (y : Point d) : conj (score 1 i y) = score 1 i y := Complex.conj_ofReal _
  have hb := integral_bessel s (fun y => f (x - mask s y)) (score 1) scoreConstant hx
    (fun i _ => score_memLp 1 i) (fun _ _ _ _ hij => score_orthogonal 1 hij)
    (fun i _ => by simpa only [mul_one] using score_moment (R := 1) one_pos i)
  simpa only [he] using hb

end Unconditional.ColumnCalc
