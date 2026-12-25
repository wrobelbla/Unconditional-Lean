module

public import Unconditional.ColumnFacts
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! The real linear span of weighted kernel transforms is an algebra. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {a c : Sym d}
  {Ω Υ : Type} [MeasurableSpace Ω] [MeasurableSpace Υ]
  {μ : Measure Ω} {ν : Measure Υ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {z : Ω → Point d} {w : Υ → Point d} {b : Ω → ℂ} {e : Υ → ℂ}

theorem weighted_mul (ha : Weighted μ z b a) (hc : Weighted ν w e c) :
    Weighted (μ.prod ν) (fun u => z u.1 + w u.2) (fun u => b u.1 * e u.2) (a * c) := by
  intro ξ
  rw [Pi.mul_apply, ← ha ξ, ← hc ξ, ← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have hd : dot (z u.1 + w u.2) ξ = dot (z u.1) ξ + dot (w u.2) ξ := by
    simp [dot, add_mul, Finset.sum_add_distrib]
  dsimp only
  rw [hd, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm]


/-- The linear span is already closed under multiplication, even though
the constructor for multiplication is absent. -/
inductive KernelSpan {d : ℕ} : Sym d → Prop where
  | kernel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (z : Ω → Point d) (b : Ω → ℂ) (m : Sym d) :
      Measurable z → Integrable b μ → Weighted μ z b m → KernelSpan m
  | sub {a b : Sym d} : KernelSpan a → KernelSpan b → KernelSpan (a-b)
  | smul (v : ℝ) {a : Sym d} : KernelSpan a → KernelSpan (v • a)

theorem KernelSpan.mul (ha : KernelSpan a) (hc : KernelSpan c) : KernelSpan (a*c) := by
  induction ha with
  | kernel μ z b m hz hb hw =>
    induction hc with
    | kernel ν w e n hw' he hn =>
      exact .kernel (μ.prod ν) _ _ _ ((hz.comp measurable_fst).add (hw'.comp measurable_snd))
        (hb.mul_prod he) (weighted_mul hw hn)
    | sub _ _ ih ih' => rw [mul_sub]; exact ih.sub ih'
    | smul v _ ih => rw [mul_smul_comm]; exact ih.smul v
  | sub _ _ ih ih' => rw [sub_mul]; exact ih.sub ih'
  | smul v _ ih => rw [smul_mul_assoc]; exact ih.smul v

theorem finite_in_kernelSpan (h : FiniteSymbol a) : KernelSpan a := by
  induction h with
  | kernel μ z b m hz hb hm => exact .kernel μ z b m hz hb hm
  | sub _ _ ih ih' => exact ih.sub ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | smul v _ ih => exact ih.smul v
  | one =>
    refine .kernel (Measure.dirac (0 : Point d)) id (fun _ => 1) _ measurable_id
      (integrable_const _) ?_
    intro ξ
    simp [dot]

end Unconditional.ColumnCalc
