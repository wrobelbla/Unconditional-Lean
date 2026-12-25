module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! Product coefficients in the short-section argument of §5. -/

namespace Unconditional
open MeasureTheory
open scoped ComplexConjugate
noncomputable section

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def coeffProd (b : ι → X → ℂ) (c : ι → Y → ℂ) (i : ι) (z : X × Y) : ℂ :=
  b i z.1 * c i z.2

/-- The second factor alone supplies orthogonality. The first factors may
overlap and need not be orthogonal. -/
theorem coeffProd_orthogonal {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (s : Finset ι) (b : ι → X → ℂ) (c : ι → Y → ℂ)
    (hb : ∀ i ∈ s, MemLp (b i) 2 μ) (hc : ∀ i ∈ s, MemLp (c i) 2 ν)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ y, conj (c i y) * c j y ∂ν) = 0) :
    (∀ i ∈ s, MemLp (coeffProd b c i) 2 (μ.prod ν)) ∧
    (∀ i ∈ s, (∫ z, ‖coeffProd b c i z‖ ^ 2 ∂μ.prod ν) =
      (∫ x, ‖b i x‖ ^ 2 ∂μ) * ∫ y, ‖c i y‖ ^ 2 ∂ν) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∫ z, conj (coeffProd b c i z) * coeffProd b c j z ∂μ.prod ν) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hm : AEStronglyMeasurable (coeffProd b c i) (μ.prod ν) :=
      (hb i hi).aestronglyMeasurable.comp_fst.mul (hc i hi).aestronglyMeasurable.comp_snd
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    simp only [coeffProd, norm_mul, mul_pow]
    exact ((memLp_two_iff_integrable_sq_norm (hb i hi).aestronglyMeasurable).mp (hb i hi)).mul_prod
      ((memLp_two_iff_integrable_sq_norm (hc i hi).aestronglyMeasurable).mp (hc i hi))
  · intro i _
    simp only [coeffProd, norm_mul, mul_pow]
    exact integral_prod_mul (fun x => ‖b i x‖ ^ 2) (fun y => ‖c i y‖ ^ 2)
  · intro i hi j hj hij
    have he (z : X × Y) : conj (coeffProd b c i z) * coeffProd b c j z =
        (conj (b i z.1) * b j z.1) * (conj (c i z.2) * c j z.2) := by
      rw [coeffProd, coeffProd, map_mul, mul_mul_mul_comm]
    simp_rw [he]
    rw [integral_prod_mul (fun x => conj (b i x) * b j x)
      (fun y => conj (c i y) * c j y), ho i hi j hj hij, mul_zero]

end
end Unconditional
