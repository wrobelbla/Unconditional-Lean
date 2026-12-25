module

public import Unconditional.VectorTransfer
public import Unconditional.Orthogonal
public import Unconditional.Bessel

@[expose] public section

/-! The key convolution estimate of §5 in product probability form.
The proof uses Bessel directly in the auxiliary variables (y,z). -/
noncomputable section
namespace Unconditional
open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

variable {d : ℕ} {ι : Type*}

def vectorConvolution (s : Finset ι) (μ ν : Measure (Point d))
    (b c : ι → Point d → ℂ) (f : Point d → ℂ) (x : Point d) : ℝ :=
  Real.sqrt (∑ i ∈ s, ‖∫ ω, conj (coeffProd b c i ω) * f (x - (ω.1 + ω.2))
    ∂(μ.prod ν)‖ ^ 2)

theorem vector_convolution_bound {μ ν : Measure (Point d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Finset ι) (b c : ι → Point d → ℂ) {A B p : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 2 ≤ p)
    (hb : ∀ i ∈ s, MemLp (b i) 2 μ ∧ (∫ x, ‖b i x‖ ^ 2 ∂μ) ≤ A ^ 2)
    (hc : ∀ i ∈ s, MemLp (c i) 2 ν ∧ (∫ y, ‖c i y‖ ^ 2 ∂ν) ≤ B ^ 2)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ y, conj (c i y) * c j y ∂ν) = 0)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    AEStronglyMeasurable (vectorConvolution s μ ν b c f) volume ∧
    eLpNorm (vectorConvolution s μ ν b c f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (A * B) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨hl, hm, hor⟩ := coeffProd_orthogonal s b c
    (fun i hi => (hb i hi).1) (fun i hi => (hc i hi).1) ho
  let u := fun ω : Point d × Point d => ω.1 + ω.2
  have hu : Measurable u := measurable_fst.add measurable_snd
  have hw : AEStronglyMeasurable (vectorConvolution s μ ν b c f) volume := by
    have hF := (random_translation (μ := μ.prod ν) (show 0 < p by linarith) hf hu).1.aestronglyMeasurable
    unfold vectorConvolution
    apply Real.continuous_sqrt.comp_aestronglyMeasurable
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    have hu' : AEStronglyMeasurable (fun z : Point d × Point d × Point d =>
        conj (coeffProd b c i z.2)) (volume.prod (μ.prod ν)) :=
      Complex.continuous_conj.comp_aestronglyMeasurable (hl i hi).aestronglyMeasurable.comp_snd
    exact (hu'.mul hF).integral_prod_right'.norm.pow 2
  refine ⟨hw, ?_⟩
  · apply vector_transfer (μ := μ.prod ν) hp (mul_nonneg hA hB) hf hu _ hw
    intro x hx
    rw [vectorConvolution, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine integral_bessel s (fun ω => f (x - u ω)) (coeffProd b c) (A * B) hx hl hor ?_
    intro i hi
    rw [hm i hi, mul_pow]
    exact mul_le_mul (hb i hi).2 (hc i hi).2
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

end Unconditional
