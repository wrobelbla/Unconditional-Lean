module

public import Unconditional.Supplement.Consequences

@[expose] public section

namespace PaperCheck.PL
open MeasureTheory Set Real Unconditional
open scoped ENNReal

/-- The nonnegative convolution in the extended reals. -/
theorem convolution {d : ℕ} {a b : ℝ} {f g : Point d → ℝ}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (f₀ : ∀ x, 0 ≤ f x) (g₀ : ∀ x, 0 ≤ g x)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (lf : ∀ x y, f x ^ a * f y ^ b ≤ f (a • x + b • y))
    (lg : ∀ x y, g x ^ a * g y ^ b ≤ g (a • x + b • y)) (x y : Point d) :
    (∫⁻ u, ENNReal.ofReal (f (x-u) * g u)) ^ a * (∫⁻ v, ENNReal.ofReal (f (y-v) * g v)) ^ b ≤
      ∫⁻ w, ENNReal.ofReal (f (a • x + b • y - w) * g w) := by
  refine marginal (F := fun x u => f (x-u) * g u) (fun z => ?_) ha hb hab ?_ x y
  · simp only [sub_eq_add_neg]
    exact (hf.comp_quasiMeasurePreserving
      ((measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)).quasiMeasurePreserving).mul hg
  intro p q u v
  rw [Real.mul_rpow (f₀ _) (g₀ _),Real.mul_rpow (f₀ _) (g₀ _),
    mul_mul_mul_comm,show a • p + b • q - (a • u + b • v) =
      a • (p-u) + b • (q-v) by rw [smul_sub,smul_sub]; abel]
  exact mul_le_mul (lf _ _) (lg _ _)
    (mul_nonneg (Real.rpow_nonneg (g₀ _) _) (Real.rpow_nonneg (g₀ _) _)) (f₀ _)
end PaperCheck.PL
