module

public import Unconditional.Supplement.Prekopa

@[expose] public section

/-! Two consequences of the pointwise Prékopa–Leindler theorem. -/

namespace PaperCheck.PL
open MeasureTheory Set Real Unconditional
open scoped ENNReal

variable {d m : ℕ} {a b : ℝ}

theorem brunnMinkowski {A B C : Set (Point d)} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hC : NullMeasurableSet C volume)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (h : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    volume A ^ a * volume B ^ b ≤ volume C := by
  classical
  let I := fun S : Set (Point d) => S.indicator (fun _ => (1 : ℝ))
  have eq {S : Set (Point d)} (hs : NullMeasurableSet S volume) :
      volume S = ∫⁻ x, ENNReal.ofReal (I S x) := by
    have e : (fun x => ENNReal.ofReal (I S x)) = S.indicator (fun _ => (1:ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [I,indicator,hx]
    rw [e,lintegral_indicator₀ hs]
    simp
  rw [eq hA,eq hB,eq hC]
  apply extended (aemeasurable_const.indicator₀ hA) (aemeasurable_const.indicator₀ hB)
    (aemeasurable_const.indicator₀ hC) ha hb hab
  intro x y
  have h₀ : 0 ≤ I C (a • x + b • y) := indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · simp [indicator,hx,hy,h x hx y hy]
    · rw [indicator_of_notMem hy,Real.zero_rpow hb.ne',mul_zero]
      exact h₀
  · rw [indicator_of_notMem hx,Real.zero_rpow ha.ne',zero_mul]
    exact h₀

/-- Section integrals may be infinite. -/
theorem marginal {F : Point d → Point m → ℝ} (hF : ∀ x, AEMeasurable (F x) volume)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hl : ∀ x y u v, F x u ^ a * F y v ^ b ≤ F (a • x + b • y) (a • u + b • v))
    (x y : Point d) :
    (∫⁻ u, ENNReal.ofReal (F x u)) ^ a * (∫⁻ v, ENNReal.ofReal (F y v)) ^ b ≤
      ∫⁻ w, ENNReal.ofReal (F (a • x + b • y) w) :=
  extended (hF x) (hF y) (hF _) ha hb hab (hl x y)

end PaperCheck.PL
