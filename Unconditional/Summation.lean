module

public import Unconditional.FiniteMaximal
public import Unconditional.Mixture
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-! A dyadic summation step in the reduction of §1, for any approximate
identity. The constant in the conclusion does not depend on S. -/
noncomputable section
namespace Unconditional
open Filter MeasureTheory Finset
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Norm of any partial sum of the dyadic majorants. -/
private theorem partial_norm_le {p A b : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hb' : b < 1) (B : ℝ≥0∞) (g : ℕ → X → ℝ)
    (hn : ∀ j, eLpNorm (g j) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A * b ^ j) * B)
    (n : ℕ) :
    eLpNorm (∑ j ∈ range n, g j) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (A * (1 - b)⁻¹) * B := by
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  refine (sum_le_sum (fun j _ => hn j)).trans ?_
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hA (pow_nonneg hb j)),
    ← Finset.mul_sum]
  have h := hasSum_geometric_of_lt_one hb hb'
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left ((h.summable.sum_le_tsum (range n) (fun j _ => pow_nonneg hb j)).trans_eq h.tsum_eq) hA

/-- The scale zero term and the successive differences. -/
def increment (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => a 0
  | n + 1 => a (n + 1) - a n

private theorem telescoping (a : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range (n + 1), increment a j = a n := by
  induction n with
  | zero => simp [increment]
  | succ n ih => rw [sum_range_succ, ih, increment, add_sub_cancel]

/-- Passing to the limit requires no uniformity of convergence in the
radii. Fatou is applied only once, to a sequence of positive majorants. -/
theorem dyadic_summation {p A b : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hb' : b < 1) (B : ℝ≥0∞) (g : ℕ → X → ℝ)
    (hm : ∀ j, AEStronglyMeasurable (g j) μ)
    (hn : ∀ j, eLpNorm (g j) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A * b ^ j) * B)
    {ι : Type*} [Countable ι] (a : ι → X → ℕ → ℂ) (L : ι → X → ℂ)
    (hL : ∀ i, Measurable (L i))
    (hlim : ∀ i x, Tendsto (a i x) atTop (𝓝 (L i x)))
    (hdom : ∀ᵐ x ∂μ, ∀ i j, ‖increment (a i x) j‖ ≤ g j x) :
    eLpNorm (fun x => ⨆ i, ‖L i x‖ₑ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (A * (1 - b)⁻¹) * B := by
  let G (n : ℕ) := ∑ j ∈ range (n + 1), g j
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmG (n : ℕ) : AEStronglyMeasurable (G n) μ :=
    by
      change AEStronglyMeasurable (fun x => (∑ j ∈ range (n+1), g j) x) μ
      simp only [Finset.sum_apply]
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => hm j
  have hpow (n : ℕ) : AEMeasurable (fun x => ‖G n x‖ₑ ^ p) μ :=
    (hmG n).eNorm.pow_const _
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [norm_pow_eq hp0 (Measurable.iSup fun i => (hL i).eNorm).aestronglyMeasurable]
  apply le_trans _ ((lintegral_liminf_le' (u := atTop) hpow).trans
    (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall
      (fun n => show (∫⁻ x, ‖G n x‖ₑ ^ p ∂μ) ≤
        (ENNReal.ofReal (A * (1 - b)⁻¹) * B) ^ p from by
          rw [← norm_pow_eq hp0 (hmG n)]
          exact ENNReal.rpow_le_rpow (partial_norm_le hp hA hb hb' B g hn (n+1)) hp0.le)))))
  apply lintegral_mono_ae
  filter_upwards [hdom] with x hx
  simp only [eNorm_eq_self]
  have hr : (⨆ i, ‖L i x‖ₑ) ^ p = ⨆ i, ‖L i x‖ₑ ^ p :=
    (ENNReal.orderIsoRpow p hp0).map_iSup (fun i => ‖L i x‖ₑ)
  rw [hr]
  refine iSup_le fun i => ?_
  have hconv : Tendsto (fun n => ‖a i x n‖ₑ ^ p) atTop (𝓝 (‖L i x‖ₑ ^ p)) :=
    (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp (hlim i x).eNorm
  refine le_trans (le_of_eq hconv.liminf_eq.symm) (liminf_le_liminf ?_)
  refine Eventually.of_forall fun n => ENNReal.rpow_le_rpow ?_ hp0.le
  rw [← telescoping (a i x) n, ← ofReal_norm, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hx i j)).trans ?_)
  simp only [G, Finset.sum_apply, Real.norm_eq_abs]
  exact le_abs_self _

end Unconditional
