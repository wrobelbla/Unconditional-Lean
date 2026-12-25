module

public import Unconditional.SupportMarginal
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! A uniform upper bound for the isotropic scale follows from a single
coordinate tail estimate. Integer strips suffice and no independence of
the coordinates is used. -/
noncomputable section
namespace Unconditional
open MeasureTheory Real
open scoped ENNReal

def IsotropicScaleUpper (C : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ G : Body d, volume G.carrier = 1 →
    ∀ σ : ℝ, 0 < σ → ScalarCovariance (volume.restrict G.carrier) σ → σ ≤ C

private def stripCost (n : ℕ) := 2 * ((n:ℝ)^2 + 1)

private theorem stripCost_pos (n : ℕ) : 0 < stripCost n := by unfold stripCost; positivity

theorem scalarCovariance_coord {d : ℕ} {μ : Measure (Point d)} {σ : ℝ}
    (h : ScalarCovariance μ σ) (i : Fin d) : (∫ x, x i ^ 2 ∂μ) = σ^2 := by
  simpa [dot, Pi.single_apply] using h (Pi.single i (1:ℝ))

private theorem strip_cost_bound (x : ℝ) :
    x ^ 2 ≤ stripCost ⌊|x|⌋₊ := by
  let n : ℝ := ⌊|x|⌋₊
  have hx : |x| ≤ n + 1 := (Nat.lt_floor_add_one |x|).le
  have hb := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hb
  change x ^ 2 ≤ 2 * (n ^ 2 + 1)
  nlinarith [sq_nonneg (n - 1)]

private theorem strip_bound {d : ℕ} (i : Fin d) (G : Body d)
    {r : ℝ} (hr : 0 < r)
    (ht : ∀ n : ℕ, (volume.restrict G.carrier).real {x | (n:ℝ) ≤ |x i|} ≤ exp (-r * n)) :
    (∫ x in G.carrier, x i ^ 2) ≤ ∑' n : ℕ, stripCost n * exp (-r*n) := by
  have hs : Summable (fun n : ℕ => stripCost n * exp (-r*n)) := by
    simpa only [stripCost, mul_assoc, add_mul, pow_zero] using
      ((summable_pow_mul_exp_neg_nat_mul 2 hr).add
        (summable_pow_mul_exp_neg_nat_mul 0 hr)).mul_left 2
  have hn (n : ℕ) : 0 ≤ stripCost n * exp (-r * n) :=
    mul_nonneg (stripCost_pos n).le (exp_pos _).le
  have hi : IntegrableOn (fun x : Point d => x i ^ 2) G.carrier :=
    ((continuous_apply i).pow 2).continuousOn.integrableOn_compact G.compact
  let : IsFiniteMeasure (volume.restrict G.carrier) :=
    isFiniteMeasure_restrict.mpr G.compact.measure_lt_top.ne
  let A (n : ℕ) := {x : Point d | (n:ℝ) ≤ |x i|}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_apply i)).measurable
  let F (n : ℕ) := (A n).indicator (fun _ => ENNReal.ofReal (stripCost n))
  have hf (n : ℕ) : Measurable (F n) := measurable_const.indicator (hm n)
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hn)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hn hs, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => sq_nonneg (x i))]
  calc
    _ ≤ ∫⁻ x in G.carrier, ∑' n : ℕ, F n x := by
      apply lintegral_mono
      intro x
      apply le_trans _ (le_tsum (f := fun n => F n x) ⌊|x i|⌋₊)
      dsimp only [F]
      rw [Set.indicator_of_mem (show x ∈ A ⌊|x i|⌋₊ from Nat.floor_le (abs_nonneg (x i)))]
      exact ENNReal.ofReal_le_ofReal (strip_cost_bound _)
    _ ≤ _ := by
      rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
      apply tsum_le_tsum
      intro n
      dsimp only [F]
      rw [lintegral_indicator (hm n), setLIntegral_const, ENNReal.ofReal_mul (stripCost_pos n).le]
      have h := ENNReal.ofReal_le_ofReal (ht n)
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_lt_top _ _).ne] at h
      exact mul_le_mul_of_nonneg_left h bot_le

theorem upper_of_tails (h : JointUpperTail) : ∃ C : ℝ, 0 < C ∧ IsotropicScaleUpper C := by
  let r := 2 / Real.sqrt 6
  have hr : 0 < r := by unfold r; positivity
  let M := ∑' n : ℕ, stripCost n * exp (-r*n)
  refine ⟨1 + √M, by positivity, ?_⟩
  intro d hd G hv σ hσ hcov
  let i : Fin d := ⟨0,hd⟩
  have hg : Isotropic G := ⟨hv, σ, hσ, hcov⟩
  have hu : σ ^ 2 ≤ M := by
    rw [← scalarCovariance_coord hcov i]
    apply strip_bound i G hr
    intro n
    simpa only [r, Finset.sum_singleton, Finset.mem_singleton,
      Set.iInter_iInter_eq_left] using
      h d hd G hg {i} (fun _ => (n:ℝ)) (fun _ => Nat.cast_nonneg _)
  exact (le_sqrt_of_sq_le hu).trans (le_add_of_nonneg_left zero_le_one)

end Unconditional
