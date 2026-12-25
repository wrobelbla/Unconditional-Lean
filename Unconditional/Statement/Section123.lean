module

public import Unconditional.Statement.PaperCheck
public import Unconditional.Statement.ExceptionalPoint
public import Unconditional.Supplement.GeneralKhintchine

@[expose] public section

/-! The sharp constants and supplementary estimates from Sections 2 and 3. -/

noncomputable section
namespace PaperCheck
open MeasureTheory Unconditional Article
open scoped ENNReal

/-- An elementary indicator test, avoiding differentiation theorems. -/
theorem one_le_body_constant {p C : ℝ} (hp : 1 < p)
    (h : bodies p ≤ ENNReal.ofReal C) : 1 ≤ C := by
  let G := ExceptionalPoint.unit
  let U := Metric.ball (0 : Point 1) 1
  let f := U.indicator (fun _ => (1 : ℂ))
  have hm : MeasurableSet U := measurableSet_ball
  have ht : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < volume U := Metric.isOpen_ball.measure_pos volume
    ⟨0,Metric.mem_ball_self zero_lt_one⟩
  have hf : MemLp f (ENNReal.ofReal p) volume :=
    memLp_indicator_const _ hm.nullMeasurableSet _ (Or.inr ht)
  let N := eLpNorm f (ENNReal.ofReal p) volume
  have hN : N ≠ 0 := by
    unfold N f
    rw [eLpNorm_indicator_const hm.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne' ENNReal.ofReal_ne_top,
      eNorm_one, one_mul]
    exact (ENNReal.rpow_pos hpos ht).ne'
  have ha : ∀ᵐ y ∂G.uniform, y ∈ G.carrier := by
    rw [ae_iff, G.uniform_apply]
    change _ * volume (G.carrierᶜ ∩ G.carrier) = 0
    simp
  have step (x : Point 1) : ‖f x‖ₑ ≤ ‖maximal G.uniform f x‖ₑ := by
    by_cases hx : x ∈ U
    · have hnx : ‖x‖ < 1 := by simpa [U,Metric.mem_ball] using hx
      let t := (1 - ‖x‖)/2
      have ht' : 0 < t := by unfold t; linarith
      have he : avg G.uniform f t x = 1 := by
        have hc : (fun y => f (x - t • y)) =ᵐ[G.uniform] fun _ => (1 : ℂ) := by
          filter_upwards [ha] with y hy
          have hny : ‖y‖ ≤ 1 := by simpa [G,ExceptionalPoint.unit,Metric.mem_closedBall] using hy
          have hb : ‖x - t • y‖ < 1 := by
            refine (norm_sub_le _ _).trans_lt ?_
            rw [norm_smul, Real.norm_of_nonneg ht'.le]
            have := mul_le_mul_of_nonneg_left hny ht'.le
            unfold t at *
            linarith
          exact Set.indicator_of_mem (by simpa [U,Metric.mem_ball] using hb : x - t • y ∈ U) _
        exact (integral_congr_ae hc).trans (by simp)
      rw [eNorm_eq_self]
      refine le_trans ?_ (avg_le_maximal G.uniform f ht' x)
      rw [he, show f x = 1 from Set.indicator_of_mem hx _]
    · simp [f, Set.indicator_of_notMem hx]
  have hineq : N ≤ ENNReal.ofReal C * N :=
    (eLpNorm_mono_eNorm hf.aestronglyMeasurable step).trans
      (((fixed11 p C hp).mp h 1 zero_lt_one G f hf).2)
  have he := mul_le_mul_of_nonneg_right hineq (show 0 ≤ N⁻¹ from bot_le)
  rw [mul_assoc, ENNReal.mul_inv_cancel hN hf.ne, mul_one] at he
  exact ENNReal.one_le_ofReal.mp he

/-- The transfer in Section 1 preserves every admissible constant, including
the case of a law supported at zero. -/
theorem sameConstant {p : ℝ} (hp : 1 < p) (C : ℝ) :
    bodies p ≤ ENNReal.ofReal C ↔ laws p ≤ ENNReal.ofReal C := by
  constructor
  · intro h
    have hc := one_le_body_constant hp h
    have hp0 := zero_lt_one.trans hp
    apply (fixed12 p C hp).mpr
    intro d hd L
    rcases representation d hd L with he | ⟨k,hk,_,ρ,M,G,hprob,hm,hr,hG,D,hj⟩
    · rw [he]
      exact strongBound_dirac d p C hc
    let : IsProbabilityMeasure (densityLaw ρ) := hprob
    exact strongBound_of_slice D hp0 (zero_lt_one.trans_le hc)
      (strongBound_densityLaw hm hr G hG hp ((fixed11 p C hp).mp h k hk))
      (D.measurable_maximal hj hp0 (fun _ hf x _ ht => density_continuousAt hm hr G hG hp hf x ht))
  · intro h
    exact (fixed11 p C hp).mpr fun d hd G =>
      (fixed12 p C hp).mp h d hd (G.asLaw PilotLean.A.solved)

/-- Equality of sharp constants independently of either maximal theorem. -/
theorem sharpEquality {p : ℝ} (hp : 1 < p) : bodies p = laws p := by
  apply le_antisymm
  · by_cases h : laws p = ⊤
    · rw [h]; exact le_top
    have H := (sameConstant hp (laws p).toReal).mpr (ENNReal.ofReal_toReal h).symm.le
    rwa [ENNReal.ofReal_toReal h] at H
  · by_cases h : bodies p = ⊤
    · rw [h]; exact le_top
    have H := (sameConstant hp (bodies p).toReal).mp (ENNReal.ofReal_toReal h).symm.le
    rwa [ENNReal.ofReal_toReal h] at H

end PaperCheck
end


/-! Complete statements for the intermediate results of Sections 2 and 3. -/
noncomputable section
namespace PaperCheck
open Unconditional Real

/-- An admissible constant in Proposition 2.2. -/
def distributionConstant : ℝ := 192 / (Real.sqrt (2 * Real.pi * Real.exp 1))⁻¹

theorem distributionConstant_pos : 0 < distributionConstant := by
  unfold distributionConstant
  positivity

/-- Proposition 2.2, including the tail exponent 2 / √6. -/
theorem prop22 : DistributionBounds distributionConstant :=
  distribution_of_bobkov (C := 192) (by norm_num) (by positivity)
    PilotLean.A.solved PilotLean.B.Density.borell PilotLean.A.Peak.peak scale_lower PilotLean.A.joint

/-- Proposition 2.3, for all coordinate subsets and all 1 < p < ∞. -/
theorem prop23 : ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ PiBound p C :=
  pi_bound (rota_starr_of_product PilotLean.C.solved PilotLean.C.Tower.martingales)

/-- Proposition 3.2 follows from the uniform estimate with C_A = 1.
The proof of Theorem 3.1 itself uses the independent bounded-frequency
argument in Unconditional.Fourier. -/
theorem prop32 (A : ℝ) (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G →
      ∀ (I : Finset (Fin d)) (ξ : Point d), (∀ i ∈ I, |ξ i| ≤ A) →
      ‖multiplier G ξ‖ ≤ exp (-c * ∑ i ∈ I, ξ i ^ 2) := by
  obtain ⟨c,hc,H⟩ := PilotLean.Check.fourier
  have ha := zero_lt_one.trans_le hA
  refine ⟨c / A ^ 2, by positivity, ?_⟩
  intro d hd G hG I ξ hξ
  have hi : ∑ i ∈ I, ξ i ^ 2 ≤ A ^ 2 * ∑ i, min 1 (ξ i ^ 2) := by
    rw [Finset.mul_sum]
    refine le_trans (b := ∑ i ∈ I, A ^ 2 * min 1 (ξ i ^ 2)) ?_
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (by intros; positivity))
    refine Finset.sum_le_sum fun i hi => ?_
    rcases le_total 1 (ξ i ^ 2) with h|h
    · rw [min_eq_left h,mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (ξ i)) (hξ i hi) 2
    · rw [min_eq_right h]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hA)
  refine (H d hd G hG ξ).trans (exp_le_exp.mpr ?_)
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left hi (show 0 ≤ c / A ^ 2 by positivity)).trans_eq
    (by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)])

/-- Proposition 3.3, with C₀ = 2 C_DE and no upper frequency restriction. -/
theorem prop33 : ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G →
    ∀ (ξ : Point d) (I : Finset (Fin d)), (∀ i ∈ I, ξ i ≠ 0) →
    ‖multiplier G ξ‖ ≤ ∏ i ∈ I, (2 / π + 2 * distributionConstant / |ξ i|) :=
  fun _ hd G hG ξ I => inverse_product_decay _ prop22 hd G hG ξ I

end PaperCheck
end
