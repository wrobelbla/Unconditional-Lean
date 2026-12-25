module

public import Unconditional.Difference
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The scalar part of Lemma 4.1

Starting with the conclusion of Theorem 3.1 for a fixed multiplier value,
we prove the full pointwise bound needed before applying Plancherel. The
constant is explicit and independent of the dimension.
-/

noncomputable section
namespace Unconditional
open Finset Real

variable {d : ℕ}

/-- Symbol of the difference between the identity and one coordinate heat operator. -/
def heatGap (ξ : Fin d → ℝ) (j : Fin d) : ℝ := 1 - exp (-π * ξ j ^ 2)

theorem heatGap_mem (ξ : Fin d → ℝ) (j : Fin d) : heatGap ξ j ∈ Set.Icc (0 : ℝ) 1 := by
  have h : -π * ξ j ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le)
    (sq_nonneg _)
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr h), sub_le_self _ (exp_pos _).le⟩

theorem sum_heatGap_le (ξ : Fin d → ℝ) :
    ∑ i, heatGap ξ i ≤ π * ∑ i, min 1 (ξ i ^ 2) := by
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  rcases le_total 1 (ξ i ^ 2) with h | h
  · rw [min_eq_left h, mul_one]
    exact (heatGap_mem ξ i).2.trans (by linarith [two_le_pi])
  · rw [min_eq_right h]
    unfold heatGap
    linarith [add_one_le_exp (-π * ξ i ^ 2)]

theorem le_sum_heatGap (ξ : Fin d → ℝ) :
    (∑ i, min 1 (ξ i ^ 2)) ≤ 2 * ∑ i, heatGap ξ i := by
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  let t := min 1 (ξ i ^ 2)
  have ht0 : 0 ≤ t := le_min zero_le_one (sq_nonneg _)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht : t ≤ π * ξ i ^ 2 := (min_le_right _ _).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith [two_le_pi]))
  have hex : t + 1 ≤ exp (π * ξ i ^ 2) := (add_le_add_left ht 1).trans (add_one_le_exp _)
  have h : 2 * exp (-π * ξ i ^ 2) ≤ 2 - t := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    calc
      2 ≤ (2 - t) * (t + 1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hex (by linarith)
  change t ≤ 2 * (1 - exp (-π * ξ i ^ 2))
  linarith

/-- Scalar Gaussian factor in the multiplier of `T_R`. -/
theorem radial_gaussian_le {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R) :
    √s * exp (-π * s / R ^ 2) ≤ R := by
  rw [neg_mul, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h : √s / R ≤ π * s / R ^ 2 + 1 := by
    have hsq : (√s / R) ^ 2 = s / R ^ 2 := by rw [div_pow, sq_sqrt hs]
    rw [mul_div_assoc, ← hsq]
    nlinarith [sq_nonneg (√s / R - 1), mul_le_mul_of_nonneg_right two_le_pi
      (sq_nonneg (√s / R))]
  rw [mul_comm R, ← div_le_iff₀ hR]
  exact h.trans (add_one_le_exp _)

/-- Absorb the power of the sum of heat gaps into exponential decay. -/
theorem absorb_heatGap (ξ : Fin d → ℝ) (N : ℕ) {C c M : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hdec : M ≤ C * exp (-c * ∑ i, min 1 (ξ i ^ 2))) :
    M * (∑ i, heatGap ξ i) ^ N ≤ C * (N.factorial : ℝ) * (π / c) ^ N := by
  let S := ∑ i, min 1 (ξ i ^ 2)
  have hS : 0 ≤ S := sum_nonneg fun _ _ => le_min zero_le_one (sq_nonneg _)
  have hq : 0 ≤ ∑ i, heatGap ξ i := sum_nonneg fun i _ => (heatGap_mem ξ i).1
  have hfac : 0 < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have hpow : (c * S) ^ N ≤ exp (c * S) * (N.factorial : ℝ) :=
    (div_le_iff₀ hfac).mp (pow_div_factorial_le_exp _ (mul_nonneg hc.le hS) N)
  calc
    _ ≤ C * exp (-c * S) * (π * S) ^ N :=
      mul_le_mul hdec (pow_le_pow_left₀ hq (sum_heatGap_le ξ) _) (pow_nonneg hq _)
        (mul_nonneg hC (exp_pos _).le)
    _ = C * exp (-c * S) * (π / c) ^ N * (c * S) ^ N := by
      rw [mul_assoc (C * _), ← mul_pow, ← mul_assoc (π / c), div_mul_cancel₀ _ hc.ne']
    _ ≤ C * exp (-c * S) * (π / c) ^ N * (exp (c * S) * (N.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [neg_mul, exp_neg]
      field_simp

/-- Pointwise estimate in Lemma 4.1 with `M = ‖m_G(ξ)‖`. -/
theorem first_symbol_bound (ξ : Fin d → ℝ) (N : ℕ) {R u C c M : ℝ}
    (hR : 0 < R) (hu : 0 ≤ u) (hNu : (N : ℝ) * u ≤ 1) (hC : 0 ≤ C) (hc : 0 < c)
    (hM : 0 ≤ M) (hdec : M ≤ C * exp (-c * ∑ i, min 1 (ξ i ^ 2))) :
    √(∑ i, ξ i ^ 2) * exp (-π * (∑ i, ξ i ^ 2) / R ^ 2) * M *
      |dif u N (splitSymbol univ (heatGap ξ)) 0| ≤
      (C * (N.factorial : ℝ) * (π / c) ^ N) * R * u ^ N := by
  have hg := radial_gaussian_le (sum_nonneg (s := univ) (f := fun i => ξ i ^ 2)
    (fun _ _ => sq_nonneg _)) hR
  have hd := dif_splitSymbol_le univ (heatGap ξ) N u (fun i _ => heatGap_mem ξ i) hu hNu
  calc
    _ ≤ R * M * (u ^ N * (∑ i, heatGap ξ i) ^ N) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hg hM) hd (abs_nonneg _) (mul_nonneg hR.le hM)
    _ = (M * (∑ i, heatGap ξ i) ^ N) * R * u ^ N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (absorb_heatGap ξ N hC hc hdec) hR.le) (pow_nonneg hu _)

end Unconditional
