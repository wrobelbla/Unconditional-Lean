module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interpolation exponents in Theorem 4.3

The numerical interpolation inequality can be proved with `q = (p+1)/2`.
The operator input to `first_estimate` is the interpolation bound before
taking advantage of the choice of `q` and the relation between `R` and `u`.
-/

namespace Unconditional
open Finset

/-- An explicit choice of the lower interpolation exponent. -/
theorem interpolation_parameters {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) :
    ∃ q θ : ℝ, 1 < q ∧ q < p ∧ 0 < θ ∧ θ < 1 ∧
      1 / p = (1 - θ) / 2 + θ / q ∧ (p - 1) / 2 ≤ 1 - θ := by
  let q := (p + 1) / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hqp : q < p := by dsimp [q]; linarith
  have hq₂ : 0 < 2 - q := by linarith
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  have hd := mul_pos hp₀ hq₂
  refine ⟨q, q * (2 - p) / (p * (2 - q)), hq, hqp,
    div_pos (mul_pos hq₀ (sub_pos.mpr hp₂)) hd, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hd]
    linarith
  · field_simp
    ring
  · rw [le_sub_comm, div_le_iff₀ hd]
    dsimp [q]
    have h : 0 ≤ (p - 1) * ((p - 3 / 2) ^ 2 + 7 / 4) :=
      mul_nonneg (sub_nonneg.mpr hp.le) (by positivity)
    linarith only [h]

/-- The arithmetic consequence of interpolating the `L²` and `L^q` bounds.
The constant has no dependence on the radius or smoothing parameter. -/
theorem interpolation_gain {p θ A B R u : ℝ} {N : ℕ}
    (hθ : (p - 1) / 2 ≤ 1 - θ) (hA : 0 < A) (hB : 0 < B)
    (hR : 0 < R) (hu : 0 < u) (hu' : u ≤ 1) :
    (A * (R * u ^ N)) ^ (1 - θ) * (B * (2 ^ N * R)) ^ θ ≤
      A ^ (1 - θ) * (B * 2 ^ N) ^ θ * (R * u ^ ((N : ℝ) * (p - 1) / 2)) := by
  have hpow : (u ^ N) ^ (1 - θ) = u ^ ((N : ℝ) * (1 - θ)) := by
    rw [Real.rpow_mul hu.le, Real.rpow_natCast]
  have hRpow : R ^ (1 - θ) * R ^ θ = R := by
    rw [← Real.rpow_add hR, sub_add_cancel, Real.rpow_one]
  have huN : u ^ ((N : ℝ) * (1 - θ)) ≤ u ^ ((N : ℝ) * (p - 1) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge hu hu'
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _)
  calc
    _ = A ^ (1 - θ) * (B * 2 ^ N) ^ θ *
        ((R ^ (1 - θ) * R ^ θ) * u ^ ((N : ℝ) * (1 - θ))) := by
      rw [← mul_assoc B, Real.mul_rpow hA.le (by positivity),
        Real.mul_rpow hR.le (by positivity), Real.mul_rpow (mul_nonneg hB.le
          (pow_nonneg zero_le_two N)) hR.le, hpow]
      ring
    _ ≤ _ := by
      rw [hRpow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huN hR.le) (by positivity)

/-- Theorem 4.3 conditional on the interpolated norm bounds. Its conclusion
is the first estimate in `bootstrap_of_split`. -/
theorem first_estimate {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) (F : ∀ i, ℝ → ℝ → E i)
    (hinterp : ∀ q θ : ℝ, 1 < q → q < p → 0 < θ → θ < 1 →
      1 / p = (1 - θ) / 2 + θ / q → ∀ N : ℕ, 0 < N →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i (R u : ℝ),
      1 ≤ R → 0 < u → (N : ℝ) * u ≤ 1 →
      ‖∑ n ∈ range (N + 1), ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F i R (n * u)‖ ≤
        (A * (R * u ^ N)) ^ (1 - θ) * (B * (2 ^ N * R)) ^ θ) :
    ∀ N : ℕ, 0 < N → ∃ A : ℝ, 0 < A ∧ ∀ i (R u : ℝ),
      1 ≤ R → 0 < u → (N : ℝ) * u ≤ 1 → R * u ^ ((N : ℝ) * (p - 1) / 2) ≤ 1 →
      ‖∑ n ∈ range (N + 1), ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F i R (n * u)‖ ≤ A := by
  intro N hN
  obtain ⟨q, θ, hq, hqp, hθ, hθ', hrel, hgain⟩ := interpolation_parameters hp hp₂
  obtain ⟨A, B, hA, hB, hbound⟩ := hinterp q θ hq hqp hθ hθ' hrel N hN
  refine ⟨A ^ (1 - θ) * (B * 2 ^ N) ^ θ, by positivity, ?_⟩
  intro i R u hR hu hNu hsave
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN
  have hu' := (le_mul_of_one_le_left hu.le hN').trans hNu
  exact (hbound i R u hR hu hNu).trans
    ((interpolation_gain (N := N) hgain hA hB (zero_lt_one.trans_le hR) hu hu').trans
      (mul_le_of_le_one_right (by positivity) hsave))

end Unconditional
