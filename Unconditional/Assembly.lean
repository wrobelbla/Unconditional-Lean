module

public import Unconditional.Bootstrap
public import Unconditional.Difference

@[expose] public section

/-!
# From the two estimates to the subpower bound

For each index `i` and radius `R`, `F i R v` represents the operator
`T_R P_v`, hence `F i R 0` represents `T_R`. The codomain varies with `i`
so the dimensions of the underlying spaces may vary.
-/

namespace Unconditional

open Finset

/-- Sum the estimates for `v = n*u`. The constant is independent of every
parameter except the two input constants and the order of the difference. -/
theorem combined_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) {N : ℕ} {u A B D : ℝ} (hu : 0 < u) (hNu : (N : ℝ) * u ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfirst : ‖∑ n ∈ range (N + 1), ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F (n * u)‖ ≤ A)
    (hsecond : ∀ v : ℝ, 0 < v → v ≤ 1 → ‖F v‖ ≤ B * v⁻¹ * D) :
    ‖F 0‖ ≤ (A + 2 ^ N * B) * (1 + u⁻¹ * D) := by
  have htail : ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖F (n * u)‖ ≤ B * u⁻¹ * D := by
    intro n hn hN
    have hl : u ≤ n * u :=
      le_mul_of_one_le_left hu.le (by exact_mod_cast hn)
    have hr : (n : ℝ) * u ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hu.le).trans hNu
    exact (hsecond _ (hu.trans_le hl) hr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_anti₀ hu hl) hB) hD)
  have he := norm_le_of_split N (fun n => F (n * u)) A (B * u⁻¹ * D)
    (by positivity) hfirst htail
  simp only [Nat.cast_zero, zero_mul] at he
  refine he.trans ?_
  have h1 : 0 ≤ (2 : ℝ) ^ N * B := by positivity
  have h2 : 0 ≤ A * (u⁻¹ * D) := by positivity
  linarith only [h1, h2]

/-- End of Section 6, from Theorem 4.3, Corollary 6.2 and the crude linear
bound. The coefficient `2 * (p - 1)` is `2 / (p' - 1)`. -/
theorem bootstrap_of_split {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : ℝ} (hp : 1 < p) (F : ∀ i, ℝ → ℝ → E i)
    (hlinear : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ i R, 1 ≤ R → ‖F i R 0‖ ≤ K₀ * R)
    (hfirst : ∀ N : ℕ, 0 < N → ∃ A : ℝ, 0 < A ∧ ∀ i (R u : ℝ),
      1 ≤ R → 0 < u → (N : ℝ) * u ≤ 1 → R * u ^ ((N : ℝ) * (p - 1) / 2) ≤ 1 →
      ‖∑ n ∈ range (N + 1), ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F i R (n * u)‖ ≤ A)
    (hsecond : ∃ B : ℝ, 0 < B ∧ ∀ i (R v t : ℝ),
      1 ≤ R → 0 < v → v ≤ 1 → 0 < t → t ≤ 1 →
      ‖F i R v‖ ≤ B * v⁻¹ * (Real.sqrt (t⁻¹ * Real.log (2 * R)) +
        t ^ (2 * (p - 1)) * ‖F i R 0‖)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ i R, 1 ≤ R → ‖F i R 0‖ ≤ C * R ^ ε := by
  apply bootstrap hp (fun i R => ‖F i R 0‖) (fun _ _ _ => norm_nonneg _) hlinear
  intro N hN
  obtain ⟨A, hA, hfirst'⟩ := hfirst N hN
  obtain ⟨B, hB, hsecond'⟩ := hsecond
  refine ⟨A + 2 ^ N * B, by positivity, ?_⟩
  intro i R u t hR hu hNu ht ht' hsave
  exact combined_estimate (F i R) hu hNu hA.le hB.le
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)))
    (hfirst' i R u hR hu hNu hsave)
    (fun v hv hv' => hsecond' i R v t hR hv hv' ht ht')

end Unconditional
