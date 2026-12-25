module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The discrete differences in the first part of the splitting (Section 4)

The order-`N` difference of the symbol `p_v` is bounded using a discrete
product rule. This gives the pointwise estimate of Lemma 4.1 directly, without
the integral formula for the iterated difference.
-/

namespace Unconditional

open Finset

/-- Iterated difference in the sign convention of Section 4. -/
def dif (u : ℝ) (N : ℕ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (-1 : ℝ) ^ N * (fwdDiff u)^[N] f v

@[simp] theorem dif_zero (u : ℝ) (f : ℝ → ℝ) (v : ℝ) : dif u 0 f v = f v := by
  simp [dif]

theorem dif_succ (u : ℝ) (N : ℕ) (f : ℝ → ℝ) (v : ℝ) :
    dif u (N + 1) f v = dif u N f v - dif u N f (v + u) := by
  unfold dif
  rw [Function.iterate_succ_apply', pow_succ]
  unfold fwdDiff
  ring

/-- The binomial sum in the definition of `S_{N,u}`. -/
theorem dif_eq_sum (u : ℝ) (N : ℕ) (f : ℝ → ℝ) (v : ℝ) :
    dif u N f v = ∑ n ∈ range (N + 1),
      (-1 : ℝ) ^ n * (N.choose n : ℝ) * f (v + n * u) := by
  rw [dif, fwdDiff_iter_eq_sum_shift, mul_sum]
  refine sum_congr rfl ?_
  intro n hn
  have h : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
  have hsign : (-1 : ℝ) ^ N * (-1) ^ (N - n) = (-1) ^ n := by
    rw [← pow_add, show N + (N - n) = n + 2 * (N - n) by omega, pow_add, pow_mul]
    norm_num
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_assoc, hsign]

private theorem dif_const_succ (u c : ℝ) (n : ℕ) (v : ℝ) :
    dif u (n + 1) (fun _ => c) v = 0 := by
  induction n generalizing v with
  | zero => simp [dif_succ]
  | succ n ih => rw [dif_succ, ih, ih, sub_self]

/-- Product rule for adjoining a single affine factor to the symbol. -/
theorem dif_mul_affine (u a : ℝ) (N : ℕ) (f : ℝ → ℝ) (v : ℝ) :
    dif u (N + 1) (fun w => (1 - w * a) * f w) v =
      (1 - v * a) * dif u (N + 1) f v + ((N : ℝ) + 1) * u * a * dif u N f (v + u) := by
  induction N generalizing v with
  | zero => simp only [dif_succ, dif_zero, Nat.cast_zero]; ring
  | succ N ih =>
    rw [dif_succ, ih, ih, Nat.cast_succ]
    simp only [dif_succ]
    ring

private theorem two_terms_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (N : ℕ) :
    x ^ (N + 1) + ((N : ℝ) + 1) * y * x ^ N ≤ (x + y) ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    calc
      _ ≤ (x ^ (n + 1) + ((n : ℝ) + 1) * y * x ^ n) * (x + y) := by
        have h : 0 ≤ ((n : ℝ) + 1) * y ^ 2 * x ^ n := by positivity
        apply sub_nonneg.mp
        convert h using 1
        ring
      _ ≤ _ := by
        rw [pow_succ (x + y) (n + 1)]
        exact mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)

/-- Multiplier of the splitting operator `P_v` restricted to the coordinates in `s`. -/
def splitSymbol {ι : Type*} (s : Finset ι) (q : ι → ℝ) (v : ℝ) : ℝ :=
  ∏ j ∈ s, (1 - v * q j)

/-- All the differences have the expected sign on the admissible interval.
The upper estimate is uniform over the set of coordinates. -/
theorem dif_splitSymbol_mem {ι : Type*} (s : Finset ι) (q : ι → ℝ) (N : ℕ) (u v : ℝ)
    (hq : ∀ j ∈ s, q j ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hNu : v + (N : ℝ) * u ≤ 1) :
    dif u N (splitSymbol s q) v ∈ Set.Icc 0 (u ^ N * (∑ j ∈ s, q j) ^ N) := by
  classical
  induction s using Finset.induction_on generalizing N v with
  | empty =>
    have he : splitSymbol ∅ q = fun _ => 1 := by funext w; simp [splitSymbol]
    rw [he]
    cases N with
    | zero => simp
    | succ n => simp [dif_const_succ]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, q j ∈ Set.Icc (0 : ℝ) 1 :=
      fun j hj => hq j (mem_insert_of_mem hj)
    obtain ⟨hi0, hi1⟩ := hq i (mem_insert_self ..)
    have hsum : 0 ≤ ∑ j ∈ s, q j := sum_nonneg fun j hj => (hs j hj).1
    have hv1 : v ≤ 1 := le_trans (le_add_of_nonneg_right (by positivity)) hNu
    have ha : 0 ≤ 1 - v * q i :=
      sub_nonneg.mpr ((mul_le_of_le_one_left hi0 hv1).trans hi1)
    have hb : 1 - v * q i ≤ 1 := sub_le_self _ (mul_nonneg hv hi0)
    have hins : splitSymbol (insert i s) q =
        fun w => (1 - w * q i) * splitSymbol s q w := by
      funext w
      simp [splitSymbol, hi]
    rw [hins, sum_insert hi]
    cases N with
    | zero =>
      have h := ih 0 v hs hv hNu
      simp only [dif_zero, pow_zero, mul_one, Set.mem_Icc] at h ⊢
      exact ⟨mul_nonneg ha h.1, (mul_le_of_le_one_left h.1 hb).trans h.2⟩
    | succ n =>
      have h1 := ih (n + 1) v hs hv hNu
      have h2 := ih n (v + u) hs (add_nonneg hv hu) (by
        rw [Nat.cast_succ] at hNu
        linarith only [hNu])
      rw [dif_mul_affine, add_comm (q i)]
      have hc : 0 ≤ ((n : ℝ) + 1) * u * q i := by positivity
      refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hc h2.1), ?_⟩
      calc
        _ ≤ 1 * (u ^ (n + 1) * (∑ j ∈ s, q j) ^ (n + 1)) +
            ((n : ℝ) + 1) * u * q i * (u ^ n * (∑ j ∈ s, q j) ^ n) :=
          add_le_add (mul_le_mul hb h1.2 h1.1 zero_le_one) (mul_le_mul_of_nonneg_left h2.2 hc)
        _ = u ^ (n + 1) * ((∑ j ∈ s, q j) ^ (n + 1) +
            ((n : ℝ) + 1) * q i * (∑ j ∈ s, q j) ^ n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (two_terms_le_add_pow hsum hi0 n) (by positivity)

/-- Section 4, pointwise bound on `s_{N,u}` in Lemma 4.1. -/
theorem dif_splitSymbol_le {ι : Type*} (s : Finset ι) (q : ι → ℝ) (N : ℕ) (u : ℝ)
    (hq : ∀ j ∈ s, q j ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hNu : (N : ℝ) * u ≤ 1) :
    |dif u N (splitSymbol s q) 0| ≤ u ^ N * (∑ j ∈ s, q j) ^ N := by
  have h := dif_splitSymbol_mem s q N u 0 hq hu le_rfl (by simpa using hNu)
  rw [abs_of_nonneg h.1]
  exact h.2

/-- In particular, if the order exceeds the number of coordinates the
difference is identically zero, with no restriction on the parameters. -/
theorem dif_splitSymbol_eq_zero {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (N : ℕ) (u v : ℝ) (hN : s.card < N) : dif u N (splitSymbol s q) v = 0 := by
  classical
  induction s using Finset.induction_on generalizing N v with
  | empty =>
    have he : splitSymbol ∅ q = fun _ => 1 := by funext w; simp [splitSymbol]
    rw [he]
    cases N with
    | zero => omega
    | succ n => exact dif_const_succ _ _ _ _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hN
    have hins : splitSymbol (insert i s) q =
        fun w => (1 - w * q i) * splitSymbol s q w := by
      funext w
      simp [splitSymbol, hi]
    cases N with
    | zero => omega
    | succ n =>
      rw [hins, dif_mul_affine, ih (n + 1) v (by omega), ih n (v + u) (by omega)]
      simp

/-- The `2^N` bound used both for the whole sum in Section 4 and its
tail in Section 6. The summands may themselves be bounded operators. -/
theorem norm_binomial_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (s : Finset ℕ) (F : ℕ → E) (B : ℝ) (hs : s ⊆ range (N + 1)) (hB : 0 ≤ B)
    (hF : ∀ n ∈ s, ‖F n‖ ≤ B) :
    ‖∑ n ∈ s, ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F n‖ ≤ 2 ^ N * B := by
  calc
    _ ≤ ∑ n ∈ s, ‖((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, (N.choose n : ℝ) * B := by
      refine sum_le_sum ?_
      intro n hn
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hF n hn) (Nat.cast_nonneg _)
    _ ≤ ∑ n ∈ range (N + 1), (N.choose n : ℝ) * B :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← sum_mul]
      have h : (∑ n ∈ range (N + 1), (N.choose n : ℝ)) = 2 ^ N := by
        exact_mod_cast Nat.sum_range_choose N
      rw [h]

/-- The contraction bound in Section 4 for samples at the points `n*u`. -/
theorem norm_split_of_contractions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ → E) (N : ℕ) (u : ℝ) (hu : 0 ≤ u) (hNu : (N : ℝ) * u ≤ 1)
    (hP : ∀ v ∈ Set.Icc (0 : ℝ) 1, ‖P v‖ ≤ 1) :
    ‖∑ n ∈ range (N + 1), ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • P (n * u)‖ ≤ 2 ^ N := by
  have h : ∀ n ∈ range (N + 1), ‖P (n * u)‖ ≤ 1 := by
    intro n hn
    have hle : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
    exact hP _ ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hu).trans hNu⟩
  simpa only [mul_one] using norm_binomial_sum_le N (range (N + 1)) (fun n => P (n * u))
    1 (Subset.refl _) zero_le_one h

/-- Splitting at the zeroth term. For Section 6 take `F n = T_R P_{nu}`.
Then `F 0 = T_R` and the complete sum is the first operator of the splitting. -/
theorem norm_le_of_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (F : ℕ → E) (A B : ℝ) (hB : 0 ≤ B)
    (hfirst : ‖∑ n ∈ range (N + 1), ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F n‖ ≤ A)
    (htail : ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖F n‖ ≤ B) :
    ‖F 0‖ ≤ A + 2 ^ N * B := by
  let term : ℕ → E := fun n => ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F n
  let s := range (N + 1)
  have h0 : 0 ∈ s := mem_range.mpr (Nat.succ_pos N)
  have hsum : F 0 = (∑ n ∈ s, term n) - ∑ n ∈ s.erase 0, term n := by
    rw [← add_sum_erase s term h0, add_sub_cancel_right]
    simp [term]
  have hbound : ‖∑ n ∈ s.erase 0, term n‖ ≤ 2 ^ N * B := by
    refine norm_binomial_sum_le N (s.erase 0) F B (erase_subset _ _) hB ?_
    intro n hn
    obtain ⟨hne, hn'⟩ := mem_erase.mp hn
    exact htail n (by omega) (Nat.le_of_lt_succ (mem_range.mp hn'))
  rw [hsum]
  exact (norm_sub_le _ _).trans (add_le_add hfirst hbound)

end Unconditional
