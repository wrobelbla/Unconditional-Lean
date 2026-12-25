module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Random coordinate selection (Corollary 6.2)

The combinatorial part works for arbitrary commuting symbols, including symbols
in an abstract commutative algebra. The last part takes values in a normed space.
-/

noncomputable section

open Finset

namespace Unconditional.Bernoulli

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Probability of the precise subset J ⊆ s, allowing the retention
probability of each coordinate to vary, as in Proposition 3.2. -/
def weight (s : Finset ι) (w : ι → R) (J : Finset ι) : R :=
  (∏ j ∈ J, w j) * ∏ j ∈ s \ J, (1 - w j)

/-- Product of single-coordinate heat symbols with lazy factors. -/
def lazyProd (s : Finset ι) (w h : ι → R) : R :=
  ∏ j ∈ s, ((1 - w j) + w j * h j)

/-- The heat symbol attached to a subset of coordinates. -/
def heat (h : ι → R) (J : Finset ι) : R := ∏ j ∈ J, h j

/-- The single exceptional factor in the splitting symbol. -/
def piSplit (h : ι → R) (i : ι) (J : Finset ι) : R :=
  (1 - h i) * heat h (J.erase i)

theorem weight_const (s : Finset ι) (v : R) {J : Finset ι} (hJ : J ⊆ s) :
    weight s (fun _ => v) J = v ^ J.card * (1 - v) ^ (s.card - J.card) := by
  simp only [weight, prod_const, card_sdiff_of_subset hJ]

/-- Expansion of the product into its Bernoulli average. -/
theorem sum_heat (s : Finset ι) (w h : ι → R) :
    ∑ J ∈ s.powerset, weight s w J * heat h J = lazyProd s w h := by
  unfold lazyProd
  simp_rw [add_comm ((1 : R) - _) (_ * _)]
  rw [prod_add (fun j => w j * h j) (fun j => 1 - w j)]
  apply sum_congr rfl
  intro J _
  rw [prod_mul_distrib]
  unfold weight heat
  ring

theorem sum_weight (s : Finset ι) (w : ι → R) :
    ∑ J ∈ s.powerset, weight s w J = 1 := by
  simpa [lazyProd, heat] using sum_heat s w (fun _ => 1)

/-- Conditional expectation with a prescribed factor at i. -/
theorem sum_marked {s : Finset ι} (w h : ι → R) {i : ι} (hi : i ∈ s) (a : R) :
    (∑ J ∈ s.powerset, weight s w J *
      (if i ∈ J then a * heat h (J.erase i) else 0)) =
    w i * a * lazyProd (s.erase i) w h := by
  have aux (t : Finset ι) (hi' : i ∉ t) :
      (∑ J ∈ (insert i t).powerset, weight (insert i t) w J *
        (if i ∈ J then a * heat h (J.erase i) else 0)) =
      w i * a * lazyProd t w h := by
    rw [sum_powerset_insert hi', sum_eq_zero, zero_add, ← sum_heat, mul_sum]
    · apply sum_congr rfl
      intro J hJ
      have hJi := notMem_mono (mem_powerset.mp hJ) hi'
      have hsd : (insert i t) \ (insert i J) = t \ J := by
        ext k
        by_cases hk : k = i
        · subst k
          simp [hi']
        · simp [hk]
      rw [ite_eq_left (mem_insert_self _ _), erase_insert hJi]
      unfold weight
      rw [prod_insert hJi, hsd]
      ring
    · intro J hJ
      simp [notMem_mono (mem_powerset.mp hJ) hi']
  simpa only [insert_erase hi] using aux (s.erase i) (notMem_erase i s)

/-- First marked expectation in Corollary 6.2. -/
theorem sum_marked_heat {s : Finset ι} (w h : ι → R) {i : ι} (hi : i ∈ s) :
    (∑ J ∈ s.powerset, weight s w J * (if i ∈ J then heat h J else 0)) =
    w i * h i * lazyProd (s.erase i) w h := by
  rw [← sum_marked w h hi]
  apply sum_congr rfl
  intro J _
  by_cases hJ : i ∈ J
  · simp only [ite_eq_left hJ, heat, mul_prod_erase _ _ hJ]
  · simp [hJ]

/-- Second marked expectation in Corollary 6.2. -/
theorem sum_marked_piSplit {s : Finset ι} (w h : ι → R) {i : ι} (hi : i ∈ s) :
    (∑ J ∈ s.powerset, weight s w J * (if i ∈ J then piSplit h i J else 0)) =
    w i * (1 - h i) * lazyProd (s.erase i) w h :=
  sum_marked w h hi _

/-- Cancellation yielding exactly the coordinate factor w i, with no
dimension factor and no division by weights that could vanish. -/
theorem sum_marked_split {s : Finset ι} (w h : ι → R) {i : ι} (hi : i ∈ s) :
    (∑ J ∈ s.powerset, weight s w J *
      (if i ∈ J then heat h J + (1 - w i) * piSplit h i J else 0)) =
    w i * lazyProd s w h := by
  calc
    _ = (∑ J ∈ s.powerset, weight s w J * (if i ∈ J then heat h J else 0)) +
        (1 - w i) * ∑ J ∈ s.powerset, weight s w J *
          (if i ∈ J then piSplit h i J else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro J _
      split <;> ring
    _ = _ := by
      rw [sum_marked_heat w h hi, sum_marked_piSplit w h hi]
      unfold lazyProd
      rw [← mul_prod_erase s (fun j => 1 - w j + w j * h j) hi]
      ring

/-- Nonnegative probability weights, including v = 0 or v = 1. -/
theorem weight_nonneg {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1) {J : Finset ι} (hJ : J ∈ s.powerset) :
    0 ≤ weight s w J := by
  apply mul_nonneg
  · exact prod_nonneg fun i hi => (hw i (mem_powerset.mp hJ hi)).1
  · exact prod_nonneg fun i hi => sub_nonneg.mpr (hw i (mem_sdiff.mp hi).1).2

section Algebra
variable [Algebra ℝ R]

/-- Symbol P_v for a common retention probability v. -/
def P (s : Finset ι) (v : ℝ) (h : ι → R) : R :=
  lazyProd s (fun _ => algebraMap ℝ R v) h

/-- A Bernoulli expansion with real scalars and algebra-valued symbols. -/
theorem sum_smul_heat (s : Finset ι) (v : ℝ) (h : ι → R) :
    (∑ J ∈ s.powerset, weight s (fun _ => v) J • heat h J) = P s v h := by
  simpa only [P, weight, Algebra.smul_def, map_mul, map_prod, map_sub, map_one] using
    sum_heat s (fun _ => algebraMap ℝ R v) h

theorem sum_smul_split {s : Finset ι} (v : ℝ) (h : ι → R) {i : ι} (hi : i ∈ s) :
    (∑ J ∈ s.powerset, weight s (fun _ => v) J •
      (if i ∈ J then heat h J + (1 - v) • piSplit h i J else 0)) = v • P s v h := by
  simpa only [P, weight, Algebra.smul_def, map_mul, map_prod, map_sub, map_one] using
    sum_marked_split (fun _ => algebraMap ℝ R v) h hi

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An arbitrary real-linear postprocessing of the i-th symbol. In the
application each output already lies in the i-th coordinate of the common
vector-valued space, with the input function held fixed. -/
theorem vector_identity (s : Finset ι) (v : ℝ) (h : ι → R) (F : ι → R →ₗ[ℝ] X) :
    (∑ J ∈ s.powerset, weight s (fun _ => v) J •
      (∑ i ∈ J, (F i (heat h J) + (1 - v) • F i (piSplit h i J)))) =
    v • ∑ i ∈ s, F i (P s v h) := by
  calc
    _ = ∑ J ∈ s.powerset, ∑ i ∈ s, F i (weight s (fun _ => v) J •
        (if i ∈ J then heat h J + (1 - v) • piSplit h i J else 0)) := by
      apply sum_congr rfl
      intro J hJ
      simp only [map_smul, ← smul_sum]
      congr 1
      rw [← sum_subset (mem_powerset.mp hJ)]
      · apply sum_congr rfl
        intro i hi
        simp [hi]
      · intro i _ hi
        simp [hi]
    _ = _ := by
      rw [sum_comm, smul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← map_sum, sum_smul_split v h hi, map_smul]

/-- The norm of a finite Bernoulli average is bounded by the common bound
on the individual terms. -/
theorem norm_average_le (s : Finset ι) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (G : Finset ι → X) {B : ℝ} (hB : ∀ J ∈ s.powerset, ‖G J‖ ≤ B) :
    ‖∑ J ∈ s.powerset, weight s (fun _ => v) J • G J‖ ≤ B := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ J ∈ s.powerset, weight s (fun _ => v) J * B := by
      apply sum_le_sum
      intro J hJ
      have hw : 0 ≤ weight s (fun _ => v) J := weight_nonneg (fun _ _ => hv) hJ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hB J hJ) hw
    _ = _ := by rw [← sum_mul, sum_weight, one_mul]

/-- Dimension-free transfer from the two families of Lemma 6.1 to P_v,
including the exact factor v⁻¹ in Corollary 6.2. -/
theorem norm_vector_le (s : Finset ι) {v : ℝ} (hv : v ∈ Set.Ioc (0 : ℝ) 1)
    (h : ι → R) (F : ι → R →ₗ[ℝ] X) {A B : ℝ}
    (hA : ∀ J ⊆ s, ‖∑ i ∈ J, F i (heat h J)‖ ≤ A)
    (hB : ∀ J ⊆ s, ‖∑ i ∈ J, F i (piSplit h i J)‖ ≤ B) :
    ‖∑ i ∈ s, F i (P s v h)‖ ≤ v⁻¹ * (A + (1 - v) * B) := by
  rw [le_inv_mul_iff₀ hv.1]
  have hv' : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hnorm (x : X) : v * ‖x‖ = ‖v • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv.1.le]
  rw [hnorm, ← vector_identity]
  apply norm_average_le s ⟨hv.1.le, hv.2⟩
  intro J hJ
  rw [sum_add_distrib, ← smul_sum]
  refine (norm_add_le _ _).trans (add_le_add (hA J (mem_powerset.mp hJ)) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv']
  exact mul_le_mul_of_nonneg_left (hB J (mem_powerset.mp hJ)) hv'

end Algebra

/-! ## The square of the multiplier in Lemma 6.1 -/

/-- The disjoint events in which just one coordinate is omitted have
total probability at most one. -/
theorem sum_piSplit_le_one (s : Finset ι) (h : ι → ℝ)
    (hh : ∀ i ∈ s, h i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ s, piSplit h i s) ≤ 1 := by
  let w := fun i => 1 - h i
  have hw : ∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    exact ⟨sub_nonneg.mpr (hh i hi).2, sub_le_self _ (hh i hi).1⟩
  calc
    _ = ∑ J ∈ s.image (fun i => ({i} : Finset ι)), weight s w J := by
      rw [sum_image (singleton_injective.injOn)]
      apply sum_congr rfl
      intro i _
      simp [weight, w, piSplit, heat, sdiff_singleton_eq_erase]
    _ ≤ ∑ J ∈ s.powerset, weight s w J := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro J hJ
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hJ
        exact mem_powerset.mpr (singleton_subset_iff.mpr hi)
      · exact fun _ hJ _ => weight_nonneg hw hJ
    _ = 1 := sum_weight s w

/-- Telescoping estimate for one-dimensional smoothing factors. -/
theorem one_sub_prod_le (s : Finset ι) (φ : ι → ℝ)
    (hφ : ∀ i ∈ s, |φ i| ≤ 1) :
    |1 - ∏ i ∈ s, φ i| ≤ ∑ i ∈ s, |1 - φ i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h := ih (fun j hj => hφ j (mem_insert_of_mem hj))
    calc
      _ = |(1 - φ i) + φ i * (1 - ∏ j ∈ t, φ j)| := by congr 1; ring
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        rw [abs_mul]
        exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _)
          (hφ i (mem_insert_self _ _))).trans h)

/-- Absorb the quadratic loss in the remaining heat factor. -/
theorem heat_moment (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-Real.pi * u) * u ^ 2 ≤ 1 := by
  have h : u ≤ Real.exp (Real.pi * u / 2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_right Real.two_le_pi hu]
  calc
    _ ≤ Real.exp (-Real.pi * u) *
          (Real.exp (Real.pi * u / 2) * Real.exp (Real.pi * u / 2)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self hu h) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero

/-- Pointwise multiplier estimate for Λ in Lemma 6.1. The hypotheses on φ
are precisely the two one-dimensional bounds used on the Fourier transform
of the smoothing kernel at t₀ ξ, with B = C t₀². -/
theorem lambda_square_le (s : Finset ι) (ξ φ : ι → ℝ) {B : ℝ}
    (hφ : ∀ j ∈ s, |φ j| ≤ 1)
    (hquad : ∀ j ∈ s, |1 - φ j| ≤ B * ξ j ^ 2) :
    (∑ i ∈ s, (piSplit (fun j => Real.exp (-Real.pi * ξ j ^ 2)) i s *
      (1 - ∏ j ∈ s.erase i, φ j)) ^ 2) ≤ B ^ 2 := by
  let h := fun j => Real.exp (-Real.pi * ξ j ^ 2)
  have hh : ∀ i ∈ s, h i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i _
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))⟩
  calc
    _ ≤ ∑ i ∈ s, piSplit h i s * B ^ 2 := by
      apply sum_le_sum
      intro i hi
      let u := ∑ j ∈ s.erase i, ξ j ^ 2
      have hu : 0 ≤ u := sum_nonneg (fun _ _ => sq_nonneg _)
      have hd : |1 - ∏ j ∈ s.erase i, φ j| ≤ B * u := by
        apply (one_sub_prod_le _ φ (fun j hj => hφ j (mem_of_mem_erase hj))).trans
        unfold u
        rw [mul_sum]
        exact sum_le_sum fun j hj => hquad j (mem_of_mem_erase hj)
      have he : heat h (s.erase i) = Real.exp (-Real.pi * u) := by
        unfold u
        rw [mul_sum, Real.exp_sum]
        rfl
      have hp : 0 ≤ piSplit h i s := by
        rw [piSplit, he]
        exact mul_nonneg (sub_nonneg.mpr (hh i hi).2) (Real.exp_pos _).le
      have hp' : piSplit h i s * u ^ 2 ≤ 1 := by
        rw [piSplit, he, mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (sub_le_self 1 (hh i hi).1)).trans (heat_moment u hu)
      calc
        _ ≤ piSplit h i s ^ 2 * (B * u) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hd.trans (le_abs_self _))) (sq_nonneg _)
        _ = (piSplit h i s * u ^ 2) * (piSplit h i s * B ^ 2) := by ring
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hp (sq_nonneg _)) hp'
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (sum_piSplit_le_one s h hh)

end Unconditional.Bernoulli
