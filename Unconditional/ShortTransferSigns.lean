module

public import Unconditional.ShortTransferKh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-! A direct finite-cube proof of the scalar Khintchine input by
exponential moments. No optimization of the dependence on q is needed. -/
noncomputable section
namespace Unconditional
open Finset Real
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def signsReal (ε : ι → Bool) (a : ι → ℝ) (i : ι) := if ε i then a i else -a i

private theorem signs_mgf (a : ι → ℝ) (s : Finset ι) :
    (∑ ε : ι → Bool, exp (∑ i ∈ s, signsReal ε a i)) ≤
      (Fintype.card (ι → Bool) : ℝ) * exp (∑ i ∈ s, a i ^ 2 / 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let flip := fun (ε : ι → Bool) (k : ι) => if k = i then !(ε k) else ε k
    have inv : Function.Involutive flip := by
      intro ε
      funext k
      by_cases hk : k = i <;> simp [flip, hk]
    let e : (ι → Bool) ≃ (ι → Bool) := ⟨flip, flip, inv, inv⟩
    let F (ε : ι → Bool) := exp (∑ j ∈ insert i s, signsReal ε a j)
    have hh (ε : ι → Bool) :
        F ε + F (e ε) = 2 * cosh (a i) * exp (∑ j ∈ s, signsReal ε a j) := by
      have hs : (∑ j ∈ s, signsReal (flip ε) a j) = ∑ j ∈ s, signsReal ε a j := by
        exact sum_congr rfl fun j hj => by
          simp [signsReal, flip, show j ≠ i by rintro rfl; exact hi hj]
      change F ε + F (flip ε) = _
      unfold F
      rw [sum_insert hi, sum_insert hi, hs, exp_add, exp_add, cosh_eq]
      cases he : ε i <;> simp only [signsReal, flip, he, ite_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false] <;> ring
    have hs : (∑ ε, F ε) = cosh (a i) * ∑ ε, exp (∑ j ∈ s, signsReal ε a j) := by
      have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun ε _ => hh ε)
      rw [sum_add_distrib, Equiv.sum_comp e F, ← mul_sum] at ht
      linarith
    refine hs.le.trans ?_
    rw [sum_insert hi, exp_add, mul_left_comm]
    exact mul_le_mul (cosh_le_exp_half_sq _) ih
      (sum_nonneg fun ε _ => (exp_pos _).le) (exp_pos _).le

private theorem projection_mgf (s : Finset ι) (a : ι → ℂ) {u : ℝ}
    (L : ℂ →+ ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    (∑ ε : ι → Bool, exp (u * L (∑ i ∈ s, radSign ε i * a i))) ≤
      (Fintype.card (ι → Bool) : ℝ) * exp ((u^2/2) * ∑ i ∈ s, ‖a i‖ ^ 2) := by
  let b := fun i => u * L (a i)
  have he (ε : ι → Bool) : u * L (∑ i ∈ s, radSign ε i * a i) =
      ∑ i ∈ s, signsReal ε b i := by
    rw [map_sum, mul_sum]
    exact sum_congr rfl fun i _ => by cases h : ε i <;> simp [radSign, signsReal, b, h]
  simp_rw [he]
  refine (signs_mgf b s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hL (a i)) 2
  rw [sq_abs] at h
  unfold b
  rw [mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem signs_pointwise {r q : ℝ} (hr : 0 < r) (hq : 1 ≤ q) (z : ℂ) :
    ‖z‖ ^ q ≤ (exp (2 * q / r * z.re) + exp (2 * q / r * -z.re) +
      (exp (2 * q / r * z.im) + exp (2 * q / r * -z.im))) * r ^ q := by
  have hp : 0 < q := by linarith
  have h (x : ℝ) (hx : ‖z‖ ≤ 2 * |x|) :
      ‖z‖ ^ q ≤ (exp (2 * q / r * x) + exp (2 * q / r * -x)) * r ^ q := by
    have hl : ‖z‖ ≤ exp (2 * |x| / r) * r := by
      apply (div_le_iff₀ hr).mp
      exact (div_le_div_of_nonneg_right hx hr.le).trans (by linarith [add_one_le_exp (2*|x|/r)])
    refine (Real.rpow_le_rpow (norm_nonneg _) hl hp.le).trans ?_
    rw [Real.mul_rpow (exp_pos _).le hr.le, ← Real.exp_mul,
      show 2 * |x| / r * q = 2 * q / r * |x| by ring]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
    rcases le_total 0 x with hx' | hx'
    · rw [abs_of_nonneg hx']
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hx']
      exact le_add_of_nonneg_left (exp_pos _).le
  have hz := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.im| |z.re| with hh | hh
  · exact (h z.re (by linarith)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  · exact (h z.im (by linarith)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))


/-- Dimension-free upper moment bound for finite complex-valued Rademacher sums. -/
theorem scalar_khintchine (q : ℝ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ScalarKhintchine q C := by
  let C := 4 * exp (2*q^2)
  have hc : 1 ≤ C := by
    have h : 1 ≤ exp (2*q^2) := Real.one_le_exp_iff.mpr (by positivity)
    dsimp [C]
    linarith
  have hp : 0 < q := by linarith
  have hC := zero_lt_one.trans_le hc
  refine ⟨C, hC, ?_⟩
  intro ι _ _ s a
  let r := Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2)
  have hr : r ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  let N := (Fintype.card (ι → Bool) : ℝ)
  let Z (ε : ι → Bool) := ∑ i ∈ s, radSign ε i * a i
  have h0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases h0.eq_or_lt with hr₀ | hr₀
  · have hs (i : ι) (hi : i ∈ s) : a i = 0 := by
      have h := single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => sq_nonneg _) hi
      rw [← hr, ← hr₀] at h
      exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq h le_rfl) (norm_nonneg _))
    have hz (ε : ι → Bool) : (∑ j ∈ s, radSign ε j * a j) = 0 :=
      sum_eq_zero fun j hj => by rw [hs j hj, mul_zero]
    simp [hz, ENNReal.zero_rpow_of_pos hp]
  let u := 2 * q / r
  have hx (L : ℂ →+ ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      (∑ ε, exp (u * L (Z ε))) ≤ N * exp (2 * q ^ 2) := by
    have hh := projection_mgf s a (u := u) L hL
    have he : u^2 / 2 * r ^ 2 = 2 * q ^ 2 := by
      unfold u
      field_simp
    rw [← hr, he] at hh
    exact hh
  have hroute : (∑ ε, ‖Z ε‖ ^ q) ≤ N * C ^ q * r ^ q := by
    refine (sum_le_sum (fun ε _ => signs_pointwise hr₀ hq (Z ε))).trans ?_
    rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h0 _)
    have h₁ := hx Complex.reAddGroupHom Complex.abs_re_le_norm
    have h₂ := hx (-Complex.reAddGroupHom) (fun z => by
      change |-z.re| ≤ ‖z‖
      rw [abs_neg]
      exact Complex.abs_re_le_norm _)
    have h₃ := hx Complex.imAddGroupHom Complex.abs_im_le_norm
    have h₄ := hx (-Complex.imAddGroupHom) (fun z => by
      change |-z.im| ≤ ‖z‖
      rw [abs_neg]
      exact Complex.abs_im_le_norm _)
    refine (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)).trans ?_
    refine le_trans (b := N * C) ?_ (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_one_le hc hq) (Nat.cast_nonneg _))
    dsimp [C]
    linarith
  have h := ENNReal.ofReal_le_ofReal hroute
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ENNReal.ofReal_mul (by unfold N; positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ← ENNReal.ofReal_rpow_of_nonneg hC.le hp.le,
    ← ENNReal.ofReal_rpow_of_nonneg h0 hp.le] at h
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ofReal_norm] at h
  have he : ‖r‖ₑ = ENNReal.ofReal r := by
    rw [← ofReal_norm, Real.norm_of_nonneg h0]
  rw [← he] at h
  exact h

end Unconditional
