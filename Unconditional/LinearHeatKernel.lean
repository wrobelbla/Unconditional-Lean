module

public import Unconditional.LongVectorFTC
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Gaussian heat kernel and its spatial derivatives. Both admit a
uniform local majorant by a Gaussian at half the inverse scale. -/
noncomputable section
namespace Unconditional.DoubleSum.HeatKernel
open Real MeasureTheory Filter Finset Unconditional.Body
open scoped ENNReal ComplexConjugate Topology
variable {d n : ℕ} {R : ℝ}

def Q (z : Point d) := ∑ j, z j ^ 2
def K (R : ℝ) (z : Point d) := R^d * exp (-π * R^2 * Q z)
def D (R : ℝ) (i : Fin d) (z : Point d) := (-2 * π * R ^ 2 * z i) * K R z

theorem k_cont (R : ℝ) : Continuous (K (d := d) R) := by
  unfold K Q
  fun_prop

theorem k_pos (hR : 0 < R) (z : Point d) : 0 < K R z := by
  unfold K
  positivity

def Controlled (R : ℝ) (L : Point d → ℝ) : Prop :=
  Continuous L ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : Point d, dist y z ≤ 1 →
    |L y| ≤ C * K (R / 2) z

private theorem close_bound {y z : Point d} (h : dist y z ≤ 1) : Q z ≤ 2 * Q y + 2*d := by
  have H (i : Fin d) : z i ^ 2 ≤ 2 * y i ^ 2 + 2 := by
    have hh := (norm_le_pi_norm (y-z) i).trans (show ‖y-z‖ ≤ 1 by rwa [← dist_eq_norm])
    rw [Pi.sub_apply, Real.norm_eq_abs] at hh
    have hs := sq_le_sq.mpr (hh.trans_eq (abs_of_pos one_pos).symm)
    nlinarith [sq_nonneg (2 * y i - z i)]
  simpa only [Q, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (d:ℝ)] using sum_le_sum (s := univ) (fun i _ => H i)

private theorem local_bound (d : ℕ) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y z : Point d, dist y z ≤ 1 →
      exp (π * R^2 / 2 * Q y) * K R y ≤ B * K (R/2) z := by
  refine ⟨(2:ℝ)^d * exp (π * R^2 / 2 * d), by positivity, ?_⟩
  intro y z h
  have h₁ := mul_le_mul_of_nonneg_left (close_bound h) (show 0 ≤ π * R ^ 2 by positivity)
  have he : π * R^2 / 2 * Q y + -π * R^2 * Q y ≤
      π * R^2 / 2 * d + -π * (R/2)^2 * Q z := by linarith
  rw [K, K, mul_left_comm, mul_mul_mul_comm, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)

theorem k_controlled (d : ℕ) (hR : 0 < R) : Controlled R (K (d := d) R) := by
  obtain ⟨B,hB,H⟩ := local_bound d hR
  refine ⟨k_cont R,B,hB,?_⟩
  intro y z h
  rw [abs_of_pos (k_pos hR _)]
  exact (le_mul_of_one_le_left (k_pos hR _).le
    (one_le_exp_iff.mpr (by unfold Q; positivity))).trans (H y z h)

theorem d_controlled (hR : 0 < R) (i : Fin d) : Controlled R (D R i) := by
  obtain ⟨B,hB,H⟩ := local_bound d hR
  refine ⟨(continuous_const.mul (continuous_apply i)).mul (k_cont _),
    (2 * π * R^2 + 4) * B, by positivity, ?_⟩
  intro y z h
  have hs : y i ^ 2 ≤ Q y := single_le_sum (fun j _ => sq_nonneg (y j)) (mem_univ i)
  have hw : (π * R^2 / 2) * |y i| ≤ (π * R^2 / 2) + π * R^2 / 2 * Q y := by
    have he : |y i| ≤ 1 + Q y := by nlinarith [sq_abs (y i), sq_nonneg (|y i| - 1)]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left he
      (show 0 ≤ π * R^2 / 2 by positivity)
  have hu : 2 * π * R^2 * |y i| ≤ (2 * π * R^2 + 4) * exp (π * R^2 / 2 * Q y) := by
    have he := add_one_le_exp (π * R^2 / 2 * Q y)
    have hl := one_le_exp_iff.mpr (show 0 ≤ π * R^2 / 2 * Q y by unfold Q; positivity)
    linarith only [hw, he, mul_le_mul_of_nonneg_left hl (show 0 ≤ π * R^2 by positivity)]
  rw [D, abs_mul, abs_mul, abs_of_pos (k_pos hR _),
    show |-2 * π * R ^ 2| = 2 * π * R ^ 2 by
      rw [neg_mul, neg_mul, abs_neg, abs_of_nonneg (by positivity)]]
  refine (mul_le_mul_of_nonneg_right hu (k_pos hR _).le).trans ?_
  rw [mul_assoc (2 * π * R ^ 2 + 4), mul_assoc (2 * π * R ^ 2 + 4) B]
  exact mul_le_mul_of_nonneg_left (H y z h) (by positivity)


private theorem axis_deriv (i : Fin (n+1)) (x z : Point (n+1)) (t : ℝ) :
    HasDerivAt (fun y => K R (x-axis i y-z)) (-D R i (x-axis i t-z)) t := by
  let C := ∑ j ∈ univ.erase i, (x j - z j)^2
  have he (y : ℝ) : Q (x-axis i y-z) = C + (x i - y - z i)^2 := by
    unfold Q
    rw [← sum_erase_add _ _ (mem_univ i)]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      simp [axis, Function.update_of_ne (mem_erase.mp hj).1]
    · simp [axis]
  have h := ((((hasDerivAt_id' t).const_sub (x i)).sub_const (z i)).pow 2).const_add C
  have ht := ((h.const_mul (-π * R^2)).exp).const_mul (R^(n+1))
  simp only [D, K, he]
  simp only [Pi.sub_apply, axis, Function.update_self]
  convert ht using 1
  simp only [Pi.pow_apply]
  ring

private theorem axis_close (i : Fin (n+1)) (x z : Point (n+1)) {u t : ℝ}
    (hu : dist u t < 1) : dist (x-axis i u-z) (x-axis i t-z) ≤ 1 := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Pi.sub_apply, axis, Function.update_self]
    rw [show x i - u - z i - (x i - t - z i) = t-u by ring,
      ← dist_eq_norm, dist_comm]
    exact hu.le
  · simp [axis, Function.update_of_ne hj]

def conv (L : Point d → ℝ) (f : Point d → ℂ) (x : Point d) :=
  ∫ z, L (x-z) • f z

def Weighted (R : ℝ) (f : Point d → ℂ) : Prop :=
  AEStronglyMeasurable f volume ∧ ∃ B : ℝ, ∀ x : Point d,
    Integrable (fun z => K (R/2) (x-z) * ‖f z‖) ∧
    (∫ z, K (R/2) (x-z) * ‖f z‖) ≤ B

private theorem conv_regular {f : Point d → ℂ} {L : Point d → ℝ}
    (h : Controlled R L) (hf : Weighted R f) :
    regular (conv L f) ∧ ∀ x, Integrable (fun z => L (x-z) • f z) := by
  obtain ⟨hl, C, hC, hbound⟩ := h
  obtain ⟨hm,B,H⟩ := hf
  let F (x z : Point d) := L (x-z) • f z
  let G (x z : Point d) := C * (K (R / 2) (x-z) * ‖f z‖)
  have hi (x) : Integrable (G x) := (H x).1.const_mul C
  have hme (x) : AEStronglyMeasurable (F x) volume :=
    (hl.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hm
  have hu (x y : Point d) (hy : dist y x ≤ 1) (z : Point d) : ‖F y z‖ ≤ G x z := by
    rw [show F y z = L (y-z) • f z from rfl, norm_smul, Real.norm_eq_abs]
    dsimp only [G]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound _ _ (by rwa [dist_sub_right])) (norm_nonneg _)
  have he (x) : ∀ᵐ z ∂volume, ‖F x z‖ ≤ G x z := ae_of_all _ (hu x x (by simp))
  refine ⟨⟨continuous_iff_continuousAt.mpr ?_, C * B, ?_⟩,
    fun x => (hi x).mono' (hme x) (he x)⟩
  · intro x
    refine continuousAt_of_dominated (F := F) (Eventually.of_forall hme) ?_ (hi x) ?_
    · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      exact ae_of_all _ (hu x y (Metric.mem_ball.mp hy).le)
    · exact ae_of_all _ fun z =>
        ((hl.comp (continuous_id.sub continuous_const)).smul continuous_const).continuousAt
  · intro x
    apply (norm_integral_le_of_norm_le (hi x) (he x)).trans
    unfold G
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (H x).2 hC


theorem kernel_regular (hR : 0 < R) {f : Point d → ℂ} (hf : Weighted R f) :
    regular (conv (K R) f) := (conv_regular (k_controlled d hR) hf).1

theorem derivative (hR : 0 < R) {f : Point (n+1) → ℂ} (hf : Weighted R f)
    (i : Fin (n+1)) :
    regular (conv (D R i) f) ∧ ∀ (x : Point (n+1)) (t : ℝ),
      HasDerivAt (fun y => conv (K R) f (x - axis i y))
        (-conv (D R i) f (x - axis i t)) t := by
  obtain ⟨hc,C,hC,H⟩ := d_controlled hR i
  refine ⟨(conv_regular (d_controlled hR i) hf).1, ?_⟩
  intro x t
  let F (u : ℝ) (z : Point (n+1)) := K R (x-axis i u-z) • f z
  let F' (u : ℝ) (z : Point (n+1)) := (-D R i (x-axis i u-z)) • f z
  obtain ⟨B,hB⟩ := hf.2
  have hi := ((hB (x-axis i t)).1).const_mul C
  have hm (u : ℝ) : AEStronglyMeasurable (F u) volume :=
    ((k_cont R).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hf.1
  have hm' : AEStronglyMeasurable (F' t) volume :=
    (hc.comp (continuous_const.sub continuous_id)).neg.aestronglyMeasurable.smul hf.1
  have hd : ∀ᵐ z ∂volume, ∀ u ∈ Metric.ball t 1, HasDerivAt (fun v => F v z) (F' u z) u :=
    ae_of_all _ fun z u _ => (axis_deriv i x z u).smul_const (f z)
  have he : ∀ᵐ z ∂volume, ∀ u ∈ Metric.ball t 1,
      ‖F' u z‖ ≤ C * (K (R / 2) (x-axis i t-z) * ‖f z‖) := by
    refine ae_of_all _ fun z u hu => ?_
    dsimp only [F']
    rw [norm_smul, norm_neg, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H _ _ (axis_close i x z (Metric.mem_ball.mp hu))) (norm_nonneg _)
  have H' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall hm) ((conv_regular (k_controlled _ hR) hf).2 (x-axis i t)) hm' he hi hd
  simpa only [F, F', neg_smul, integral_neg, conv] using H'.2

end Unconditional.DoubleSum.HeatKernel
