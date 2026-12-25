module

public import Unconditional.Proofs.FourierPhase
public import Unconditional.Proofs.BrunnMinkowski

@[expose] public section

/-! Growth and dilation of the fractional derivative symbol. -/

open MeasureTheory Set Unconditional
open scoped ENNReal
noncomputable section
namespace PilotLean.A.Fraction
open MeasureTheory Unconditional Unconditional.Reduction Filter Set
open scoped Real
variable {d : ℕ}

open PilotLean.Phase

theorem score_integrable (i : Fin d) : Integrable (fun y : Point d => y i) (scoreMeasure d 1) := by
  have hi := ((score_memLp 1 i).integrable (by norm_num)).re
  change Integrable (fun y => (score 1 i y).re) (scoreMeasure d 1) at hi
  have hh := hi.const_mul ((-2 * π : ℝ)⁻¹)
  have he : (-2 * π:ℝ) ≠ 0 := by positivity
  simpa only [score, Complex.ofReal_re, one_pow, mul_one,inv_mul_cancel_left₀ he] using hh

abbrev Pair (d : ℕ) := Point d × Point d
def vec (j : ℕ) (p : Pair d) := p.1 + ((2:ℝ)^j)⁻¹ • p.2
def arg (j : ℕ) (ξ : Point d) (p : Pair d) : ℂ := ↑(2*π*dot (vec j p) ξ)*Complex.I
def majorant (j : ℕ) (p : Pair d) := 1 + (2*π)*∑ i, |vec j p i|
def integrand (j : ℕ) (α : ℝ) (ξ : Point d) (p : Pair d) :=
  arg j ξ p ^ (α:ℂ) * Complex.exp (-(arg j ξ p))

theorem majorant_nonneg (j : ℕ) (p : Pair d) : 0 ≤ majorant j p := by
  unfold majorant
  positivity

theorem prob {a b : ℝ} {ν : Measure (Point d)} (hsym : Symmetric a b ν) :
    IsProbabilityMeasure ν := by
  obtain ⟨K,_,_,_,_,hK,rfl,_⟩ := hsym
  exact ⟨by simp [hK]⟩

theorem majorant_int {a b : ℝ} {ν : Measure (Point d)} (hsym : Symmetric a b ν) (j : ℕ) :
    Integrable (majorant j) (ν.prod (scoreMeasure d 1)) := by
  have := prob hsym
  have hu (i : Fin d) : Integrable (fun x => x i) ν := by
    obtain ⟨K,hK,_,_,_,_,rfl,_⟩ := hsym
    exact (continuous_apply i).continuousOn.integrableOn_compact hK
  exact (integrable_const 1).add ((integrable_finsetSum Finset.univ
    (f := fun i (p : Pair d) => |vec j p i|) (fun i _ =>
      ((hu i).comp_fst _ |>.add (((score_integrable i).comp_snd ν).const_mul ((2:ℝ)^j)⁻¹)).abs)).const_mul (2*π))

theorem arg_smul (j : ℕ) (ξ : Point d) (r : ℝ) (p : Pair d) :
    arg j (r • ξ) p = (r:ℂ) * arg j ξ p := by
  have hd : dot (vec j p) (r • ξ) = r * dot (vec j p) ξ := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [arg,arg,hd]
  push_cast
  ring

theorem arg_re (j : ℕ) (ξ : Point d) (p : Pair d) : (arg j ξ p).re = 0 := by simp [arg]

theorem integrand_meas (j : ℕ) (α : ℝ) :
    Measurable (fun z : Point d × Pair d => integrand j α z.1 z.2) := by
  unfold integrand arg vec dot
  fun_prop

theorem integrand_norm (j : ℕ) (α : ℝ) (ξ : Point d) (p : Pair d) :
    ‖integrand j α ξ p‖ = ‖arg j ξ p‖ ^ α := by
  rw [integrand,norm_mul,Complex.norm_cpow_real,Complex.norm_exp,Complex.neg_re,arg_re,
    neg_zero,Real.exp_zero,mul_one]

theorem integrand_bound (j : ℕ) {α : ℝ} (ha : 0 < α) (ha' : α < 1)
    (ξ : Point d) {M : ℝ} (hM : 0 ≤ M) (hξ : ∀ i, |ξ i| ≤ M) {r : ℝ} (hr : 0 ≤ r) (p : Pair d) :
    ‖integrand j α (r • ξ) p‖ ≤ r^α * (majorant j p * (1+M)) := by
  rw [integrand_norm,arg_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr _)
  have he : ‖arg j ξ p‖ ≤ (2*π)*(∑ i, |vec j p i|)*M := by
    rw [arg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by positivity : 0 < 2*π),mul_assoc (2*π)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [dot,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hξ i) (abs_nonneg _)
  have hh : 0 ≤ (2*π)*(∑ i, |vec j p i|) := by positivity
  unfold majorant
  rcases le_total ‖arg j ξ p‖ 1 with h|h
  · exact (Real.rpow_le_one (norm_nonneg _) h ha.le).trans (by nlinarith)
  · exact (Real.rpow_le_self_of_one_le h ha'.le).trans (by linarith)

theorem integrand_int {a b : ℝ} {ν : Measure (Point d)} (hsym : Symmetric a b ν) (j : ℕ)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) (ξ : Point d) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (integrand j α (r • ξ)) (ν.prod (scoreMeasure d 1)) := by
  apply (((majorant_int hsym j).mul_const (1 + ‖ξ‖)).const_mul (r^α)).mono'
  · exact ((integrand_meas j α).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ (integrand_bound j ha ha' ξ (norm_nonneg _) (norm_le_pi_norm ξ) hr)

theorem frac_prod {a b : ℝ} {ν : Measure (Point d)} (hsym : Symmetric a b ν) (j : ℕ)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) (ξ : Point d) {r : ℝ} (hr : 0 ≤ r) :
    fractional ν j α (r • ξ) =
      ∫ p, integrand j α (r • ξ) p ∂(ν.prod (scoreMeasure d 1)) :=
  by
    have := prob hsym
    exact (integral_prod _ (integrand_int hsym j ha ha' ξ hr)).symm

theorem growth {a b : ℝ} {ν : Measure (Point d)} (hsym : Symmetric a b ν) (j : ℕ)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    Measurable (fractional ν j α) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : ℝ), 1 ≤ r → ∀ ξ : Euclid d,
      ‖fractional ν j α (r • (fun i => ξ i))‖ ≤ D * r^α * (1 + ‖ξ‖) := by
  let μ := ν.prod (scoreMeasure d 1)
  have := prob hsym
  refine ⟨?_, ∫ p, majorant j p ∂μ, integral_nonneg (majorant_nonneg j), ?_⟩
  · have hh (ξ : Point d) : fractional ν j α ξ = ∫ p, integrand j α ξ p ∂μ := by
      simpa only [one_smul] using frac_prod hsym j ha ha' ξ zero_le_one
    simp_rw [funext hh]
    exact ((integrand_meas j α).stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  intro r hr ξ
  have hr0 := zero_le_one.trans hr
  rw [frac_prod hsym _ ha ha' _ hr0]
  have hi := ((majorant_int hsym j).mul_const (1+‖ξ‖)).const_mul (r^α)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrand_int hsym j ha ha' _ hr0).norm hi
    (integrand_bound j ha ha' (fun i => ξ i) (norm_nonneg _) (PiLp.norm_apply_le ξ) hr0)).trans_eq ?_)
  rw [integral_const_mul,integral_mul_const,mul_left_comm]
  unfold μ
  ring

theorem reg_prod (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j : ℕ) (r : ℝ)
    (ξ : Point d) :
    (∫ p, Complex.exp (-(↑r*arg j ξ p)) ∂ν.prod (scoreMeasure d 1)) = reg ν j r ξ := by
  let f (t : ℝ) (x : Point d) := Complex.exp (↑(-2 * π * dot (t • x) ξ) * Complex.I)
  have he (p : Pair d) : Complex.exp (-(↑r*arg j ξ p)) = f r p.1 * f (r/2^j) p.2 := by
    unfold f
    rw [← Complex.exp_add]
    have hd : r * dot (vec j p) ξ = dot (r • p.1) ξ + dot ((r/2^j) • p.2) ξ := by
      simp only [dot, vec,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [div_eq_mul_inv]; ring
    congr 1
    unfold arg
    have hh := congrArg Complex.ofReal hd
    push_cast at hh ⊢
    linear_combination -2 * (π:ℂ) * Complex.I * hh
  simp_rw [he]
  exact integral_prod_mul _ _

theorem exp_int (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j : ℕ) (r : ℝ)
    (ξ : Point d) :
    Integrable (fun p => Complex.exp (-(↑r*arg j ξ p))) (ν.prod (scoreMeasure d 1)) := by
  refine (integrable_const (1:ℝ)).mono' (show Continuous (fun p =>
    Complex.exp (-(↑r*arg j ξ p))) by unfold arg vec dot; fun_prop).aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by simp [Complex.norm_exp,Complex.mul_re,arg_re]

theorem pointwise (j : ℕ) {α s : ℝ} (ha : 0 < α) (ha' : α < 1) (hs : 1 ≤ s)
    (k : ℝ → ℝ) (ξ : Point d) (z : ℝ × Pair d) (hz : 0 < z.1) :
    ‖k z.1 • integrand j α ((s+z.1) • ξ) z.2‖ ≤
      |k z.1| * (s+z.1)^α * (majorant j z.2 * (1+‖ξ‖)) := by
    have hu : 0 ≤ s+z.1 := by linarith
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (integrand_bound j ha ha' ξ (norm_nonneg _) (norm_le_pi_norm ξ) hu z.2) (abs_nonneg _)

theorem kernel_aux {μ : Measure (Pair d)} [IsProbabilityMeasure μ]
    {s α : ℝ} (k : ℝ → ℝ) (hk : IntegrableOn k (Set.Ioi 0))
    (hk' : IntegrableOn (fun u => |k u| * (s+u)^α) (Set.Ioi 0))
    (g : Pair d → ℝ) (hg : Integrable g μ)
    (f : ℝ × Pair d → ℂ) (hm : Measurable f)
    (hbound : ∀ z : ℝ × Pair d, 0 < z.1 →
      ‖k z.1 • f z‖ ≤ |k z.1| * (s+z.1)^α * g z.2) :
    Integrable (fun z : ℝ × Pair d => k z.1 • f z) (((volume : Measure ℝ).restrict (Ioi 0)).prod μ) := by
  let μ₀ := (volume : Measure ℝ).restrict (Ioi 0)
  have hki : Integrable _ μ₀ := hk'
  refine (hki.mul_prod hg).mono' ?_ ?_
  · exact (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).smul hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ u ∂μ₀, 0 < u from ae_restrict_mem measurableSet_Ioi)] with z hz
  exact hbound z hz

theorem kernel_int {a b : ℝ} {ν : Measure (Point d)} (hsym : Symmetric a b ν) (j : ℕ)
    {α s : ℝ} (ha : 0 < α) (ha' : α < 1) (hs : 1 ≤ s)
    (k : ℝ → ℝ) (hk : IntegrableOn k (Set.Ioi 0))
    (hk' : IntegrableOn (fun u => |k u| * (s+u)^α) (Set.Ioi 0))
    (ξ : Point d) :
    Integrable (fun z : ℝ × Pair d => k z.1 • integrand j α ((s+z.1) • ξ) z.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (ν.prod (scoreMeasure d 1))) := by
  have := prob hsym
  have hm : Measurable (fun z : ℝ × Pair d => integrand j α ((s+z.1) • ξ) z.2) := by
    unfold integrand arg vec dot
    fun_prop
  exact kernel_aux k hk hk' _ ((majorant_int hsym j).mul_const (1+‖ξ‖)) _ hm
    (pointwise j ha ha' hs k ξ)

theorem transfer {a b : ℝ} {ν : Measure (Point d)} (hsym : Symmetric a b ν) (j : ℕ)
    {α s t : ℝ} (ha : 0 < α) (ha' : α < 1) (hs : 1 ≤ s)
    (k : ℝ → ℝ) (hk : IntegrableOn k (Set.Ioi 0))
    (hk' : IntegrableOn (fun u => |k u| * (s+u)^α) (Set.Ioi 0))
    (h : ∀ w : ℂ, w.re = 0 →
      (∫ u in Set.Ioi (0:ℝ), k u • (((↑(s+u) : ℂ)*w) ^ (α:ℂ) * Complex.exp (-(↑(s+u)*w)))) =
        Complex.exp (-(↑s*w)) - Complex.exp (-(↑t*w))) (ξ : Point d) :
    (∫ u in Set.Ioi (0:ℝ), k u • fractional ν j α ((s+u) • ξ)) = reg ν j s ξ - reg ν j t ξ := by
  have := prob hsym
  let μ := ν.prod (scoreMeasure d 1)
  let μ₀ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (u : ℝ) (p : Pair d) := k u • integrand j α ((s+u) • ξ) p
  have hi : Integrable (Function.uncurry F) (μ₀.prod μ) :=
    kernel_int hsym j ha ha' hs k hk hk' ξ
  have he (p : Pair d) : (∫ u, F u p ∂μ₀) =
      Complex.exp (-(↑s*arg j ξ p)) - Complex.exp (-(↑t*arg j ξ p)) := by
    simp only [F,integrand,arg_smul]
    exact h _ (arg_re _ _ _)
  refine Eq.trans ?_ ((integral_integral_swap (f:=F) hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    rw [frac_prod hsym _ ha ha' _ (by linarith : 0 ≤ s+u),← integral_smul]
  · simp_rw [he]
    rw [integral_sub (exp_int ν j s ξ) (exp_int ν j t ξ),reg_prod,reg_prod]

end PilotLean.A.Fraction

end
