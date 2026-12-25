module

public import Unconditional.Proofs.FractionalSymbols
public import Unconditional.Proofs.IntegratedSymbols

@[expose] public section

/-! Marchaud differences and the fractional multiplier. -/

open MeasureTheory Set Unconditional PilotLean.Phase
open scoped ENNReal
noncomputable section
namespace PilotLean.A.March
open MeasureTheory Set Unconditional Unconditional.Reduction Filter
open scoped FourierTransform SchwartzMap ENNReal Real Topology

variable {α β : ℝ} {w : ℂ} {s : ℝ} {n : ℕ}

def dlt (w : ℂ) (s : ℝ) := 1 - Complex.exp (-(w*s))
def ker (α : ℝ) (n : ℕ) (w : ℂ) (s : ℝ) := s^(-α-1) • (dlt w s)^(n+1)
def env (α β : ℝ) (s : ℝ) := s^(-α-1) * min 1 (s^β)

theorem env_int (ha : 0 < α) (hab : α < β) : IntegrableOn (env α β) (Ioi 0) := by
  have he : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ioi, mem_Ioc, mem_union]; constructor
    · exact fun h => (le_or_gt x 1).imp_left fun hx => ⟨h,hx⟩
    · rintro (h|h)
      · exact h.1
      · exact lt_trans zero_lt_one h
  rw [he, integrableOn_union]
  constructor
  · have eq : EqOn (env α β) (fun s => s^(-α-1+β)) (Ioc 0 1) := by
      intro s hs
      rw [env,min_eq_right (Real.rpow_le_one hs.1.le hs.2 (ha.trans hab).le),← Real.rpow_add hs.1]
    rw [integrableOn_congr_fun eq measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  · have eq : EqOn (env α β) (fun s => s^(-α-1)) (Ioi 1) := by
      intro s hs
      rw [env,min_eq_left (Real.one_le_rpow (le_of_lt hs) (ha.trans hab).le),mul_one]
    rw [integrableOn_congr_fun eq measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one

theorem exp_le (hw : 0 ≤ w.re) (hs : 0 < s) : ‖Complex.exp (-(w*s))‖ ≤ 1 := by
  simp only [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Real.exp_le_one_iff,neg_nonpos]
  positivity

theorem dlt_le (hw : 0 ≤ w.re) (hs : 0 < s) : ‖dlt w s‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [exp_le hw hs]

theorem dlt_le' (hw : 0 ≤ w.re) (hs : 0 < s) : ‖dlt w s‖ ≤ 2 * ‖w‖ * s := by
  rw [mul_assoc, ← show ‖-(w*(s:ℂ))‖ = ‖w‖ * s by simp [abs_of_pos hs]]
  rcases le_total ‖-(w*(s:ℂ))‖ 1 with h|h
  · rw [dlt,norm_sub_rev]; exact Complex.norm_exp_sub_one_le h
  · exact (dlt_le hw hs).trans (by linarith)

theorem ker_le (hw : 0 ≤ w.re) (hs : 0 < s) {C : ℝ} (hc : 1+‖w‖ ≤ C) :
    ‖ker α n w s‖ ≤ env α 1 s * (2^(n+1)*C) := by
  have hp := norm_nonneg w
  rw [ker,norm_smul,norm_pow,Real.norm_eq_abs,abs_of_pos (by positivity),env,Real.rpow_one,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pow_succ,pow_succ,← mul_assoc, mul_comm (min 1 s),mul_assoc,mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (dlt_le hw hs) _) ?_ (norm_nonneg _) (by positivity)
  rcases le_total s 1 with h|h
  · rw [min_eq_right h]
    exact (dlt_le' hw hs).trans (by nlinarith)
  · rw [min_eq_left h]; linarith [dlt_le hw hs]

theorem ker_int (ha : 0 < α) (ha' : α < 1) (hw : 0 ≤ w.re) :
    IntegrableOn (ker α n w) (Ioi 0) := by
  refine ((env_int ha ha').mul_const (2^(n+1)*(1+‖w‖))).mono'
    (show Measurable (ker α n w) by unfold ker dlt; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using ker_le hw hs le_rfl

def raw (α : ℝ) (n : ℕ) (s : ℝ) := s^(-α-1) * (1 - Real.exp (-s))^(n+1)
def normal (α : ℝ) (n : ℕ) := ∫ s in Ioi (0 : ℝ), raw α n s

theorem raw_one (α : ℝ) (n : ℕ) (s : ℝ) : ker α n 1 s = ↑(raw α n s) := by
  simp [ker,raw,dlt,Complex.real_smul]

theorem normal_pos (ha : 0 < α) (ha' : α < 1) (n : ℕ) : 0 < normal α n := by
  have hp (s : ℝ) (hs : 0 < s) : 0 < raw α n s :=
    mul_pos (by positivity) (pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) _)
  have hi : IntegrableOn (raw α n) (Ioi 0) := by
    have hh := (ker_int (n:=n) ha ha' (by simp : 0 ≤ (1:ℂ).re)).re
    simp only [raw_one] at hh
    exact hh
  have hm : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] raw α n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (hp s hs).le
  apply (integral_pos_iff_support_of_nonneg_ae hm hi).mpr
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have h : Ioi (0:ℝ) ⊆ Function.support (raw α n) := fun s hs => (hp s hs).ne'
  rw [inter_eq_right.mpr h]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

theorem scale (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ s in Ioi (0:ℝ), ker α n x s) = (normal α n : ℂ) * (x:ℂ) ^ (α:ℂ) := by
  have he : EqOn (ker α n x) (fun s => x^(α+1) • ker α n 1 (s*x)) (Ioi 0) := by
    intro s hs
    change 0 < s at hs
    dsimp only [ker,dlt]
    rw [smul_smul,Real.mul_rpow hs.le hx.le,
      mul_left_comm,← Real.rpow_add hx,show α+1+(-α-1) = 0 by ring,Real.rpow_zero,mul_one,
      one_mul,Complex.ofReal_mul,mul_comm (s:ℂ)]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_smul,
    integral_comp_mul_right_Ioi (ker α n 1) 0 hx,zero_mul,smul_smul,
    Real.rpow_add_one hx.ne',mul_inv_cancel_right₀ hx.ne',Complex.real_smul,← Complex.ofReal_cpow hx.le]
  simp_rw [raw_one,integral_complex_ofReal,normal,mul_comm]

def kerD (α : ℝ) (n : ℕ) (z : ℂ) (s : ℝ) :=
  s^(-α-1) • ((↑(n+1:ℕ) : ℂ) * dlt z s ^ n * (Complex.exp (-(z*s)) * s))

theorem deriv (α : ℝ) (n : ℕ) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun w => ker α n w s) (kerD α n z s) z := by
  have hh := (((((hasDerivAt_id' z).mul_const (s:ℂ)).neg).cexp).const_sub 1).pow (n+1)
  simpa only [ker,kerD,dlt,Pi.smul_apply,Pi.pow_apply,one_mul,Nat.add_sub_cancel,mul_neg,neg_neg]
    using! hh.const_smul (s^(-α-1))

theorem hol (ha : 0 < α) (ha' : α < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun w => ∫ s in Ioi (0:ℝ), ker α n w s) {w | 0 < w.re} := by
  intro z hz
  change 0 < z.re at hz
  have hpos : 0 < z.re/2 := by positivity
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < -α) one_pos hpos
  have hb : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), ∀ w ∈ {w : ℂ | z.re/2 < w.re},
      ‖kerD α n w s‖ ≤ (s^(-α) * Real.exp (-(z.re/2) * s^(1:ℝ))) * ((↑(n+1:ℕ) : ℝ)*2^n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro w hw
    change 0 < s at hs
    change z.re/2 < w.re at hw
    simp only [kerD,norm_smul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hs _),abs_of_pos hs,Real.rpow_one,
      Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,← neg_mul]
    have h := dlt_le (hpos.trans hw).le hs
    rw [show s^(-α) = s^(-α-1)*s by rw [← Real.rpow_add_one hs.ne',sub_add_cancel]]
    calc
      _ ≤ s ^ (-α-1) * (↑(n+1:ℕ)*2^n * (Real.exp (-(z.re/2)*s)*s)) := by gcongr
      _ = _ := by ring
  have hm (w : ℂ) : Measurable (ker α n w) := by unfold ker dlt; fun_prop
  have hm' : Measurable (kerD α n z) := by unfold kerD dlt; fun_prop
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := ker α n) (F' := kerD α n)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change z.re/2 < z.re; linarith))
    (Eventually.of_forall fun w => (hm w).aestronglyMeasurable)
    (ker_int ha ha' hz.le) hm'.aestronglyMeasurable hb (H.mul_const _)
    (Eventually.of_forall fun s w _ => deriv α n w s)
  exact hi.2.differentiableAt.differentiableWithinAt

theorem on_right (ha : 0 < α) (ha' : α < 1) (n : ℕ) (hw : 0 < w.re) :
    (∫ s in Ioi (0:ℝ), ker α n w s) = (normal α n : ℂ) * w^(α:ℂ) := by
  let U := {z : ℂ | 0 < z.re}
  let F (z : ℂ) := ∫ s in Ioi (0:ℝ), ker α n z s
  let G (z : ℂ) := (normal α n : ℂ) * z^(α:ℂ)
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear 0
  have hf : DifferentiableOn ℂ F U := hol ha ha' n
  have hg : DifferentiableOn ℂ G U :=
    (differentiableOn_const _).mul (differentiableOn_id.cpow_const (fun _ hz => Or.inl hz))
  have hfr : ∃ᶠ z in 𝓝[≠] (1:ℂ), F z = G z := by
    have hlim : Tendsto (fun r : ℝ => (↑(1+r) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · simpa only [Function.comp_def,Pi.add_apply,add_zero,Complex.ofReal_one] using! (Complex.continuous_ofReal.comp
          (continuous_const.add continuous_id : Continuous (fun r : ℝ => 1+r))).continuousWithinAt
          (x := 0) (s := Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with x hx
        change 0 < x at hx
        simp [hx.ne']
    apply hlim.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact scale _ _ (by change 0 < x at hx; linarith : 0 < 1+x)
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hopen) hc.isPreconnected (by simp [U] : (1:ℂ) ∈ U) hfr hw

theorem marchaud (ha : 0 < α) (ha' : α < 1) (n : ℕ) (hw : w.re = 0) :
    (∫ s in Ioi (0:ℝ), ker α n w s) = (normal α n : ℂ) * w^(α:ℂ) := by
  by_cases hw' : w = 0
  · simp [hw',ker,dlt,Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha.ne')]
  let z := fun r : ℝ => w + r
  have hz : Tendsto z (𝓝[>] 0) (𝓝 w) := by
    simpa [z] using (show Continuous z by unfold z; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hi : Tendsto (fun r => ∫ s in Ioi (0:ℝ), ker α n (z r) s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0:ℝ), ker α n w s)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun s => env α 1 s * (2^(n+1)*(2+‖w‖))) _ _ ((env_int ha ha').mul_const _)
    · exact Eventually.of_forall fun s => (show Continuous (fun z => ker α n z s) by
        unfold ker dlt; fun_prop).continuousAt.tendsto.comp hz
    · exact Eventually.of_forall fun r =>
        (show Measurable (ker α n (z r)) by unfold ker dlt; fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
        with r hr hr'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      change 0 < r at hr
      change r < 1 at hr'
      refine ker_le (by simp [z,hw,hr.le]) hs ?_
      have he := norm_add_le w (↑r:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at he
      unfold z
      linarith
  have hwim : w ∈ Complex.slitPlane := Or.inr (fun him => hw' (Complex.ext hw him))
  have hpow : ContinuousAt (fun z : ℂ => z^(α:ℂ)) w :=
    continuousAt_id.cpow continuousAt_const hwim
  refine tendsto_nhds_unique_of_eventuallyEq hi
    ((hpow.tendsto.comp hz).const_mul (normal α n : ℂ)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact on_right ha ha' n (by change 0 < x at hx; simp [z,hw,hx] : 0 < (z x).re)

end PilotLean.A.March
-- Difference
namespace PilotLean.A.March
open MeasureTheory Set Unconditional Unconditional.Reduction Filter PilotLean.A.Fraction
open scoped FourierTransform SchwartzMap ENNReal Real Topology
variable {α β a b u s q M : ℝ} {d n : ℕ} {ν : Measure (Point d)} {j : ℕ}

def delta (ν : Measure (Point d)) (j : ℕ) (s u : ℝ) (n : ℕ) (ξ : Point d) :=
  ∫ p, Complex.exp (-(↑u * arg j ξ p)) * (dlt (arg j ξ p) s)^n ∂ν.prod (scoreMeasure d 1)

theorem delta_meas (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j n : ℕ) (u : ℝ) :
    Measurable (Function.uncurry (fun s => delta ν j s u n)) := by
  let H (z : (ℝ × Point d) × Pair d) :=
    Complex.exp (-(↑u * arg j z.1.2 z.2)) * (dlt (arg j z.1.2 z.2) z.1.1)^n
  have hh : Measurable H := by unfold H dlt arg vec dot; fun_prop
  exact (hh.stronglyMeasurable.integral_prod_right' (ν:=ν.prod (scoreMeasure d 1))).measurable

theorem exp_norm (j : ℕ) (u : ℝ) (ξ : Point d) (p : Pair d) :
    ‖Complex.exp (-(↑u * arg j ξ p))‖ = 1 := by
  simp [Complex.norm_exp,Complex.mul_re,arg_re]

theorem delta_int (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j n : ℕ) (u : ℝ)
    (hs : 0 < s) (ξ : Point d) :
    Integrable (fun p => Complex.exp (-(↑u * arg j ξ p)) * (dlt (arg j ξ p) s)^n)
      (ν.prod (scoreMeasure d 1)) := by
  refine (integrable_const ((2:ℝ)^n)).mono'
    (show Continuous (fun p => Complex.exp (-(↑u * arg j ξ p)) * (dlt (arg j ξ p) s)^n) by
      unfold dlt arg vec dot; fun_prop).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  rw [norm_mul,exp_norm,one_mul,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (dlt_le (arg_re _ _ _).symm.le hs) _

theorem delta_zero (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j : ℕ) (s u : ℝ) :
    delta ν j s u 0 = reg ν j u := by
  funext ξ
  simp only [delta,pow_zero,mul_one,reg_prod]

theorem delta_step (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j n : ℕ) (u : ℝ) (hs : 0 < s) :
    delta ν j s u (n+1) = delta ν j s u n - delta ν j s (u+s) n := by
  funext ξ
  rw [Pi.sub_apply,delta,delta,delta, ← integral_sub (delta_int ν j n u hs ξ) (delta_int ν j n (u+s) hs ξ)]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  rw [pow_succ,dlt,Complex.ofReal_add,add_mul,neg_add,Complex.exp_add,mul_comm (s:ℂ)]
  ring

theorem arg_le (j : ℕ) (ξ : Point d) {M : ℝ} (hM : 0 ≤ M) (hξ : ∀ i, |ξ i| ≤ M)
    (p : Pair d) : 1 + ‖arg j ξ p‖ ≤ majorant j p * (1+M) := by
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
  linarith

theorem pointwise (α : ℝ) (n : ℕ) (j : ℕ) (ξ : Point d) {M : ℝ}
    (hM : 0 ≤ M) (hξ : ∀ i, |ξ i| ≤ M) (hs : 0 < s)
    (p : Pair d) : ‖ker α n (arg j ξ p) s * Complex.exp (-(arg j ξ p))‖ ≤
      env α 1 s * (2^(n+1)*(majorant j p * (1+M))) := by
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,arg_re,neg_zero,Real.exp_zero,mul_one]
  exact ker_le (arg_re _ _ _).symm.le hs (arg_le _ _ hM hξ p)

theorem difference_formula (hsym : Symmetric a b ν) (ha : 0 < α) (ha' : α < 1)
    (n j : ℕ) (ξ : Point d) :
    (∫ s in Ioi (0 : ℝ), s^(-α-1) • delta ν j s 1 (n+1) ξ) =
      (normal α n) • fractional ν j α ξ := by
  have := prob hsym
  let μ := ν.prod (scoreMeasure d 1)
  let F (s : ℝ) (p : Pair d) := ker α n (arg j ξ p) s * Complex.exp (-(arg j ξ p))
  have hi : Integrable (Function.uncurry F) (((volume : Measure ℝ).restrict (Ioi 0)).prod μ) := by
    refine ((env_int ha ha').mul_prod (((majorant_int hsym j).mul_const (1+‖ξ‖)).const_mul
      (2^(n+1)))).mono' (show Measurable (Function.uncurry F) by
        unfold Function.uncurry F ker dlt arg vec dot; fun_prop).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), 0 < s from ae_restrict_mem measurableSet_Ioi)] with z hz
    exact pointwise α n j ξ (norm_nonneg _) (norm_le_pi_norm ξ) hz _
  have E := integral_integral_swap (f:=F) hi
  have hh : fractional ν j α ξ = ∫ p, integrand j α ξ p ∂μ := by
    simpa only [one_smul] using frac_prod hsym j ha ha' ξ zero_le_one
  rw [hh]
  refine Eq.trans ?_ (E.trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    dsimp only
    rw [delta,← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    simp only [F,ker,Complex.real_smul,Complex.ofReal_one,one_mul]
    ring
  · rw [← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    unfold F
    dsimp only
    rw [integral_mul_const,marchaud ha ha' n (arg_re _ _ _),integrand,Complex.real_smul,mul_assoc]

def cutoff (β s : ℝ) := min 1 (s^β)
theorem cut_pos (β : ℝ) (hs : 0 < s) : 0 < cutoff β s := by unfold cutoff; positivity

theorem growth_d (hsym : Symmetric a b ν) (hb0 : 0 < β) (hb : β < 1) (n j : ℕ) :
    ∃ D : ℝ, ∀ s : ℝ, 0 < s → ∀ ξ : Euclid d,
    ‖(cutoff β s)⁻¹ • delta ν j s 1 (n+1) (fun i => ξ i)‖ ≤ D * (1+‖ξ‖) := by
  have := prob hsym
  let μ := ν.prod (scoreMeasure d 1)
  refine ⟨2^(n+1) * (∫ p, majorant j p ∂μ),?_⟩
  intro s hs ξ
  have h := cut_pos β hs
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,delta]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (((majorant_int hsym j).mul_const (1+‖ξ‖)).const_mul (2^(n+1))).const_mul (cutoff β s)
  refine (integral_mono (delta_int ν j (n+1) 1 hs (fun i => ξ i)).norm hi ?_).trans_eq ?_
  · intro p
    have H := pointwise (-1) n j (fun i => ξ i) (norm_nonneg _) (PiLp.norm_apply_le ξ) hs p
    simp only [ker,env,neg_neg,sub_self,Real.rpow_zero,Real.rpow_one,one_smul,one_mul,
      norm_mul,norm_pow, Complex.norm_exp,Complex.neg_re,arg_re,neg_zero,Real.exp_zero,mul_one] at H
    dsimp only
    rw [norm_mul,exp_norm,one_mul,norm_pow]
    refine H.trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (by positivity) (mul_nonneg (majorant_nonneg _ _) (by positivity))))
    unfold cutoff
    apply le_min (min_le_left _ _)
    rcases le_total s 1 with h'|h'
    · exact (min_le_right (1:ℝ) s).trans
        ((Real.rpow_one s).ge.trans (Real.rpow_le_rpow_of_exponent_ge hs h' hb.le))
    · exact (min_le_left _ _).trans (Real.one_le_rpow h' (by linarith))
  · rw [integral_const_mul,integral_const_mul,integral_mul_const]
    unfold μ
    ring

theorem test_smul {m : Point d → ℂ} (h : testBound m q M) {c : ℝ} (hc : 0 ≤ c) :
    testBound (fun ξ => c • m ξ) q (c*M) := by
  intro f
  have he : PilotLean.B.Transfer.op (fun ξ => c • m ξ) f = c • PilotLean.B.Transfer.op m f := by
    funext x
    simp only [PilotLean.B.Transfer.op,Real.fourierInv_eq',Pi.smul_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun ξ => ?_
    simp only [Complex.real_smul,smul_eq_mul]
    ring
  change eLpNorm (PilotLean.B.Transfer.op (fun ξ => c • m ξ) f) _ _ ≤ _
  rw [he,eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hc,
    ENNReal.ofReal_mul hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) bot_le

def theoremCost (α β : ℝ) (n : ℕ) :=
  (normal α n)⁻¹ * ∫ s in Ioi (0 : ℝ), |env α β s|

theorem from_delta (hsym : Symmetric a b ν) (ha : 0 < α) (hab : α < β) (hb : β < 1)
    (hq : 1 < q) (H : ∀ s : ℝ, 0 < s →
        testBound (delta ν j s 1 (n+1)) q (cutoff β s * M)) :
    testBound (fractional ν j α) q (theoremCost α β n * M) := by
  have := prob hsym
  obtain ⟨D,hg⟩ := growth_d hsym (ha.trans hab) hb n j
  let m := fun s ξ => (cutoff β s)⁻¹ • delta ν j s 1 (n+1) ξ
  have hm : Measurable (Function.uncurry m) :=
    ((show Measurable (cutoff β) by unfold cutoff; fun_prop).comp measurable_fst).inv.smul
      (delta_meas ν j (n+1) 1)
  have he (s : ℝ) (hs : 0 < s) : testBound (m s) q M := by
    have hh := test_smul (H s hs) (inv_pos.mpr (cut_pos β hs)).le
    rw [inv_mul_cancel_left₀ (cut_pos β hs).ne'] at hh
    exact hh
  have h := PilotLean.A.Transfer.transfer hq hm hg (show Measurable (env α β) by unfold env; fun_prop)
    (env_int ha hab) he
  have hp := normal_pos ha (hab.trans hb) n
  have H' := test_smul h (inv_pos.mpr hp).le
  have heq : (fun ξ => (normal α n)⁻¹ • ∫ s in Ioi (0:ℝ), env α β s • m s ξ) =
      fractional ν j α := by
    funext ξ
    rw [← inv_smul_smul₀ hp.ne' (fractional ν j α ξ),← difference_formula hsym ha (hab.trans hb)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change (s^(-α-1) * cutoff β s) • ((cutoff β s)⁻¹ • delta ν j s 1 (n+1) ξ) = _
    rw [smul_smul,mul_inv_cancel_right₀ (cut_pos β hs).ne']
  rw [heq,← mul_assoc] at H'
  exact H'

end PilotLean.A.March

end
