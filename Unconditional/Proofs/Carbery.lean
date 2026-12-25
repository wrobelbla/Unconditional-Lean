module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Unconditional.Proofs.FractionalSymbols
public import Unconditional.Proofs.MultiplierTransfer
public import Unconditional.Proofs.RegularizedAverages

@[expose] public section

/-! Fractional integration in the scale variable. -/

noncomputable section
namespace PilotLean.D.Local
open MeasureTheory Filter Unconditional Unconditional.Reduction Set
open scoped ENNReal SchwartzMap FourierTransform Topology
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {q α : ℝ}

theorem max_norm (hq : 0 < q) {f g : E → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {K : ℝ≥0∞}
    (h₁ : eLpNorm f (ENNReal.ofReal q) μ ≤ K)
    (h₂ : eLpNorm g (ENNReal.ofReal q) μ ≤ K) :
    eLpNorm (fun x => max (f x) (g x)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((2:ℝ)^(1/q)) * K := by
  apply (ENNReal.rpow_le_rpow_iff hq).mp
  rw [norm_pow_eq hq (hf.aemeasurable.max hg.aemeasurable).aestronglyMeasurable, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), one_div, inv_mul_cancel₀ hq.ne',
    Real.rpow_one, ENNReal.ofReal_ofNat, two_mul]
  have h₁' := ENNReal.rpow_le_rpow h₁ hq.le
  have h₂' := ENNReal.rpow_le_rpow h₂ hq.le
  rw [norm_pow_eq hq hf] at h₁'
  rw [norm_pow_eq hq hg] at h₂'
  refine le_trans ?_ (add_le_add h₁' h₂')
  rw [← lintegral_add_left' (hf.eNorm.pow_const q)]
  apply lintegral_mono
  intro x
  dsimp only
  rcases le_total (f x) (g x) with h|h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

theorem choose_K (hα : 1/q < α) :
    ∃ K : ℝ, 0 < K ∧ (2:ℝ)^(1/q) * (K * (2:ℝ)⁻¹ ^ α) + 1 ≤ K := by
  have he : (2:ℝ)^(1/q) * (2:ℝ)⁻¹ ^ α < 1 := by
    rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα)
  let a := (2:ℝ)^(1/q) * (2:ℝ)⁻¹ ^ α
  have hp : 0 < 1 - a := sub_pos.mpr he
  refine ⟨(1-a)⁻¹, by positivity, ?_⟩
  have h : (1-a) * (1-a)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  change (2:ℝ)^(1/q) * ((1-a)⁻¹ * (2:ℝ)⁻¹ ^ α) + 1 ≤ _
  rw [mul_left_comm]
  change (1-a)⁻¹ * a + 1 ≤ _
  linarith

theorem chain (hq : 1 < q) (hα : 0 < α) {K : ℝ} (hk : 0 < K)
    (hK : (2:ℝ)^(1/q) * (K * (2:ℝ)⁻¹ ^ α) + 1 ≤ K)
    (F : ℝ → E → ℂ) (N : ℝ≥0∞)
    (hm : ∀ t ∈ Icc (1:ℝ) 2, AEStronglyMeasurable (F t) μ)
    (hb : ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2, s ≤ t →
      eLpNorm (F t - F s) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ((t-s)^α)*N)
    (S : Finset ℝ) (hs : ∀ t ∈ S, t ∈ Icc (1:ℝ) 2)
    (a : ℝ) (ha : a ∈ S) (hl : ∀ t ∈ S, a ≤ t)
    (R : ℝ) (hr : 0 ≤ R) (hu : ∀ t ∈ S, t ≤ a + R) :
    ∃ g : E → ℝ, AEStronglyMeasurable g μ ∧
      eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K*R^α)*N ∧
      ∀ t ∈ S, ∀ x, ‖F t x - F a x‖ ≤ g x := by
  induction S using Finset.strongInductionOn generalizing a R with
  | _ S ih =>
    let b := S.max' ⟨a,ha⟩
    have hbm : b ∈ S := S.max'_mem _
    have hb' (t) (ht : t ∈ S) : t ≤ b := S.le_max' t ht
    rcases (hl b hbm).eq_or_lt with he|hlt
    · refine ⟨0,aestronglyMeasurable_zero,by simp,?_⟩
      intro t ht x
      rw [le_antisymm (hb' t ht) (he ▸ hl t ht : b ≤ t), ← he]
      simp
    let l := S.filter (fun t => t ≤ (a+b)/2)
    let r := S.filter (fun t => (a+b)/2 < t)
    have hla : a ∈ l := Finset.mem_filter.mpr ⟨ha,by linarith⟩
    have hrb : b ∈ r := Finset.mem_filter.mpr ⟨hbm,by linarith⟩
    have hls : l ⊂ S := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨b,hbm,fun h => by linarith [(Finset.mem_filter.mp (show b ∈ l from h)).2]⟩
    have hrs : r ⊂ S := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨a,ha,fun h => by linarith [(Finset.mem_filter.mp (show a ∈ r from h)).2]⟩
    let c := r.min' ⟨b,hrb⟩
    have hcr : c ∈ r := r.min'_mem _
    have hcs := hrs.1 hcr
    have hcl : (a+b)/2 < c := (Finset.mem_filter.mp hcr).2
    have hbu := hu b hbm
    obtain ⟨g,hg,hgn,hgd⟩ := ih l hls (fun t ht => hs t (hls.1 ht)) a hla
      (fun t ht => hl t (hls.1 ht)) (R/2) (by positivity)
      (fun t ht => by linarith [(Finset.mem_filter.mp ht).2])
    obtain ⟨k,hk',hkn,hkd⟩ := ih r hrs (fun t ht => hs t (hrs.1 ht)) c hcr
      (fun t ht => r.min'_le _ ht) (R/2) (by positivity)
      (fun t ht => by linarith [hb' t (hrs.1 ht)])
    have hm' := (hm c (hs c hcs)).sub (hm a (hs a ha))
    let P := fun x => max (g x) (k x)
    let Q := fun x => ‖(F c - F a) x‖
    have hP : AEStronglyMeasurable P μ :=
      (hg.aemeasurable.max hk'.aemeasurable).aestronglyMeasurable
    refine ⟨P+Q,hP.add hm'.norm,?_,?_⟩
    · have hq0 : 0 < q := by linarith
      have hQ : eLpNorm Q (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (R^α)*N := by
        unfold Q
        rw [eLpNorm_norm _ hm']
        exact (hb a (hs a ha) c (hs c hcs) (hl c hcs)).trans (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith) (by linarith [hu c hcs]) hα.le)) bot_le)
      refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq.le)).trans
        ((add_le_add (max_norm hq0 hg hk' hgn hkn) hQ).trans ?_)
      rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv R, Real.mul_rpow hr (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr α)]
    · intro t ht x
      change _ ≤ max (g x) (k x) + ‖F c x - F a x‖
      rcases le_or_gt t ((a+b)/2) with ht'|ht'
      · exact le_add_of_le_of_nonneg ((hgd _ (Finset.mem_filter.mpr ⟨ht,ht'⟩) x).trans
          (le_max_left _ _)) (norm_nonneg _)
      · exact (norm_sub_le_norm_sub_add_norm_sub _ (F c x) _).trans (add_le_add
          ((hkd _ (Finset.mem_filter.mpr ⟨ht,ht'⟩) x).trans (le_max_right _ _)) le_rfl)

theorem window_holder (hq : 1 < q) (hα : 1/q < α) {K A B : ℝ} (hk : 0 < K)
    (hK : (2:ℝ)^(1/q) * (K * (2:ℝ)⁻¹ ^ α) + 1 ≤ K) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (T : Family d) (h : ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal q) volume →
      (∀ t ∈ Icc (1:ℝ) 2, AEStronglyMeasurable (T f t) volume) ∧
      eLpNorm (T f 1) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal q) volume ∧
      ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2, s ≤ t →
        eLpNorm (T f t - T f s) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ((t-s)^α) * (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal q) volume)) :
    bound (cut T) q (K*B + A) := by
  intro f hf S
  obtain ⟨hm,h1,hb'⟩ := h f hf
  let R := insert 1 ((S.image (fun r : ℚ => (r : ℝ))).filter (· ∈ Icc (1:ℝ) 2))
  have hR : ∀ t ∈ R, t ∈ Icc (1:ℝ) 2 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨le_rfl,by norm_num⟩
    · exact (Finset.mem_filter.mp ht).2
  have hR1 : (1:ℝ) ∈ R := Finset.mem_insert_self _ _
  have hq0 : 0 < q := by linarith
  obtain ⟨g,hg,hgn,hgd⟩ := chain hq (lt_trans (by positivity) hα) hk hK (T f) _
    hm hb' R hR 1 hR1 (fun t ht => (hR t ht).1) 1 zero_le_one
    (fun t ht => by linarith [(hR t ht).2])
  refine ⟨g + (fun x => ‖T f 1 x‖), hg.add (hm 1 (hR 1 hR1)).norm, ?_, ?_⟩
  · rw [ENNReal.ofReal_add (by positivity) ha, ENNReal.ofReal_mul hk.le, add_mul, mul_assoc]
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq.le)).trans ?_
    rw [eLpNorm_norm _ (hm 1 (hR 1 hR1))]
    simpa only [Real.one_rpow,mul_one] using add_le_add hgn h1
  · refine Eventually.of_forall fun x r => ?_
    unfold cut
    rw [Pi.add_apply]
    split
    next ht =>
      have hr : (r.val : ℝ) ∈ R := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨r.val,r.property.1,rfl⟩,ht⟩)
      exact (norm_le_norm_sub_add _ (T f 1 x)).trans (add_le_add (hgd _ hr x) le_rfl)
    next =>
      have hh := hgd 1 hR1 x
      simp only [sub_self,norm_zero] at hh
      rw [norm_zero]
      exact add_nonneg hh (norm_nonneg _)

def gammaInt (α : ℝ) (z : ℂ) (s : ℝ) := (↑(s^(α-1)) : ℂ) * Complex.exp (-(z*s))

theorem gamma_meas (α : ℝ) (z : ℂ) : Measurable (gammaInt α z) := by
  unfold gammaInt
  fun_prop

theorem gamma_norm (α : ℝ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖gammaInt α z s‖ = s^(α-1) * Real.exp (-z.re*s) := by
  simp [gammaInt,Complex.norm_exp,abs_of_pos (Real.rpow_pos_of_pos hs (α-1))]

theorem gamma_int (ha : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (gammaInt α z) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (show -1 < α-1 by linarith) one_pos hz
  apply H.mono' (gamma_meas α z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [gamma_norm α z hs,Real.rpow_one]

theorem gamma_diff (ha : 0 < α) :
    DifferentiableOn ℂ (fun z => ∫ s in Ioi (0:ℝ), gammaInt α z s) {z | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  let D := fun (w : ℂ) (s : ℝ) => gammaInt α w s * (-s)
  have he (w : ℂ) (s : ℝ) : HasDerivAt (fun w => gammaInt α w s) (D w s) w := by
    have hh := ((((hasDerivAt_id' w).mul_const (s:ℂ)).neg).cexp).const_mul ((s^(α-1) : ℝ) : ℂ)
    simpa only [one_mul,mul_assoc,D,gammaInt] using! hh
  have hpos : 0 < z.re / 2 := by positivity
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < α) one_pos hpos
  have hb : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), ∀ w ∈ {w : ℂ | z.re/2 < w.re},
      ‖D w s‖ ≤ s^α * Real.exp (-(z.re/2) * s^(1:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro w hw
    change 0 < s at hs
    change z.re/2 < w.re at hw
    rw [show D w s = _ from rfl,norm_mul,gamma_norm _ _ hs,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,Real.rpow_one,mul_right_comm,
      ← Real.rpow_add_one hs.ne',sub_add_cancel]
    gcongr
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := gammaInt α) (F' := D)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change z.re/2 < z.re; linarith))
    (Eventually.of_forall fun w => (gamma_meas α w).aestronglyMeasurable)
    (gamma_int ha hz) (((gamma_meas α z).mul (Complex.measurable_ofReal.neg)).aestronglyMeasurable)
    hb H (Eventually.of_forall fun s w _ => he w s)
  exact hi.2.differentiableAt.differentiableWithinAt

theorem laplace (ha : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    (∫ s in Ioi (0:ℝ), gammaInt α z s) * z^(α:ℂ) = Real.Gamma α := by
  let U := {z : ℂ | 0 < z.re}
  let F (z : ℂ) := (∫ s in Ioi (0:ℝ), gammaInt α z s) * z^(α:ℂ)
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear 0
  have hf : DifferentiableOn ℂ F U :=
    (gamma_diff ha).mul (differentiableOn_id.cpow_const (fun _ hw => Or.inl hw))
  have hr {x : ℝ} (hx : 0 < x) : F x = Real.Gamma α := by
    have e : (∫ s in Ioi (0:ℝ), gammaInt α x s) =
        ↑((1/x)^α * Real.Gamma α) := by
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx,← integral_complex_ofReal]
      simp only [gammaInt,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
    unfold F
    rw [e, ← Complex.ofReal_cpow hx.le,← Complex.ofReal_mul,one_div,
      Real.inv_rpow hx.le,mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]
  have hfr : ∃ᶠ w in 𝓝[≠] (1:ℂ), F w = (Real.Gamma α : ℂ) := by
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
    exact hr (by change 0 < x at hx; linarith : 0 < 1+x)
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hc.isPreconnected (by simp [U] : (1:ℂ) ∈ U) hfr hz

def ker (α u : ℝ) : ℝ := if 0 < u then u^(α-1) else 0
def diff (α h u : ℝ) : ℝ := ker α u - ker α (u-h)

theorem ker_int {b : ℝ} (ha : 0 < α) (hb : 0 ≤ b) :
    IntegrableOn (ker α) (Ioc 0 b) ∧ (∫ x in Ioc 0 b, ker α x) = b^α/α := by
  have he : EqOn (ker α) (fun x => x^(α-1)) (Ioc 0 b) :=
    fun x hx => ite_eq_left hx.1
  constructor
  · rw [integrableOn_congr_fun he measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  · rw [setIntegral_congr_fun measurableSet_Ioc he,← intervalIntegral.integral_of_le hb,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,Real.zero_rpow ha.ne',sub_zero]

theorem ker_pos {α : ℝ} (x : ℝ) : 0 ≤ ker α x := by
  unfold ker
  split <;> positivity

theorem diff_int (ha : 0 < α) (ha' : α < 1) {h : ℝ} (hh : 0 ≤ h) :
    IntegrableOn (diff α h) (Ioi 0) ∧ (∫ x in Ioi 0, |diff α h x|) ≤ 2*h^α/α := by
  have H (b : ℝ) (hb : h ≤ b) :
      IntegrableOn (diff α h) (Ioc h b) ∧ (∫ x in h..b, ‖diff α h x‖) ≤ h^α/α := by
    have H₁ : IntervalIntegrable (ker α) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mpr (ker_int ha hh).1
    have H₂ : IntervalIntegrable (ker α) volume h b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        ((ker_int ha (hh.trans hb)).1.mono_set (Ioc_subset_Ioc_left hh))
    have bh := sub_nonneg.mpr hb
    have H₃ : IntervalIntegrable (fun x => ker α (x-h)) volume h b := by
      simpa only [zero_add,sub_add_cancel] using
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le bh).mpr (ker_int ha bh).1).comp_sub_right h
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (H₂.sub H₃),?_⟩
    have e : (∫ x in h..b, ‖diff α h x‖) = ∫ x in h..b, ker α (x-h) - ker α x := by
      rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have hx' : 0 < x-h := sub_pos.mpr hx.1
      have hx0 := hh.trans_lt hx.1
      dsimp only
      rw [Real.norm_eq_abs,diff,abs_of_nonpos,neg_sub]
      apply sub_nonpos.mpr
      simp only [ker,ite_eq_left hx0,ite_eq_left hx']
      exact Real.rpow_le_rpow_of_nonpos hx' (by linarith) (by linarith)
    rw [e,intervalIntegral.integral_sub H₃ H₂,intervalIntegral.integral_comp_sub_right,
      sub_self,intervalIntegral.integral_of_le bh,(ker_int ha bh).2]
    have h₄ := intervalIntegral.integral_add_adjacent_intervals H₁ H₂
    rw [intervalIntegral.integral_of_le hh,(ker_int ha hh).2,
      intervalIntegral.integral_of_le (hh.trans hb),(ker_int ha (hh.trans hb)).2] at h₄
    linarith [div_le_div_of_nonneg_right
      (Real.rpow_le_rpow bh (by linarith : b-h ≤ b) ha.le) ha.le]
  have hi : IntegrableOn (diff α h) (Ioi h) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (h^α/α) h
      (b := fun r : ℝ => max r h) (fun r => (H _ (le_max_right r h)).1)
      (tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id)
      (Eventually.of_forall fun r => (H _ (le_max_right r h)).2)
  have ht : (∫ x in Ioi h, ‖diff α h x‖) ≤ h^α/α :=
    le_of_tendsto (intervalIntegral_tendsto_integral_Ioi h hi.norm tendsto_id)
      ((eventually_ge_atTop h).mono fun r hr => (H r hr).2)
  have hd : EqOn (diff α h) (ker α) (Ioc 0 h) := by
    intro x hx
    simp [diff,ker,not_lt.mpr (sub_nonpos.mpr hx.2)]
  have hi' := (integrableOn_congr_fun hd measurableSet_Ioc).mpr (ker_int ha hh).1
  rw [← Ioc_union_Ioi_eq_Ioi hh]
  refine ⟨hi'.union hi,?_⟩
  rw [setIntegral_union (show Disjoint (Ioc 0 h) (Ioi h) from disjoint_left.mpr fun x hx hx' => not_lt.mpr hx.2 hx')
    measurableSet_Ioi hi'.abs hi.abs]
  have e : EqOn (fun x => |diff α h x|) (ker α) (Ioc 0 h) :=
    fun x hx => by dsimp; rw [hd hx,abs_of_nonneg (ker_pos _)]
  rw [setIntegral_congr_fun measurableSet_Ioc e,(ker_int ha hh).2]
  simp only [Real.norm_eq_abs] at ht
  exact (add_le_add le_rfl ht).trans_eq (by ring)

theorem shifted {z : ℂ} {h : ℝ} (hh : 0 ≤ h) :
    let G := (Ioi (0:ℝ)).indicator (gammaInt α z)
    (Ioi (0:ℝ)).indicator (fun x => (diff α h x : ℂ) * Complex.exp (-(z*x))) =
      fun x => G x - G (x-h) * Complex.exp (-(z*h)) := by
  intro G
  have he (x : ℝ) : G x = (ker α x : ℂ) * Complex.exp (-(z*x)) := by
    simp only [G,indicator,mem_Ioi,gammaInt,ker]
    split <;> simp
  funext x
  rw [he,he, mul_assoc,← Complex.exp_add, Complex.ofReal_sub,
    show -(z * (x-h)) + -(z*h) = -(z*x) by ring]
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi 0 from hx)]
    simp only [diff,Complex.ofReal_sub,sub_mul]
  · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx)]
    simp [hx,ker,not_lt.mpr (by linarith : x-h ≤ 0)]

theorem shift_gamma (ha : 0 < α) {z : ℂ} (hz : 0 < z.re) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x in Ioi (0:ℝ), (diff α h x : ℂ) * Complex.exp (-(z*x))) * z^(α:ℂ) =
    (Real.Gamma α : ℂ) * (1 - Complex.exp (-(z*h))) := by
  let G := (Ioi (0:ℝ)).indicator (gammaInt α z)
  have hg : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr (gamma_int ha hz)
  have hgi : (∫ x, G x) * z^(α:ℂ) = Real.Gamma α := by
    unfold G
    rw [integral_indicator measurableSet_Ioi]
    exact laplace ha hz
  have hs : Integrable (fun x => G (x-h)) :=
    by simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_right volume (-h)).integrable_comp_of_integrable hg
  rw [← integral_indicator measurableSet_Ioi]
  rw [shifted hh]
  change (∫ x, G x - G (x-h) * Complex.exp (-(z*h))) * z^(α:ℂ) = (Real.Gamma α : ℂ) * (1 - Complex.exp (-(z*h)))
  rw [integral_sub hg (hs.mul_const _),integral_mul_const,integral_sub_right_eq_self]
  generalize (∫ x, G x) = w at hgi ⊢
  rw [← hgi]
  ring

theorem measurable_diff (α h : ℝ) : Measurable (diff α h) := by
  have H : Measurable (ker α) := by
    unfold ker
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  exact H.sub (H.comp (measurable_id.sub measurable_const))

theorem boundary (ha : 0 < α) (ha' : α < 1) {w : ℂ} (hw : w.re = 0)
    (hw' : w ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x in Ioi (0:ℝ), (diff α h x : ℂ) * Complex.exp (-(w*x))) * w^(α:ℂ) =
    (Real.Gamma α : ℂ) * (1 - Complex.exp (-(w*h))) := by
  let z := fun r : ℝ => w + r
  let F (z : ℂ) (x : ℝ) := (diff α h x : ℂ) * Complex.exp (-(z*x))
  have hz : Tendsto z (𝓝[>] 0) (𝓝 w) := by
    simpa [z] using (show Continuous z by unfold z; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hi : Tendsto (fun r => ∫ x in Ioi (0:ℝ), F (z r) x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0:ℝ), F w x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |diff α h x|) _ _
      (diff_int ha ha' hh).1.abs
    · exact Eventually.of_forall fun x => (show Continuous (fun z => F z x) by
        unfold F; fun_prop).continuousAt.tendsto.comp hz
    · exact Eventually.of_forall fun r =>
        ((Complex.measurable_ofReal.comp (measurable_diff α h)).mul
          (show Measurable (fun x : ℝ => Complex.exp (-(z r*x))) by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < r at hr
      change 0 < x at hx
      simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
        Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
        sub_zero,z,Complex.add_re,hw,zero_add]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hwim : w ∈ Complex.slitPlane := Or.inr (fun him => hw' (Complex.ext hw him))
  have hpow : ContinuousAt (fun z : ℂ => z^(α:ℂ)) w :=
    continuousAt_id.cpow continuousAt_const hwim
  have hR : Continuous (fun z : ℂ => (Real.Gamma α : ℂ) * (1 - Complex.exp (-(z*h)))) := by fun_prop
  refine tendsto_nhds_unique_of_eventuallyEq (hi.mul (hpow.tendsto.comp hz))
    (hR.continuousAt.tendsto.comp hz) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact shift_gamma ha (z := z r) (by simpa [z,hw] using (show 0 < r from hr)) hh

theorem scaled_cpow {w : ℂ} (hw : w ≠ 0) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    ((x:ℂ)*w) ^ (α:ℂ) = (↑(x^α):ℂ)*w^(α:ℂ) := by
  rw [Complex.ofReal_cpow hx.le, Complex.cpow_def_of_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hw), Complex.log_ofReal_mul hx hw,
    add_mul,Complex.exp_add, Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.ofReal_log hx.le]

def coeff (α s h u : ℝ) := diff α h u / (Real.Gamma α * (s+u)^α)

theorem identity {s t : ℝ} (ha : 0 < α) (ha' : α < 1) (hs : 1 ≤ s) (hst : s ≤ t)
    (w : ℂ) (hw : w.re = 0) :
    (∫ u in Ioi (0:ℝ), coeff α s (t-s) u •
        (((↑(s+u) : ℂ)*w) ^ (α:ℂ) * Complex.exp (-(↑(s+u)*w)))) =
      Complex.exp (-(↑s*w)) - Complex.exp (-(↑t*w)) := by
  by_cases hw' : w = 0
  · simp [hw',Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha.ne')]
  have hG := Real.Gamma_pos_of_pos ha
  have hG' := Complex.ofReal_ne_zero.mpr hG.ne'
  have he := boundary ha ha' hw hw' (sub_nonneg.mpr hst)
  let A := w^(α:ℂ) * Complex.exp (-(↑s*w)) / ↑(Real.Gamma α)
  let F := fun u : ℝ => (diff α (t-s) u : ℂ) * Complex.exp (-(w*u))
  calc
    _ = ∫ u in Ioi (0:ℝ), F u * A := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' : 0 < s+u := by change 0 < u at hu; linarith
      have hpu := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu' α).ne'
      dsimp only [F,A]
      rw [Complex.real_smul,coeff,Complex.ofReal_div,Complex.ofReal_mul,scaled_cpow hw' hu',
        Complex.ofReal_add,show -(((s:ℂ)+u)*w) = -(w*u) + -(s*w) by ring,Complex.exp_add]
      field_simp
    _ = _ := by
      rw [integral_mul_const]
      unfold A F
      rw [mul_div_assoc',← mul_assoc,he,Complex.ofReal_sub]
      field_simp
      rw [sub_mul,one_mul,← Complex.exp_add,show -(w*((t:ℂ)-s)) + -(w*s) = -(w*t) by ring]

theorem coeff_bounds {s h : ℝ} (ha : 0 < α) (ha' : α < 1) (hs : 1 ≤ s) (hh : 0 ≤ h) :
    Measurable (coeff α s h) ∧ IntegrableOn (coeff α s h) (Ioi 0) ∧
    IntegrableOn (fun u => |coeff α s h u| * (s+u)^α) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), |coeff α s h u|) ≤ h^α * (2 / α / Real.Gamma α) := by
  have hg := Real.Gamma_pos_of_pos ha
  have hm : Measurable (coeff α s h) := (measurable_diff α h).div (by fun_prop)
  obtain ⟨hi,hb⟩ := diff_int ha ha' hh
  have he (u : ℝ) (hu : 0 < u) : |coeff α s h u| * (s+u)^α = |diff α h u| / Real.Gamma α := by
    have hu' : 0 < s+u := by linarith
    have hp := Real.rpow_pos_of_pos hu' α
    rw [coeff,abs_div,abs_of_pos (mul_pos hg hp)]
    field_simp
  have hl : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), |coeff α s h u| ≤ |diff α h u| / Real.Gamma α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [← he u hu]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow (by change 0 < u at hu; linarith) ha.le)
  have hc : IntegrableOn (coeff α s h) (Ioi 0) :=
    (hi.abs.div_const (Real.Gamma α)).mono' hm.aestronglyMeasurable hl
  refine ⟨hm,hc,(hi.abs.div_const (Real.Gamma α)).congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (he u hu).symm
  · refine (integral_mono_ae hc.abs (hi.abs.div_const (Real.Gamma α)) hl).trans ?_
    rw [integral_div]
    exact (div_le_div_of_nonneg_right hb hg.le).trans_eq (by ring)

end PilotLean.D.Local
end
noncomputable section
namespace PilotLean.D.Local
open MeasureTheory Unconditional Unconditional.Reduction Set
open scoped ENNReal

theorem carbery : Unconditional.Reduction.CarberyLocal := by
  intro a b q α _ _ hq _ hα hα'
  have hq0 : 0 < q := by linarith
  have hα0 : 0 < α := (by positivity : 0 < 1 / q).trans hα
  obtain ⟨K,hk,hK⟩ := choose_K hα
  let L := 2 / α / Real.Gamma α
  have hl : 0 < L := by
    have hg := Real.Gamma_pos_of_pos hα0
    unfold L
    positivity
  refine ⟨K*L+1,by positivity,?_⟩
  intro d _ ν hsym j M hM htest
  have := PilotLean.A.Fraction.prob hsym
  have e : (K*L+1)*(1+M) = K*(L*M)+(1+M+K*L) := by ring
  rw [e]
  refine window_holder hq hα hk hK (by positivity) (by positivity) _ ?_
  intro f hf
  obtain ⟨hm,h1,har⟩ := PilotLean.C.Transfer.transfer ν j hq hf
  refine ⟨fun t _ => hm t,h1.trans (le_mul_of_one_le_left bot_le
    (ENNReal.one_le_ofReal.mpr (by linarith [mul_pos hk hl]))),?_⟩
  intro s hs t _ hst
  let k := coeff α s (t-s)
  obtain ⟨hkm,hki,hki',hbound⟩ := coeff_bounds hα0 hα' hs.1 (sub_nonneg.mpr hst)
  obtain ⟨hmeas,hgrowth⟩ := PilotLean.A.Fraction.growth hsym j hα0 hα'
  have htest' := PilotLean.B.Transfer.transfer hq hM hs.1 hα0 hα' hmeas hgrowth htest k hkm hki hki'
  have he : (fun ξ => ∫ u in Set.Ioi (0:ℝ), k u • fractional ν j α ((s+u) • ξ)) =
      PilotLean.Phase.reg ν j s - PilotLean.Phase.reg ν j t := by
    funext ξ
    exact PilotLean.A.Fraction.transfer (t:=t) hsym j hα0 hα' hs.1 k hki hki' (identity hα0 hα' hs.1 hst) ξ
  rw [he] at htest'
  refine (har s t _ (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hM.le) htest').trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hst) α)]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right hbound hM.le).trans_eq (by unfold L; ring)

end PilotLean.D.Local

end
