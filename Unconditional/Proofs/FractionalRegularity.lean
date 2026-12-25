module

public import Unconditional.Paper
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

noncomputable section
/-! Integrability of the inverse Fourier transform of a fractional
heat multiplier on Schwartz tests. -/
namespace PilotLean.C
open MeasureTheory Unconditional Unconditional.ColumnCalc Filter Real Set
open scoped FourierTransform SchwartzMap RealInnerProductSpace

variable {d : ℕ} {a b t : ℝ}

def coef (a b s : ℝ) : ℝ := s ^ ((1-a)-1) / (s+b)

theorem coef_int (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) :
    IntegrableOn (coef a b) (Ioi 0) := by
  have hm : Measurable (coef a b) := by unfold coef; fun_prop
  have he : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ioi, mem_Ioc, mem_union]; constructor
    · exact fun h => (le_or_gt x 1).imp_left fun hx => ⟨h,hx⟩
    · rintro (h|h)
      · exact h.1
      · exact lt_trans zero_lt_one h
  rw [he, integrableOn_union]
  constructor
  · have H : IntegrableOn (fun s : ℝ => s ^ ((1-a)-1) * exp (-(1*s))) (Ioi 0) := by
      apply Integrable.of_integral_ne_zero
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1-a) zero_lt_one]
      exact (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))).ne'
    refine ((H.mono_set Ioc_subset_Ioi_self).mul_const (exp 1 / b)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [coef,Real.norm_eq_abs,abs_of_pos (by positivity),one_mul]
    refine (div_le_div_of_nonneg_left (by positivity) hb (by linarith)).trans ?_
    rw [← mul_div_assoc, mul_assoc, ← exp_add]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by linarith [hs.2]))) hb.le
  · have h := integrableOn_Ioi_rpow_of_lt (by linarith : -a-1 < -1) zero_lt_one
    refine h.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [coef,Real.norm_eq_abs,abs_of_pos (by positivity),
      show (1-a)-1 = -a by ring,Real.rpow_sub_one hs0.ne']
    exact div_le_div_of_nonneg_left (by positivity) hs0 (by linarith)

theorem gamma_identity (ha : 0 < a) (ha' : a < 1) {u : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    (∫ s : ℝ in Ioi 0, (coef a b s / Gamma (1-a)) *
        ((s+b) * u * exp (-(s+b) * u))) = u^a * exp (-b*u) := by
  have hga := Real.Gamma_pos_of_pos (by linarith : 0 < 1-a)
  have he (s : ℝ) (hs : 0 < s) :
      coef a b s / Gamma (1-a) * ((s+b) * u * exp (-(s+b)*u)) =
      (s ^ ((1-a)-1) * exp (-(u*s))) * (u * exp (-b*u) / Gamma (1-a)) := by
    rw [coef, show -(s+b)*u = -(u*s) + -b*u by ring, exp_add]
    field_simp
  rw [setIntegral_congr_fun (s := Ioi (0:ℝ)) (f := fun s => (coef a b s / Gamma (1-a)) * ((s+b) * u * exp (-(s+b) * u))) (g := fun s => (s ^ ((1-a)-1) * exp (-(u*s))) * (u * exp (-b*u) / Gamma (1-a))) measurableSet_Ioi (fun _ hs => he _ hs), integral_mul_const]
  rcases hu.eq_or_lt with hu|hu
  · subst u; simp [Real.zero_rpow ha.ne']
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1-a) hu,
    one_div, Real.inv_rpow hu.le, Real.rpow_sub hu, Real.rpow_one]
  field_simp

def ph (ξ x : Point d) := Complex.exp (↑(-2 * π * dot x ξ) * Complex.I)
theorem ph_norm (ξ x : Point d) : ‖ph ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem ph_add (ξ x y : Point d) : ph ξ (x+y) = ph ξ x * ph ξ y := by
  have he : dot (x + y) ξ = dot x ξ + dot y ξ := by
    simp [dot,add_mul,Finset.sum_add_distrib]
  rw [ph,ph,ph,he,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

abbrev Pair (d : ℕ) := Point d × Point d
def pairLaw (d : ℕ) := (scoreMeasure d 1).prod (scoreMeasure d 1)
instance (d : ℕ) : IsProbabilityMeasure (pairLaw d) := by unfold pairLaw; infer_instance

def pairWeight (p : Pair d) : ℂ :=
  ((-2 * π : ℝ) : ℂ)⁻¹ * ∑ i, score 1 i p.1 * score 1 i p.2

theorem pair_int : Integrable (pairWeight (d := d)) (pairLaw d) := by
  unfold pairWeight pairLaw
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  have h := (score_memLp 1 i).integrable (by norm_num)
  exact h.mul_prod h

theorem one_score (i : Fin d) (ξ : Point d) :
    (∫ x, score 1 i x * ph ξ x ∂scoreMeasure d 1) =
      ↑(2*π*ξ i) * Complex.I * ↑(exp (-π * ∑ j, ξ j ^ 2)) := by
  rw [Finset.mul_sum,exp_sum,Complex.ofReal_prod]
  simpa only [ph,Finset.mem_univ,ite_true,Complex.ofReal_prod] using
    coordinateScoreFourier Finset.univ (j := i) (Finset.mem_univ _) ξ

theorem pair_transform (ξ : Point d) :
    (∫ p, pairWeight p * ph ξ (p.1+p.2) ∂pairLaw d) =
      ↑((2*π*(∑ i, ξ i ^ 2))*exp (-2*π*(∑ i, ξ i ^ 2))) := by
  let v (i : Fin d) (x : Point d) := score 1 i x * ph ξ x
  have hi (i : Fin d) : Integrable (v i) (scoreMeasure d 1) := by
    have hc : Continuous (v i) := by unfold v ph score dot; fun_prop
    refine ((score_memLp 1 i).integrable (by norm_num)).mono hc.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by simp [v, ph_norm]
  have he (p : Pair d) : pairWeight p * ph ξ (p.1+p.2) =
      ((-2 * π : ℝ) : ℂ)⁻¹ * ∑ i, v i p.1 * v i p.2 := by
    rw [pairWeight,ph_add,mul_assoc,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [pairLaw,integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).mul_prod (hi i))]
  simp_rw [integral_prod_mul,v,one_score]
  let r := ∑ i, ξ i ^ 2
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hh (i : Fin d) :
      ↑(2*π*ξ i) * Complex.I * ↑(exp (-π*r)) * (↑(2*π*ξ i) * Complex.I * ↑(exp (-π*r))) =
      ((-2 * π : ℝ) : ℂ) * ↑(2*π*exp (-2*π*r)) * ↑(ξ i ^ 2) := by
    rw [show -2*π*r = -π*r + -π*r by ring, exp_add]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  change ((-2 * π : ℝ) : ℂ)⁻¹ * (∑ i, ↑(2*π*ξ i) * Complex.I * ↑(exp (-π*r)) * (↑(2*π*ξ i) * Complex.I * ↑(exp (-π*r)))) = _
  simp_rw [hh]
  rw [← Finset.mul_sum,← Complex.ofReal_sum]
  change ((-2 * π : ℝ) : ℂ)⁻¹ * (((-2 * π : ℝ) : ℂ) * ↑(2*π*exp (-2*π*r)) * ↑r) =
    ↑((2*π*r)*exp (-2*π*r))
  push_cast
  field_simp

def scale (b t s : ℝ) := √((s+b)*t/(2*π))

def shift (b t : ℝ) (r : ℝ × Pair d) := scale b t r.1 • (r.2.1 + r.2.2)

def mixing (d : ℕ) := (volume.restrict (Ioi (0 : ℝ))).prod (pairLaw d)
instance (d : ℕ) : SFinite (mixing d) := by
  have i : SFinite (pairLaw d) := inferInstance
  have j : SFinite ((volume : Measure ℝ).restrict (Ioi 0)) := inferInstance
  exact @Measure.prod.instSFinite ℝ (Pair d) _ _ j _ _ i

def weight (a b : ℝ) (r : ℝ × Pair d) := (↑(coef a b r.1 / Gamma (1-a)) : ℂ) * pairWeight r.2

theorem shift_meas : Measurable (shift (d := d) b t) := by unfold shift scale; fun_prop

theorem weight_int (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) :
    Integrable (weight a b) (mixing d) := by
  have hc : Integrable (fun s => coef a b s / Gamma (1-a)) (volume.restrict (Ioi 0)) :=
    (coef_int ha ha' hb).div_const _
  exact hc.ofReal.mul_prod pair_int

theorem scaled_pair (ht : 0 < t) (hb : 0 < b) {s : ℝ} (hs : 0 < s) (ξ : Euclid d) :
    (∫ p, pairWeight p * ph (toPt d ξ) (shift b t (s,p)) ∂pairLaw d) =
      ↑((s+b) * heatEnergy t ξ * exp (-(s+b)*heatEnergy t ξ)) := by
  let c := scale b t s
  have he (p : Pair d) : ph (toPt d ξ) (shift b t (s,p)) = ph (c • toPt d ξ) (p.1+p.2) := by
    have H : dot (shift b t (s,p)) (toPt d ξ) = dot (p.1+p.2) (c • toPt d ξ) := by
      unfold dot
      refine Finset.sum_congr rfl fun i _ => ?_
      change c * ((p.1+p.2) i) * (ξ i) = (p.1+p.2) i * (c * ξ i)
      ring
    rw [ph,ph,H]
  simp_rw [he]
  rw [pair_transform]
  have H : 2*π * (∑ i, (c • toPt d ξ) i ^ 2) = (s+b) * heatEnergy t ξ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← mul_assoc, show c^2 = (s+b)*t/(2*π) from Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
    rw [heatEnergy, mul_assoc]
    rfl
  rw [neg_mul,neg_mul,H,neg_mul]

theorem representation (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) (hb : 0 < b) (ξ : Euclid d) :
    (∫ r, weight a b r * ph (toPt d ξ) (shift b t r) ∂mixing d) =
      ↑(heatEnergy t ξ ^ a * exp (-b * heatEnergy t ξ)) := by
  have hw := weight_int (d := d) ha ha' hb
  have hm : Measurable (fun r : ℝ × Pair d => ph (toPt d ξ) (shift b t r)) :=
    (show Continuous (ph (toPt d ξ)) by unfold ph dot; fun_prop).measurable.comp shift_meas
  have hi : Integrable (fun r => weight a b r * ph (toPt d ξ) (shift b t r)) (mixing d) := by
    exact hw.mono (hw.1.mul hm.aestronglyMeasurable) (Eventually.of_forall fun x => by
      simp only [norm_mul,ph_norm,mul_one,le_refl])
  rw [← gamma_identity ha ha' (by unfold heatEnergy; positivity : 0 ≤ heatEnergy t ξ) hb,
    ← integral_complex_ofReal, mixing, integral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [weight, mul_assoc, integral_const_mul, scaled_pair ht hb (show 0 < s from hs) ξ,
    Complex.ofReal_mul]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {w : Ω → ℂ} {z : Ω → Point d} {g : Euclid d → ℂ}

theorem integrable_mix (hw : Integrable w μ) (hz : Measurable z)
    (hc : Continuous g) (hi : Integrable g) :
    Integrable (fun x => ∫ y, w y * g (x - toEu d (z y)) ∂μ) := by
  let u := toEu d ∘ z
  have hu : Measurable u := (euMP d).measurable.comp hz
  let F (a : Euclid d × Ω) := w a.2 * g (a.1 - u a.2)
  have hm : AEStronglyMeasurable F (volume.prod μ) :=
    hw.1.comp_snd.mul ((hc.measurable.comp
      (measurable_fst.sub (hu.comp measurable_snd))).aestronglyMeasurable)
  suffices hh : Integrable F (volume.prod μ) from hh.integral_prod_left
  refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ (fun y => ?_), ?_⟩
  · have h := (measurePreserving_add_right volume (-(u y))).integrable_comp_of_integrable hi
    simpa only [Function.comp_def, sub_eq_add_neg, F] using h.const_mul (w y)
  · have h (y : Ω) : (∫ x, ‖F (x,y)‖) = ‖w y‖ * ∫ x, ‖g x‖ := by
      simp only [F, norm_mul, integral_const_mul, sub_eq_add_neg]
      rw [integral_add_right_eq_self (fun x => ‖g x‖)]
    simp_rw [h]
    exact hw.norm.mul_const _

def dualPhase (ξ x : Euclid d) := Complex.exp (↑(2 * π * ⟪ξ,x⟫) * Complex.I)
theorem phase_shift (ξ x : Euclid d) (y : Point d) :
    dualPhase ξ x * ph (toPt d ξ) y = dualPhase ξ (x - toEu d y) := by
  have hd : ⟪ξ,toEu d y⟫ = dot y (toPt d ξ) := by
    rw [PiLp.inner_apply,dot]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [dualPhase,dualPhase,ph,inner_sub_right,hd,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem inverse_mix (hw : Integrable w μ) (hz : Measurable z) (hg : Integrable g)
    {m : Euclid d → ℂ} (hm : ∀ ξ, (∫ y, w y * ph (toPt d ξ) (z y) ∂μ) = m ξ) :
    Integrable (m * g) ∧
    𝓕⁻ (m * g) = fun x => ∫ y, w y * 𝓕⁻ g (x - toEu d (z y)) ∂μ := by
  let H (p : Euclid d × Ω) := w p.2 * ph (toPt d p.1) (z p.2) * g p.1
  have hh : Integrable H (volume.prod μ) := by
    have hc : Continuous (fun p : Point d × Point d => ph p.1 p.2) := by
      unfold ph dot; fun_prop
    have hp := hc.measurable.comp (((ptMP d).measurable.comp measurable_fst).prodMk
      (hz.comp measurable_snd))
    refine (hg.mul_prod hw).mono ((hw.1.comp_snd.mul hp.aestronglyMeasurable).mul hg.1.comp_fst) ?_
    exact Eventually.of_forall fun p => by simp [H,ph_norm,mul_comm]
  have hH (ξ : Euclid d) : (∫ y, H (ξ,y) ∂μ) = (m*g) ξ := by
    simp only [H,integral_mul_const,hm,Pi.mul_apply]
  refine ⟨by simpa only [hH] using hh.integral_prod_left, ?_⟩
  funext x
  have hc : Continuous (fun ξ => dualPhase ξ x) := by unfold dualPhase; fun_prop
  have hi : Integrable (fun p => dualPhase p.1 x * H p) (volume.prod μ) := by
    refine hh.mono (hc.aestronglyMeasurable.comp_fst.mul hh.1) ?_
    exact ae_of_all _ fun p => by
      rw [norm_mul, show ‖dualPhase p.1 x‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  rw [Real.fourierInv_eq']
  change (∫ ξ, dualPhase ξ x * (m*g) ξ) = _
  simp_rw [← hH,← integral_const_mul]
  rw [integral_integral_swap (f := fun ξ y => dualPhase ξ x * H (ξ,y)) hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [Real.fourierInv_eq',← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  change dualPhase ξ x * (w y * ph (toPt d ξ) (z y) * g ξ) =
    w y * (dualPhase ξ (x - toEu d (z y)) * g ξ)
  rw [← phase_shift]
  ring

def multiplier (a b t : ℝ) (ξ : Euclid d) : ℂ :=
  ↑(heatEnergy t ξ ^ a * exp (-b * heatEnergy t ξ))

theorem frac_step (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) (hb : 0 < b)
    (hi : Integrable g) (hi' : Integrable (𝓕⁻ g)) :
    Integrable (multiplier a b t * g) ∧ Integrable (𝓕⁻ (multiplier a b t * g)) := by
  have hw := weight_int (d := d) ha ha' hb
  obtain ⟨hl,he⟩ := inverse_mix (m := multiplier a b t) hw
    (shift_meas (b := b) (t := t)) hi (representation ha ha' ht hb)
  refine ⟨hl,?_⟩
  rw [he]
  have hc : Continuous (𝓕⁻ g) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner.neg hi
  exact integrable_mix hw shift_meas hc hi'

theorem frac_pow (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) (hb : 0 < b)
    (hi : Integrable g) (hi' : Integrable (𝓕⁻ g)) (n : ℕ) :
    Integrable (multiplier a b t ^ n * g) ∧ Integrable (𝓕⁻ (multiplier a b t ^ n * g)) := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using And.intro hi hi'
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact frac_step ha ha' ht hb ih.1 ih.2

theorem multiplier_pow (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (multiplier (d := d) (a/n) (b/n) t)^n = multiplier a b t := by
  have h : (n : ℝ) ≠ 0 := by positivity
  funext ξ
  have hu : 0 ≤ heatEnergy t ξ := by unfold heatEnergy; positivity
  rw [Pi.pow_apply,multiplier,multiplier,← Complex.ofReal_pow,mul_pow,← Real.rpow_mul_natCast hu,
    div_mul_cancel₀ _ h,← Real.exp_nat_mul,show n*(-(b/n)*heatEnergy t ξ) = -b*heatEnergy t ξ by
      field_simp]

theorem fractional : Unconditional.FractionalRegularity := by
  intro d t a b ht ha hb f
  obtain ⟨n,hn⟩ := exists_nat_gt a
  have hn' : 0 < n := by exact_mod_cast ha.trans hn
  have hi : Integrable (𝓕 (f : Euclid d → ℂ)) :=
    (SchwartzMap.fourierTransformCLM ℂ f).integrable
  have hi' : Integrable (𝓕⁻ (𝓕 (f : Euclid d → ℂ))) := by
    rw [f.continuous.fourierInv_fourier_eq f.integrable hi]
    exact f.integrable
  have h := (frac_pow (by positivity : 0 < a/n) ((div_lt_one (by positivity)).mpr hn)
    ht (by positivity : 0 < b/n) hi hi' n).2
  rw [multiplier_pow ht hn'] at h
  exact h

end PilotLean.C

end
