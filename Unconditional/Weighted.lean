module

public import Unconditional.Sections

@[expose] public section

/-!
# Weighted Hölder step of Lemma 5.3

The measure on the projection can be arbitrary. The geometric inputs on the
half-length function are exactly the ones in the moment estimates of §5.
-/

namespace Unconditional
open Filter MeasureTheory Set

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

private theorem memLp_of_power {a : Z → ℝ} {p : ℝ} (hp : 0 < p)
    (hm : Measurable a) (hn : ∀ᵐ z ∂ν, 0 ≤ a z)
    (hi : Integrable (fun z => a z ^ p) ν) : MemLp a (ENNReal.ofReal p) ν := by
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  refine hi.congr ?_
  filter_upwards [hn] with z hz
  rw [Real.norm_of_nonneg hz]

/-- Weighted Hölder on the restricted measure. This only uses positivity
of the weight almost everywhere, not a uniform positive lower bound. -/
theorem weighted_holder {r : ℝ} (hr : 1 < r) {w f : Z → ℝ}
    (hw : Measurable w) (hw₀ : ∀ᵐ z ∂ν, 0 < w z)
    (hf : Measurable f) (hf₀ : ∀ z, 0 ≤ f z)
    (hi : Integrable (fun z => f z ^ r * w z) ν)
    (hj : Integrable (fun z => w z ^ (-(1 / (r - 1)))) ν) :
    (∫ z, f z ∂ν) ^ r ≤ (∫ z, w z ^ (-(1 / (r - 1))) ∂ν) ^ (r - 1) *
      (∫ z, f z ^ r * w z ∂ν) := by
  let q := r / (r - 1)
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hr₁ : 0 < r - 1 := sub_pos.mpr hr
  have hq : 0 < q := div_pos hr₀ hr₁
  have hconj : r.HolderConjugate q := .conjExponent hr
  let a := fun z => f z * w z ^ (1 / r)
  let b := fun z => w z ^ (-(1 / r))
  have ha : Measurable a := hf.mul (hw.pow measurable_const)
  have hb : Measurable b := hw.pow measurable_const
  have ha₀ : ∀ᵐ z ∂ν, 0 ≤ a z :=
    hw₀.mono fun z hz => mul_nonneg (hf₀ _) (Real.rpow_nonneg hz.le _)
  have hb₀ : ∀ᵐ z ∂ν, 0 ≤ b z :=
    hw₀.mono fun z hz => Real.rpow_nonneg hz.le _
  have hab : (fun z => a z * b z) =ᵐ[ν] f := by
    filter_upwards [hw₀] with z hz
    dsimp [a, b]
    rw [mul_assoc, ← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero, mul_one]
  have har : (fun z => a z ^ r) =ᵐ[ν] (fun z => f z ^ r * w z) := by
    filter_upwards [hw₀] with z hz
    dsimp [a]
    rw [Real.mul_rpow (hf₀ _) (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le,
      one_div_mul_cancel hr₀.ne', Real.rpow_one]
  have hbq : (fun z => b z ^ q) =ᵐ[ν] (fun z => w z ^ (-(1 / (r - 1)))) := by
    filter_upwards [hw₀] with z hz
    dsimp [b]
    rw [← Real.rpow_mul hz.le, show -(1 / r) * q = -(1 / (r - 1)) by
      dsimp [q]; field_simp]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj ha₀ hb₀
    (memLp_of_power hr₀ ha ha₀ (hi.congr har.symm))
    (memLp_of_power hq hb hb₀ (hj.congr hbq.symm))
  rw [integral_congr_ae hab, integral_congr_ae har, integral_congr_ae hbq] at h
  have h1 : 0 ≤ ∫ z, f z ^ r * w z ∂ν :=
    integral_nonneg_of_ae (hw₀.mono fun z hz => mul_nonneg (Real.rpow_nonneg (hf₀ z) _) hz.le)
  have h2 : 0 ≤ ∫ z, w z ^ (-(1 / (r - 1))) ∂ν :=
    integral_nonneg_of_ae (hw₀.mono fun _ hz => Real.rpow_nonneg hz.le _)
  have hh := Real.rpow_le_rpow (integral_nonneg hf₀) h hr₀.le
  rw [Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _),
    ← Real.rpow_mul h1, ← Real.rpow_mul h2, one_div_mul_cancel hr₀.ne', Real.rpow_one,
    show 1 / q * r = r - 1 by dsimp [q]; field_simp, mul_comm] at hh
  exact hh

variable [IsFiniteMeasure ν] {g : Z → ℝ}

/-- Explicit constant for the weighted estimate, with the dependence on the
endpoint separated. Here `M` bounds the projected volume. -/
noncomputable def sectionWeightFactor (M r h : ℝ) : ℝ :=
  if r = 2 then (2 * M + 4 * M ^ 2) * Real.log (2 / h)
  else (M + 4 * M ^ 2 * ((1 / (r - 1)) / (1 - 1 / (r - 1)))) ^ (r - 1)

/-- The inverse weight supplied by Hölder is integrable. The factor is
logarithmic for `r = 2` and independent of the cutoff for `r > 2`. -/
theorem inverse_weight_moment (hm : Measurable g) (hi : Integrable g ν)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂ν) = 1)
    (hl : SectionLogConcave (sectionTail ν g))
    {M r h : ℝ} (hM : ν.real univ ≤ M) (hr : 2 ≤ r) (hh : 0 < h) (hh' : h ≤ 1) :
    IntegrableOn (fun z => min (g z) 1 ^ (-(1 / (r - 1)))) {z | h ≤ g z} ν ∧
    (∫ z in {z | h ≤ g z}, min (g z) 1 ^ (-(1 / (r - 1))) ∂ν) ^ (r - 1) ≤
      sectionWeightFactor M r h := by
  have hM₀ := measureReal_nonneg.trans hM
  have hM₂ := pow_le_pow_left₀ measureReal_nonneg hM 2
  rcases hr.eq_or_lt with he | hr'
  · subst r
    obtain ⟨hI, hbound⟩ := short_sections_log_moment hm hi hn hu hl hh hh'
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hh₂ := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at hh₂
      linarith
    have hl₀ : 0 ≤ Real.log (1 / h) :=
      Real.log_nonneg ((one_le_div hh).mpr hh')
    have hlog' : Real.log (2 / h) = Real.log 2 + Real.log (1 / h) := by
      rw [Real.log_div (by norm_num) hh.ne', Real.log_div one_ne_zero hh.ne', Real.log_one]
      ring
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_neg_one,
      Real.rpow_one, sectionWeightFactor, ite_true]
    refine ⟨hI, hbound.trans ?_⟩
    rw [hlog']
    linarith only [hM, mul_le_mul_of_nonneg_right hlog hM₀,
      mul_nonneg hM₀ hl₀,
      mul_nonneg (sq_nonneg M) (show 0 ≤ Real.log 2 by linarith),
      mul_le_mul_of_nonneg_right hM₂ hl₀]
  · have hb : 0 < 1 / (r - 1) := one_div_pos.mpr (by linarith)
    have hb' : 1 / (r - 1) < 1 := (div_lt_one (by linarith : 0 < r - 1)).mpr (by linarith)
    obtain ⟨hI, hbound⟩ := short_sections_moment hm hi hn hu hl hb.le hb'
    have hnn : ∀ z, 0 ≤ min (g z) 1 ^ (-(1 / (r - 1))) :=
      fun z => Real.rpow_nonneg (le_min (hn z) zero_le_one) _
    refine ⟨hI.integrableOn, ?_⟩
    rw [sectionWeightFactor, ite_eq_right hr'.ne']
    refine Real.rpow_le_rpow (integral_nonneg hnn) ?_ (by linarith)
    refine (setIntegral_le_integral hI (Eventually.of_forall hnn)).trans (hbound.trans ?_)
    exact add_le_add hM (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM₂ (by norm_num))
      (div_nonneg hb.le (sub_nonneg.mpr hb'.le)))

/-- Weighted inequality of Lemma 5.3 for each of the two signs.
Apply with `f z = ‖f₀ (x - z + ε • g z • eᵢ)‖` after identifying the projection
with its coordinate hyperplane. -/
theorem long_section_holder (hm : Measurable g) (hi : Integrable g ν)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂ν) = 1)
    (hl : SectionLogConcave (sectionTail ν g))
    {M r h : ℝ} (hM : ν.real univ ≤ M) (hr : 2 ≤ r) (hh : 0 < h) (hh' : h ≤ 1)
    {f : Z → ℝ} (hf : Measurable f) (hf₀ : ∀ z, 0 ≤ f z)
    (hi' : IntegrableOn (fun z => f z ^ r * min (g z) 1) {z | h ≤ g z} ν) :
    (∫ z in {z | h ≤ g z}, f z ∂ν) ^ r ≤ sectionWeightFactor M r h *
      (∫ z in {z | h ≤ g z}, f z ^ r * min (g z) 1 ∂ν) := by
  obtain ⟨hj, hbound⟩ := inverse_weight_moment hm hi hn hu hl hM hr hh hh'
  have hw : ∀ᵐ z ∂ν.restrict {z | h ≤ g z}, 0 < min (g z) 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const hm)] with z hz
    exact lt_min (hh.trans_le hz) zero_lt_one
  have he := weighted_holder (by linarith : 1 < r) (hm.min measurable_const) hw hf hf₀ hi' hj
  exact he.trans (mul_le_mul_of_nonneg_right hbound (integral_nonneg fun z =>
    mul_nonneg (Real.rpow_nonneg (hf₀ z) _) (le_min (hn z) zero_le_one)))


/-- The signed endpoint measure evaluated on the upper and lower traces
`fPlus` and `fMinus`. Each trace is a function of the projected coordinate. -/
theorem signed_section_holder (hm : Measurable g) (hi : Integrable g ν)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂ν) = 1)
    (hl : SectionLogConcave (sectionTail ν g))
    {M r h : ℝ} (hM : ν.real univ ≤ M) (hr : 2 ≤ r) (hh : 0 < h) (hh' : h ≤ 1)
    {fPlus fMinus : Z → ℂ} (hPlus : Measurable fPlus) (hMinus : Measurable fMinus)
    (hiPlus : IntegrableOn (fun z => ‖fPlus z‖ ^ r * min (g z) 1) {z | h ≤ g z} ν)
    (hiMinus : IntegrableOn (fun z => ‖fMinus z‖ ^ r * min (g z) 1) {z | h ≤ g z} ν) :
    ‖(∫ z in {z | h ≤ g z}, fPlus z ∂ν) - (∫ z in {z | h ≤ g z}, fMinus z ∂ν)‖ ^ r ≤
      2 ^ r * sectionWeightFactor M r h *
        ((∫ z in {z | h ≤ g z}, ‖fPlus z‖ ^ r * min (g z) 1 ∂ν) +
         (∫ z in {z | h ≤ g z}, ‖fMinus z‖ ^ r * min (g z) 1 ∂ν)) := by
  let μ := ν.restrict {z | h ≤ g z}
  let A := ∫ z, ‖fPlus z‖ ∂μ
  let B := ∫ z, ‖fMinus z‖ ∂μ
  have ha : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have h₁ := long_section_holder hm hi hn hu hl hM hr hh hh' hPlus.norm
    (fun z => norm_nonneg _) hiPlus
  have h₂ := long_section_holder hm hi hn hu hl hM hr hh hh' hMinus.norm
    (fun z => norm_nonneg _) hiMinus
  have hsum : ‖(∫ z, fPlus z ∂μ) - (∫ z, fMinus z ∂μ)‖ ≤ 2 * max A B := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_integral_le_integral_norm fPlus)
      (norm_integral_le_integral_norm fMinus)).trans ?_)
    rw [two_mul]
    exact add_le_add (le_max_left A B) (le_max_right A B)
  have hmax : max A B ^ r ≤ A ^ r + B ^ r := by
    rcases le_total A B with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  have hd := Real.rpow_le_rpow (norm_nonneg _) hsum (show 0 ≤ r by linarith)
  rw [Real.mul_rpow zero_le_two (ha.trans (le_max_left A B))] at hd
  refine hd.trans ?_
  rw [mul_assoc, mul_add (sectionWeightFactor M r h)]
  exact mul_le_mul_of_nonneg_left (hmax.trans (add_le_add h₁ h₂)) (Real.rpow_nonneg zero_le_two _)

end Unconditional
