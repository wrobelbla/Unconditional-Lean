module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter

noncomputable section
namespace Unconditional

/-- Multiplicative form of log-concavity on the nonnegative ray.
No logarithm is taken at a zero of the section profile. -/
def SectionLogConcave (p : ℝ → ℝ) : Prop :=
  ∀ x y a b : ℝ, 0 ≤ x → 0 ≤ y → 0 < a → 0 < b → a + b = 1 →
    p x ^ a * p y ^ b ≤ p (a*x + b*y)

/-- For a log-concave profile the residual tail, normalized at a point h,
is bounded by the initial tail normalized at zero. The undivided version
also holds if the section at h is empty. -/
theorem section_tail_mul {p : ℝ → ℝ} (hn : ∀ s, 0 ≤ p s)
    (hl : SectionLogConcave p) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    p 0 * p (s + h) ≤ p s * p h := by
  let a := h / (s + h)
  let b := s / (s + h)
  have hsh : 0 < s + h := by positivity
  have ha : 0 < a := div_pos hh hsh
  have hb : 0 < b := div_pos hs hsh
  have hsum : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, add_comm h s, div_self hsh.ne']
  have h₁ := hl 0 (s+h) a b le_rfl hsh.le ha hb hsum
  have h₂ := hl 0 (s+h) b a le_rfl hsh.le hb ha ((add_comm b a).trans hsum)
  have heq₁ : b * (s + h) = s := div_mul_cancel₀ _ hsh.ne'
  have heq₂ : a * (s + h) = h := div_mul_cancel₀ _ hsh.ne'
  rw [mul_zero, zero_add, heq₁] at h₁
  rw [mul_zero, zero_add, heq₂] at h₂
  calc
    p 0 * p (s + h) = (p 0 ^ a * p (s+h) ^ b) * (p 0 ^ b * p (s+h) ^ a) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (hn 0) ha.le hb.le,
        ← Real.rpow_add_of_nonneg (hn _) hb.le ha.le, add_comm b a, hsum,
        Real.rpow_one, Real.rpow_one]
    _ ≤ p s * p h := mul_le_mul h₁ h₂
      (mul_nonneg (Real.rpow_nonneg (hn _) _) (Real.rpow_nonneg (hn _) _)) (hn _)

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {g : Z → ℝ}

/-- The unnormalized superlevel volume of the half-length of a section. -/
def sectionTail (μ : Measure Z) (g : Z → ℝ) (s : ℝ) : ℝ :=
  μ.real {z | s ≤ g z}

/-- Lemma 5.2, projected estimate, with constant 2. The measure μ is
Lebesgue measure restricted to the coordinate projection. The geometric
input is log-concavity of the volumes of the superlevel sets, furnished
by Brunn–Minkowski in the paper. We use the integrated residual tail
instead of splitting into cases according to the value at h. -/
theorem short_sections (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂μ) = 1)
    (hl : SectionLogConcave (sectionTail μ g)) {h : ℝ} (hh : 0 < h) :
    μ.real {z | g z < h} ≤ 2 * (μ.real univ)^2 * h := by
  let p := sectionTail μ g
  have hp0 : p 0 = μ.real univ := by
    simp [p, sectionTail, hn]
  have hp : ∀ s, 0 ≤ p s := fun _ => measureReal_nonneg
  have hpint : (∫ s in Ioi 0, p s) = 1/2 := by
    change (∫ s in Ioi (0 : ℝ), μ.real {z | s ≤ g z}) = 1/2
    rw [← hi.integral_eq_integral_meas_le (Eventually.of_forall hn)]
    linarith
  have hpi : IntegrableOn p (Ioi 0) := by
    by_contra hf
    have hz : (∫ s in Ioi 0, p s) = 0 := integral_undef hf
    linarith
  have hshift : (∫ z, max (g z - h) 0 ∂μ) = ∫ s in Ioi 0, p (s + h) := by
    have hpos : Integrable (fun z => max (g z - h) 0) μ :=
      (hi.sub (integrable_const h)).pos_part
    rw [hpos.integral_eq_integral_meas_le (Eventually.of_forall (fun _ => le_max_right _ _))]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro s hs
    have hs' : 0 < s := hs
    change μ.real {z | s ≤ max (g z - h) 0} = μ.real {z | s + h ≤ g z}
    simp only [le_max_iff, not_le.mpr hs', or_false, le_sub_iff_add_le]
  have hb : 1/2 - μ.real univ * h ≤ ∫ s in Ioi 0, p (s + h) := by
    rw [← hshift]
    have hpos : Integrable (fun z => max (g z - h) 0) μ :=
      (hi.sub (integrable_const h)).pos_part
    calc
      _ = ∫ z, g z - h ∂μ := by
        rw [integral_sub hi (integrable_const h), integral_const, smul_eq_mul]
        linarith
      _ ≤ _ := integral_mono (hi.sub (integrable_const h)) hpos (fun _ => le_max_left _ _)
  have hc : p 0 * (∫ s in Ioi 0, p (s+h)) ≤ p h * (1/2) := by
    rw [← hpint, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => mul_nonneg (hp _) (hp _)))
      (Integrable.const_mul hpi (p h)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (section_tail_mul hp hl hs hh).trans_eq (mul_comm _ _)
  have hd := (mul_le_mul_of_nonneg_left hb (hp 0)).trans hc
  rw [hp0] at hd
  have heq : {z | g z < h} = {z | h ≤ g z}ᶜ := by ext; simp
  rw [heq, measureReal_compl (measurableSet_le measurable_const hm)]
  change μ.real univ - p h ≤ _
  linarith

/-- Lemma 5.2, volume of the short sections, in the coordinates
obtained by Fubini, with constant 4. -/
theorem short_sections_volume (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂μ) = 1)
    (hl : SectionLogConcave (sectionTail μ g)) {h : ℝ} (hh : 0 < h) :
    (∫ z in {z | g z < h}, 2 * g z ∂μ) ≤ 4 * (μ.real univ)^2 * h^2 := by
  calc
    _ ≤ ∫ _z in {z | g z < h}, 2 * h ∂μ := by
      refine setIntegral_mono_on (hi.const_mul 2).integrableOn
        (integrable_const _).integrableOn (measurableSet_lt hm measurable_const) ?_
      exact fun _ hz => mul_le_mul_of_nonneg_left (le_of_lt hz) (by norm_num)
    _ = μ.real {z | g z < h} * (2 * h) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (2 * (μ.real univ)^2 * h) * (2 * h) :=
      mul_le_mul_of_nonneg_right (short_sections hm hi hn hu hl hh) (by positivity)
    _ = _ := by ring

private theorem integral_of_tail_bound {f : Z → ℝ} (hf : Measurable f)
    (hn : ∀ z, 0 ≤ f z) {B : ℝ → ℝ} (hb : IntegrableOn B (Ioi 1))
    (h : ∀ s : ℝ, 1 < s → μ.real {z | s ≤ f z} ≤ B s) :
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ μ.real univ + ∫ s in Ioi 1, B s := by
  let A := sectionTail μ f
  have ha : ∀ s, 0 ≤ A s := fun _ => measureReal_nonneg
  have hm : Measurable A := by
    refine Antitone.measurable ?_
    intro x y hxy
    exact measureReal_mono (fun _ hz => hxy.trans hz)
  have hc : IntegrableOn (fun _ : ℝ => μ.real univ) (Ioc 0 1) :=
    (integrableOn_const_iff (by finiteness)).mpr (Or.inr (by simp [Real.volume_Ioc]))

  have he : ∀ s, A s ≤ μ.real univ := fun _ => measureReal_mono (subset_univ _)
  have hl : IntegrableOn A (Ioc 0 1) := by
    refine Integrable.mono' hc hm.aestronglyMeasurable (Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (ha s)]
    exact he s
  have hr : IntegrableOn A (Ioi 1) := by
    refine Integrable.mono' hb hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (ha s)]
    exact h s hs
  have hai : IntegrableOn A (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    exact ⟨hl, hr⟩
  have hnn : 0 ≤ᵐ[μ] f := Eventually.of_forall hn
  have hfi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    rw [lintegral_eq_lintegral_meas_le μ hnn hf.aemeasurable]
    have hlin := Integrable.lintegral_lt_top hai
    simpa only [A, sectionTail, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using hlin
  refine ⟨hfi, ?_⟩
  rw [hfi.integral_eq_integral_meas_le hnn]
  change (∫ s in Ioi 0, A s) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hl hr]
  refine add_le_add ?_ (setIntegral_mono_on hr hb measurableSet_Ioi h)
  calc
    _ ≤ ∫ _s in Ioc (0 : ℝ) 1, μ.real univ :=
      setIntegral_mono_on hl hc measurableSet_Ioc (fun s _ => he s)
    _ = _ := by simp [Real.volume_real_Ioc]

/-- Lemma 5.2, subcritical moment, including integrability.
Here μ is restricted to the projection, so its total mass is the
(d−1)-dimensional volume of the central section. -/
theorem short_sections_moment (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂μ) = 1)
    (hl : SectionLogConcave (sectionTail μ g)) {β : ℝ} (hb : 0 ≤ β) (hb' : β < 1) :
    Integrable (fun z => min (g z) 1 ^ (-β)) μ ∧
    (∫ z, min (g z) 1 ^ (-β) ∂μ) ≤ μ.real univ + 4 * (μ.real univ)^2 * (β / (1 - β)) := by
  rcases hb.eq_or_lt with he | hβ
  · subst β
    simp
  have hw : -β⁻¹ < -1 := neg_lt_neg ((one_lt_inv₀ hβ).mpr hb')
  let B := fun s : ℝ => (4 * (μ.real univ)^2) * s ^ (-β⁻¹)
  have hbi : IntegrableOn B (Ioi 1) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hw zero_lt_one) _
  let f := fun z => min (g z) 1 ^ (-β)
  have hf : Measurable f := (hm.min measurable_const).pow measurable_const
  have hfn : ∀ z, 0 ≤ f z :=
    fun z => Real.rpow_nonneg (le_min (hn _) zero_le_one) _
  have estimate : ∀ s : ℝ, 1 < s → μ.real {z | s ≤ f z} ≤ B s := by
    intro s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hv : 0 < s ^ (-β⁻¹) := Real.rpow_pos_of_pos hs0 _
    have hsub : {z | s ≤ f z} ⊆ {z | g z < 2 * s ^ (-β⁻¹)} := by
      intro z hz
      have hzg : g z < 1 := by
        by_contra! hge
        have hsz : s ≤ min (g z) 1 ^ (-β) := hz
        rw [min_eq_right hge, Real.one_rpow] at hsz
        exact not_le.mpr hs hsz
      have hzs : s ≤ g z ^ (-β) := by simpa [f, min_eq_left hzg.le] using hz
      have hpow := Real.rpow_le_rpow_of_nonpos hs0 hzs (neg_nonpos.mpr (inv_nonneg.mpr hb))
      rw [← Real.rpow_mul (hn z), neg_mul_neg, mul_inv_cancel₀ hβ.ne', Real.rpow_one] at hpow
      change g z < 2 * s ^ (-β⁻¹)
      linarith
    calc
      _ ≤ μ.real {z | g z < 2 * s ^ (-β⁻¹)} := measureReal_mono hsub
      _ ≤ _ := (short_sections hm hi hn hu hl (show 0 < 2 * s ^ (-β⁻¹) by positivity)).trans_eq
        (by dsimp [B]; ring)
  obtain ⟨hfi, hbound⟩ := integral_of_tail_bound hf hfn hbi estimate
  refine ⟨hfi, hbound.trans_eq ?_⟩
  dsimp [B]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hw zero_lt_one, Real.one_rpow]
  have hden : 1 - β ≠ 0 := by linarith
  have hd : -β⁻¹ + 1 ≠ 0 := by linarith
  congr 2
  apply (div_eq_div_iff hd hden).mpr
  field_simp
  ring

/-- Lemma 5.2, critical truncated moment. The explicit estimate is
M + 4 M² log(1/h), with M the projected volume. -/
theorem short_sections_log_moment (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂μ) = 1)
    (hl : SectionLogConcave (sectionTail μ g)) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    IntegrableOn (fun z => (min (g z) 1)⁻¹) {z | h ≤ g z} μ ∧
    (∫ z in {z | h ≤ g z}, (min (g z) 1)⁻¹ ∂μ) ≤
      μ.real univ + 4 * (μ.real univ)^2 * Real.log (1/h) := by
  let f := {z | h ≤ g z}.indicator (fun z => (min (g z) 1)⁻¹)
  have he : MeasurableSet {z | h ≤ g z} := measurableSet_le measurable_const hm
  have hf : Measurable f := (hm.min measurable_const).inv.indicator he
  have hn' : ∀ z, 0 ≤ f z :=
    Set.indicator_nonneg (fun z _ => inv_nonneg.mpr (le_min (hn z) zero_le_one))
  have hh1 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh'
  let B := (Ioc 1 h⁻¹).indicator (fun s => 4 * (μ.real univ)^2 * s⁻¹)

  have hbi : IntegrableOn B (Ioi 1) := by
    refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioc).mpr ?_)
    have hcont : ContinuousOn (fun s : ℝ => s⁻¹) (Icc 1 h⁻¹) :=
      continuousOn_id.inv₀ (fun _ hs => ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))
    have hi' : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc 1 h⁻¹) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact Integrable.const_mul hi' _
  have estimate : ∀ s : ℝ, 1 < s → μ.real {z | s ≤ f z} ≤ B s := by
    intro s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hv : 0 < s⁻¹ := inv_pos.mpr hs0
    have hsub : ∀ z, s ≤ f z → h ≤ g z ∧ g z ≤ s⁻¹ := by
      intro z hz
      have hzg : h ≤ g z := by
        by_contra hzh
        have hnz : z ∉ {z | h ≤ g z} := hzh
        rw [show f z = 0 from Set.indicator_of_notMem hnz _] at hz
        exact not_le.mpr hs0 hz
      have hzs : s ≤ (min (g z) 1)⁻¹ := by simpa [f, hzg] using hz
      have hzg' : g z < 1 := by
        refine lt_of_not_ge (fun hge => ?_)
        rw [min_eq_right hge, inv_one] at hzs
        exact not_le.mpr hs hzs
      rw [min_eq_left hzg'.le] at hzs
      refine ⟨hzg, ?_⟩
      simpa only [inv_inv, one_div] using one_div_le_one_div_of_le hs0 hzs
    by_cases hsh : s ≤ h⁻¹
    · have hss : s ∈ Ioc 1 h⁻¹ := ⟨hs,hsh⟩
      calc
        _ ≤ μ.real {z | g z < 2 * s⁻¹} := by
          refine measureReal_mono (fun z hz => ?_)
          change g z < 2 * s⁻¹
          linarith [(hsub z hz).2]
        _ ≤ _ := (short_sections hm hi hn hu hl (show 0 < 2 * s⁻¹ by positivity)).trans_eq
          (by dsimp [B]; rw [Set.indicator_of_mem hss]; ring)
    · have hempty : {z | s ≤ f z} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro z hz
        have hzh := (hsub z hz).1.trans (hsub z hz).2
        apply hsh
        simpa only [inv_inv, one_div] using one_div_le_one_div_of_le hh hzh
      have hss : s ∉ Ioc 1 h⁻¹ := fun hx => hsh hx.2
      simp [hempty, B, Set.indicator_of_notMem hss]
  obtain ⟨hfi, hbound⟩ := integral_of_tail_bound hf hn' hbi estimate
  refine ⟨(integrable_indicator_iff he).mp hfi, ?_⟩
  rw [← integral_indicator he]
  refine hbound.trans_eq ?_
  have hne : (0 : ℝ) ∉ uIcc 1 h⁻¹ := by
    rw [uIcc_of_le hh1]
    simp
  dsimp [B]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    integral_const_mul, ← intervalIntegral.integral_of_le hh1, integral_inv hne,
    div_one, one_div]

/-- The bulk estimate in product coordinates, with no change of
variables assumed. The inclusion into the rectangle of height 2h
suffices even if some sections are singletons. -/
theorem short_sections_product (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂μ) = 1)
    (hl : SectionLogConcave (sectionTail μ g)) {h : ℝ} (hh : 0 < h) :
    (μ.prod volume).real {x : Z × ℝ | |x.2| ≤ g x.1 ∧ g x.1 < h} ≤
      4 * (μ.real univ)^2 * h^2 := by
  calc
    _ ≤ (μ.prod volume).real ({z | g z < h} ×ˢ Icc (-h) h) := by
      refine measureReal_mono (fun x hx => ⟨hx.2, abs_le.mp (hx.1.trans hx.2.le)⟩) ?_
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top μ _) (measure_Icc_lt_top.ne)
    _ = μ.real {z | g z < h} * (2 * h) := by
      rw [measureReal_prod_prod, Real.volume_real_Icc, max_eq_left (by linarith)]
      ring
    _ ≤ (2 * (μ.real univ)^2 * h) * (2 * h) :=
      mul_le_mul_of_nonneg_right (short_sections hm hi hn hu hl hh) (by positivity)
    _ = _ := by ring

/-- Geometric input to Lemma 5.2. The hypothesis hBM is the multiplicative
Brunn–Minkowski bound on convex subsets of the projection D. Taking μ
to be the measure already restricted to D avoids a dimension convention
for ambient hyperplanes. -/
theorem section_logConcave_of_BM [AddCommMonoid Z] [Module ℝ Z]
    {D : Set Z} (hd : ∀ᵐ z ∂μ, z ∈ D) (hc : ConcaveOn ℝ D g)
    (hBM : ∀ A B : Set Z, A ⊆ D → B ⊆ D → Convex ℝ A → Convex ℝ B →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      μ.real A ^ a * μ.real B ^ b ≤
        μ.real {z | ∃ x ∈ A, ∃ y ∈ B, z = a • x + b • y}) :
    SectionLogConcave (sectionTail μ g) := by
  let L := fun s : ℝ => {z ∈ D | s ≤ g z}
  have eq : ∀ s, sectionTail μ g s = μ.real (L s) := by
    intro s
    unfold sectionTail Measure.real
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hd] with z hz
    change (s ≤ g z) ↔ (z ∈ D ∧ s ≤ g z)
    simp [hz]
  intro s t a b _ _ ha hb hab
  rw [eq s, eq t]
  refine (hBM (L s) (L t) (fun _ hx => hx.1) (fun _ hy => hy.1)
    (hc.convex_ge s) (hc.convex_ge t) a b ha hb hab).trans ?_
  unfold sectionTail
  refine measureReal_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le)
    (mul_le_mul_of_nonneg_left hy.2 hb.le)).trans (hc.2 hx.1 hy.1 ha.le hb.le hab)

/-- In particular, totalization of inverse powers at zero does not
affect the statement of the inverse-moment estimates. -/
theorem section_pos_ae (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂μ) = 1)
    (hl : SectionLogConcave (sectionTail μ g)) : ∀ᵐ z ∂μ, 0 < g z := by
  let S := {z | ¬ 0 < g z}
  let K := 2 * (μ.real univ)^2
  rw [ae_iff]
  change μ S = 0
  apply (measureReal_eq_zero_iff (measure_ne_top μ S)).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! hpos
  have hk : 0 < K + 1 := by unfold K; positivity
  let h := μ.real S / (K + 1)
  have hh : 0 < h := div_pos hpos hk
  have heq : (K + 1) * h = μ.real S := mul_div_cancel₀ _ hk.ne'
  have hsub : S ⊆ {z | g z < h} := fun _ hz => lt_of_le_of_lt (not_lt.mp hz) hh
  have hle : μ.real S ≤ K * h := (measureReal_mono hsub).trans (short_sections hm hi hn hu hl hh)
  linarith

end Unconditional
end
