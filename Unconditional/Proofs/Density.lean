module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Unconditional.Paper
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section
/-! Full-dimensional unconditional laws. -/
namespace PilotLean.B.Density
open MeasureTheory Filter Unconditional Set Metric
open scoped ENNReal Topology

variable {d : ℕ} (L : Law d) {x y : Point d} {r : ℝ}

theorem symm_ball (e : Fin d → Bool) (x : Point d) (r : ℝ) :
    L.μ (closedBall (reflect e x) r) = L.μ (closedBall x r) := by
  have he : reflect e '' closedBall x r = closedBall (reflect e x) r := by
    rw [Set.image_eq_preimage_of_inverse (f := reflect e) (g := reflect e)
      (reflect_twice e) (reflect_twice e)]
    ext y
    by_cases hr : 0 ≤ r
    · simp only [Set.mem_preimage,mem_closedBall,dist_pi_le_iff hr]
      refine forall_congr' fun j => ?_
      cases h : e j <;> simp [reflect,h,Real.dist_eq]
      rw [show -y j - x j = -(y j + x j) by ring,abs_neg]
    · simp [closedBall_eq_empty.mpr (not_le.mp hr)]
  rw [← he,L.signs _ _ measurableSet_closedBall]

def w (r : ℝ) (x : Point d) := L.μ.real (closedBall x r) / volume.real (closedBall (0 : Point d) r)

theorem w_nonneg (r : ℝ) (x : Point d) : 0 ≤ w L r x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem ball_lc (hr : 0 < r) (x y : Point d) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = 1) :
    L.μ (closedBall x r) ^ a * L.μ (closedBall y r) ^ b ≤
    L.μ (closedBall (a • x + b • y) r) := by
  have h := L.logConcave _ _ (isCompact_closedBall x r) (nonempty_closedBall.mpr hr.le)
    (isCompact_closedBall y r) (nonempty_closedBall.mpr hr.le) b hb (by linarith)
  rw [show 1-b=a by linarith] at h
  refine h.trans (measure_mono ?_)
  rintro _ ⟨u,hu,v,hv,rfl⟩
  apply mem_closedBall.mpr
  refine (dist_add_add_le _ _ _ _).trans ?_
  rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) ha.le)
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hv) hb.le)).trans_eq (by rw [← add_mul,he,one_mul])

def LC (f : Point d → ℝ) : Prop :=
  ∀ x y, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    f x ^ a * f y ^ b ≤ f (a • x + b • y)

theorem w_lc (hr : 0 < r) : LC (w L r) := by
  intro x y a b ha hb he
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (ball_lc L hr x y ha hb he)
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow] at h
  unfold w
  rw [Real.div_rpow measureReal_nonneg measureReal_nonneg,
    Real.div_rpow measureReal_nonneg measureReal_nonneg,div_mul_div_comm,
    ← Real.rpow_add_of_nonneg measureReal_nonneg ha.le hb.le,he,Real.rpow_one]
  exact div_le_div_of_nonneg_right h measureReal_nonneg

theorem level_convex {f : Point d → ℝ} (hf : LC f) {c : ℝ} (hc : 0 < c) :
    Convex ℝ {x | c ≤ f x} := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb he
  change c ≤ f _
  change c ≤ f x at hx
  change c ≤ f y at hy
  calc
    _ = c^a * c^b := by rw [← Real.rpow_add hc,he,Real.rpow_one]
    _ ≤ f x ^ a * f y ^ b := mul_le_mul (Real.rpow_le_rpow hc.le hx ha.le)
      (Real.rpow_le_rpow hc.le hy hb.le) (Real.rpow_nonneg hc.le _)
      (Real.rpow_nonneg (hc.le.trans hx) _)
    _ ≤ _ := hf x y a b ha hb he

theorem solid {S : Set (Point d)} (hc : Convex ℝ S) (hs : ∀ e z, z ∈ S → reflect e z ∈ S)
    (hx : x ∈ S) (hxy : ∀ i, |y i| ≤ |x i|) : y ∈ S := by
  have hh (s : Finset (Fin d)) : (fun i => if i ∈ s then y i else x i) ∈ S := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert j s hj ih =>
      let z := fun i => if i ∈ s then y i else x i
      have hz : z ∈ S := ih
      have hj' : z j = x j := by simp [z,hj]
      let e := fun i => decide (i = j)
      have hd : Function.update z j (-(z j)) = reflect e z := by
        funext i
        by_cases hi : i = j <;> simp [reflect,e,hi]
      let T := {t : ℝ | Function.update z j t ∈ S}
      have ht : Convex ℝ T := by
        intro a ha b hb u v hu hv he
        change Function.update z j (u • a + v • b) ∈ S
        have h := Body.update_combination j z z u v a b
        rw [← add_smul,he,one_smul] at h
        rw [h]
        exact hc ha hb hu hv he
      have hz1 : z j ∈ T := by simp [T,hz]
      have hz2 : -z j ∈ T := by
        change Function.update z j (-(z j)) ∈ S
        rw [hd]; exact hs e z hz
      have hu : y j ∈ T := by
        have H := abs_le.mp (show |y j| ≤ |z j| by rw [hj']; exact hxy j)
        rcases le_total 0 (z j) with hh|hh
        · rw [abs_of_nonneg hh] at H
          exact ht.ordConnected.out hz2 hz1 H
        · rw [abs_of_nonpos hh,neg_neg] at H
          exact ht.ordConnected.out hz1 hz2 H
      have he : (fun i => if i ∈ insert j s then y i else x i) = Function.update z j (y j) := by
        funext i
        by_cases hi : i = j <;> simp [hi,z]
      rw [he]
      exact hu
  simpa using hh Finset.univ

theorem w_mono (hr : 0 < r) (hxy : ∀ i, |y i| ≤ |x i|) : w L r x ≤ w L r y := by
  rcases (w_nonneg L r x).eq_or_lt with he|hx
  · rw [← he]; exact w_nonneg _ _ _
  apply solid (S := {z | w L r x ≤ w L r z}) (level_convex (w_lc L hr) hx) _ (show w L r x ≤ w L r x from le_rfl) hxy
  intro e z hz
  change w L r x ≤ w L r (reflect e z)
  unfold w
  simp only [measureReal_def,symm_ball]
  exact hz

theorem support_iff (z : Point d) :
    z ∈ L.μ.support ↔ ∀ r : ℝ, 0 < r → 0 < L.μ (closedBall z r) := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · exact fun h r hr => h _ (closedBall_mem_nhds _ hr)
  intro h U hU
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  exact (h r hr).trans_le (measure_mono hsub)

theorem support_abs (hx : x ∈ L.μ.support) : (fun i => |x i|) ∈ L.μ.support := by
  let e := fun i => decide (x i < 0)
  have he : (fun i => |x i|) = reflect e x := by
    funext i
    by_cases h : x i < 0
    · simp [e,reflect,h,abs_of_neg h]
    · simp [e,reflect,h,abs_of_nonneg (not_lt.mp h)]
  rw [he,support_iff]
  intro r hr
  rw [symm_ball]
  exact (support_iff L x).mp hx r hr

theorem support_mid (hx : x ∈ L.μ.support) (hy : y ∈ L.μ.support) :
    ((1/2:ℝ) • x + (1/2:ℝ) • y) ∈ L.μ.support := by
  apply (support_iff L _).mpr
  intro r hr
  have hx' := (support_iff L x).mp hx r hr
  have hy' := (support_iff L y).mp hy r hr
  refine lt_of_lt_of_le ?_ (ball_lc L hr x y (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.rpow_pos_of_nonneg hx' (by norm_num)).ne'
     (ENNReal.rpow_pos_of_nonneg hy' (by norm_num)).ne')

theorem positive_point (hf : FullDimension L) :
    ∃ z ∈ L.μ.support, ∀ i, 0 < z i := by
  have h (i : Fin d) : ∃ z ∈ L.μ.support, z i ≠ 0 := by
    by_contra! h
    let a : Point d := fun j => if j = i then 1 else 0
    have hh : ∀ᵐ z ∂L.μ, dot z a = 0 := by
      filter_upwards [Measure.support_mem_ae (μ := L.μ)] with z hz
      simp [dot, a, h z hz]
    have he := congrFun (hf a 0 hh) i
    simp [a] at he
  have H (s : Finset (Fin d)) : ∃ z ∈ L.μ.support, (∀ i, 0 ≤ z i) ∧ ∀ i ∈ s, 0 < z i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨z,hz⟩ := Measure.nonempty_support (μ := L.μ) (by exact NeZero.ne _)
      exact ⟨_,support_abs L hz,fun _ => abs_nonneg _,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨x,hx,hx',hx''⟩ := ih
      obtain ⟨y,hy,hy'⟩ := h j
      refine ⟨_,support_mid L hx (support_abs L hy),?_,?_⟩
      · intro i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        have := hx' i
        positivity
      · intro i hi
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rcases Finset.mem_insert.mp hi with rfl|hs
        · have := hx' i
          have := abs_pos.mpr hy'
          positivity
        · have := hx'' i hs
          positivity
  obtain ⟨z,hz,_,hz'⟩ := H Finset.univ
  exact ⟨z,hz,fun i => hz' i (Finset.mem_univ _)⟩

theorem ball_pos (hr : 0 < r) :
    0 < volume.real (closedBall (0 : Point d) r) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne

theorem mass_restrict (S : Set (Point d)) (r : ℝ) :
    IntegrableOn (w L r) S ∧
    Integrable (fun y => volume.real (closedBall y r ∩ S)) L.μ ∧
    (∫ x in S, w L r x) =
      (∫ y, volume.real (closedBall y r ∩ S) ∂L.μ) / volume.real (closedBall (0 : Point d) r) := by
  let F : Point d × Point d → ℝ := {p : Point d × Point d | dist p.1 p.2 ≤ r}.indicator 1
  have hx (x : Point d) : (∫ y, F (x,y) ∂L.μ) = L.μ.real (closedBall x r) := by
    rw [← integral_indicator_one measurableSet_closedBall]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [F,Set.indicator,mem_closedBall,dist_comm x y]
  have hy (y : Point d) : (∫ x in S, F (x,y)) = volume.real (closedBall y r ∩ S) := by
    change (∫ x in S, (closedBall y r).indicator (1 : Point d → ℝ) x) = _
    rw [integral_indicator_one measurableSet_closedBall,measureReal_def,Measure.restrict_apply
      measurableSet_closedBall,measureReal_def]
  have hi : Integrable F (volume.prod L.μ) := by
    have hm : Measurable F := measurable_const.indicator
      (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun y =>
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const measure_closedBall_lt_top.ne)
    · have h (y : Point d) : (∫ x, ‖F (x,y)‖) = volume.real (closedBall (0:Point d) r) := by
        rw [← Measure.addHaar_real_closedBall_center volume y r,
          ← integral_indicator_one measurableSet_closedBall]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases h : dist x y ≤ r <;> simp [F,Set.indicator,mem_closedBall,h]
      simp_rw [h]
      exact integrable_const _
  have hs : Integrable F ((volume.restrict S).prod L.μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi.restrict
  have h := integral_integral_swap (f := fun x y => F (x,y)) hs
  have hj := hs.integral_prod_left
  have hyi := hs.integral_prod_right
  simp_rw [hx] at hj h
  simp_rw [hy] at h hyi
  unfold w
  exact ⟨hj.div_const _,hyi,by rw [integral_div,h]⟩

theorem w_mass (hr : 0 < r) : Integrable (w L r) ∧ (∫ x, w L r x) = 1 := by
  obtain ⟨hi,_,h⟩ := mass_restrict L univ r
  rw [integrableOn_univ] at hi
  simp only [setIntegral_univ, inter_univ, Measure.addHaar_real_closedBall_center volume,
    integral_const,probReal_univ,one_smul,div_self (ball_pos (d := d) hr).ne'] at h
  exact ⟨hi,h⟩

theorem w_local {δ : ℝ} (hr : 0 < r) (hδ : r ≤ δ/2) (z : Point d) :
    L.μ.real (closedBall z (δ/2)) ≤ ∫ x in closedBall z δ, w L r x := by
  obtain ⟨_,hi,h⟩ := mass_restrict L (closedBall z δ) r
  rw [h,le_div_iff₀ (ball_pos hr)]
  have he (y : Point d) (hy : y ∈ closedBall z (δ/2)) :
      volume.real (closedBall (0 : Point d) r) ≤ volume.real (closedBall y r ∩ closedBall z δ) := by
    have hh : closedBall y r ⊆ closedBall z δ :=
      closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hy])
    rw [inter_eq_self_of_subset_left hh,Measure.addHaar_real_closedBall_center volume y]
  have h₁ := setIntegral_mono_on (integrableOn_const (measure_ne_top L.μ (closedBall z (δ/2)))
    (C := volume.real (closedBall (0:Point d) r))) hi.integrableOn measurableSet_closedBall he
  rw [setIntegral_const,smul_eq_mul] at h₁
  exact h₁.trans (setIntegral_le_integral hi (ae_of_all _ fun _ => measureReal_nonneg))

theorem w_remote {δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hx : ∀ i, δ ≤ |x i|) : w L r x ≤ (volume.real (closedBall (0 : Point d) δ))⁻¹ := by
  obtain ⟨hi,hm⟩ := w_mass L hr
  have he (z : Point d) (hz : z ∈ closedBall (0 : Point d) δ) : w L r x ≤ w L r z := by
    apply w_mono L hr
    intro i
    have ht := (dist_pi_le_iff hδ.le).mp (mem_closedBall.mp hz) i
    simp only [Pi.zero_apply,Real.dist_eq,sub_zero] at ht
    exact ht.trans (hx i)
  have h₁ := setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne
    (C := w L r x)) hi.integrableOn measurableSet_closedBall he
  rw [setIntegral_const,smul_eq_mul] at h₁
  rw [← one_div,le_div_iff₀ (ball_pos hδ),mul_comm]
  exact h₁.trans ((setIntegral_le_integral hi (ae_of_all _ (w_nonneg L r))).trans_eq hm)

theorem uniform (hf : FullDimension L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x, w L r x ≤ C := by
  obtain ⟨z,hz,hz'⟩ := positive_point L hf
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ < z i / 3 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by exact div_pos (hz' i) (by norm_num)))
  obtain ⟨δ,hδ,hd⟩ := (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ ∀ i, δ < z i / 3 from
    Filter.Eventually.and self_mem_nhdsWithin he).exists
  change 0 < δ at hδ
  let M := (volume.real (closedBall (0:Point d) δ))⁻¹
  let m := L.μ.real (closedBall z (δ/2))
  have hm : 0 < m := ENNReal.toReal_pos ((support_iff L z).mp hz _ (by positivity)).ne'
    (measure_ne_top _ _)
  let C := volume.real (closedBall z δ) * M^2 / m
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ/2 by positivity)] with r hr
  intro x
  have h0 := w_nonneg L r 0
  have hrem (y : Point d) (hy : y ∈ closedBall z δ) : w L r 0 * w L r y ≤ M ^ 2 := by
    let u := (1/2:ℝ) • (0:Point d) + (1/2:ℝ) • y
    have hu : ∀ i, δ ≤ |u i| := by
      intro i
      have hh := (dist_pi_le_iff hδ.le).mp (mem_closedBall.mp hy) i
      rw [Real.dist_eq,abs_le] at hh
      refine le_trans ?_ (le_abs_self _)
      simp only [u,smul_zero,zero_add,Pi.smul_apply,smul_eq_mul]
      linarith [hd i,hh.1]
    have h := w_lc L hr.1 0 y (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_mul h0] at h
    exact (Real.sqrt_le_iff.mp (h.trans (w_remote L hr.1 hδ hu))).2
  have hi := (w_mass L hr.1).1
  have h₁ := setIntegral_mono_on ((hi.const_mul (w L r 0)).integrableOn)
    (integrableOn_const measure_closedBall_lt_top.ne (C := M^2)) measurableSet_closedBall hrem
  rw [integral_const_mul,setIntegral_const,smul_eq_mul] at h₁
  refine (w_mono L hr.1 (y := 0) (x := x) (by simp)).trans (le_trans ?_ (le_max_left _ _))
  exact (le_div_iff₀ hm).mpr
    ((mul_le_mul_of_nonneg_left (w_local L hr.1 hr.2 z) h0).trans h₁)

theorem ac (hf : FullDimension L) : L.μ ≪ volume := by
  obtain ⟨C,hC,h⟩ := uniform L hf
  suffices hh : ∀ᵐ x ∂L.μ, (volume : Measure (Point d)).rnDeriv L.μ x ≠ 0 from
    (withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv _ _).aemeasurable hh).trans
      (Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le _ _))
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume L.μ,Measure.support_mem_ae,
    Measure.rnDeriv_lt_top volume L.μ] with x ht hx hfin
  have ha := (ENNReal.tendsto_toReal hfin.ne).comp ht
  have hl : 1/C ≤ ((volume : Measure (Point d)).rnDeriv L.μ x).toReal := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ha ?_
    filter_upwards [h,self_mem_nhdsWithin] with r hr hr'
    have hp : 0 < L.μ.real (closedBall x r) :=
      ENNReal.toReal_pos ((support_iff L x).mp hx r hr').ne' (measure_ne_top _ _)
    change 1/C ≤ (volume (closedBall x r)/L.μ (closedBall x r)).toReal
    rw [ENNReal.toReal_div,Measure.addHaar_closedBall_center volume x]
    change 1/C ≤ volume.real (closedBall (0 : Point d) r) / L.μ.real (closedBall x r)
    rw [div_le_div_iff₀ hC hp,one_mul,mul_comm]
    exact (div_le_iff₀ (ball_pos hr')).mp (hr x)
  exact fun h0 => by rw [h0,ENNReal.toReal_zero] at hl; exact (not_lt.mpr hl) (by positivity)

theorem lc_version (hf : FullDimension L) :
    ∃ (f : Point d → ℝ) (C : ℝ), (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ C) ∧ LC f ∧
      ∀ᵐ x ∂volume, f x = (L.μ.rnDeriv volume x).toReal := by
  obtain ⟨C,hC,h⟩ := uniform L hf
  let l := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hl : (l : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have hx (x : Point d) : ∃ t ∈ Icc 0 C, Tendsto (fun r => w L r x) (l : Filter ℝ) (𝓝 t) := by
    have hh : (↑(l.map (fun r => w L r x)) : Filter ℝ) ≤ 𝓟 (Icc 0 C) := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact hl (h.mono fun r hr => ⟨w_nonneg L r x,hr x⟩)
    obtain ⟨t,ht,ht'⟩ := isCompact_Icc.ultrafilter_le_nhds _ hh
    exact ⟨t,ht,by rwa [Ultrafilter.coe_map] at ht'⟩
  choose f hmem hlim using hx
  refine ⟨f,C,fun x => (hmem x).1,fun x => (hmem x).2,?_,?_⟩
  · intro x y a b ha hb he
    have ht := ((hlim x).rpow_const (Or.inr ha.le)).mul ((hlim y).rpow_const (Or.inr hb.le))
    apply le_of_tendsto_of_tendsto ht (hlim _)
    filter_upwards [hl self_mem_nhdsWithin] with r hr
    exact w_lc L hr x y a b ha hb he
  · filter_upwards [Besicovitch.ae_tendsto_rnDeriv L.μ volume,Measure.rnDeriv_lt_top L.μ volume]
      with x ht hfin
    have ha := (ENNReal.tendsto_toReal hfin.ne).comp (ht.mono_left hl)
    refine tendsto_nhds_unique (hlim x) ?_
    simpa only [w,Function.comp_def,measureReal_def,ENNReal.toReal_div,
      Measure.addHaar_closedBall_center volume x] using ha

variable {f : Point d → ℝ} {C : ℝ}

def below (f : Point d → ℝ) : Set (Point d × ℝ) := {p | p.2 ≤ f p.1}
def roof (f : Point d → ℝ) (x : Point d) := sSup {t : ℝ | (x,t) ∈ closure (below f)}

theorem above_bdd (h : ∀ x, f x ≤ C) (x : Point d) :
    BddAbove {t : ℝ | (x,t) ∈ closure (below f)} := by
  have H : closure (below f) ⊆ {p : Point d × ℝ | p.2 ≤ C} :=
    closure_minimal (fun p hp => le_trans hp (h _)) (isClosed_le continuous_snd continuous_const)
  exact ⟨C,fun t ht => H (show (x,t) ∈ closure (below f) from ht)⟩

theorem le_roof (h : ∀ x, f x ≤ C) (x : Point d) : f x ≤ roof f x :=
  le_csSup (above_bdd h x) (subset_closure (show (x,f x) ∈ below f from le_refl (f x)))

theorem roof_mem (h : ∀ x, f x ≤ C) (x : Point d) :
    (x, roof f x) ∈ closure (below f) := by
  have hi : IsClosed {t : ℝ | (x,t) ∈ closure (below f)} :=
    isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  exact hi.csSup_mem ⟨f x,subset_closure (show (x,f x) ∈ below f from le_refl (f x))⟩ (above_bdd h x)

theorem roof_usc (h : ∀ x, f x ≤ C) : UpperSemicontinuous (roof f) := by
  have he : below (roof f) = closure (below f) := by
    ext ⟨x,t⟩
    constructor
    · change t ≤ roof f x → _
      intro ht
      let F := fun p : Point d × ℝ => (p.1, min t p.2)
      have hc : Continuous F := by unfold F; fun_prop
      have hh := mem_closure_image hc.continuousAt (roof_mem h x)
      have hF : F '' (below f) ⊆ below f := by
        rintro _ ⟨p,hp,rfl⟩
        exact (min_le_right t p.2).trans hp
      have e : F (x,roof f x) = (x,t) := by simp [F, min_eq_left ht]
      rw [e] at hh
      exact closure_mono hF hh
    · intro ht
      exact le_csSup (above_bdd h x) ht
  rw [upperSemicontinuous_iff_IsClosed_hypograph]
  change IsClosed (below (roof f))
  rw [he]
  exact isClosed_closure

theorem roof_lc (hf : LC f) (hn : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ C) : LC (roof f) := by
  intro x y a b ha hb he
  let F := fun p : (Point d × ℝ) × (Point d × ℝ) =>
    (a • p.1.1 + b • p.2.1, (max p.1.2 0)^a * (max p.2.2 0)^b)
  have hc : Continuous F := by
    exact ((continuous_fst.fst.const_smul a).add (continuous_snd.fst.const_smul b)).prodMk
      (((continuous_fst.snd.max continuous_const).rpow_const (fun _ => Or.inr ha.le)).mul
      ((continuous_snd.snd.max continuous_const).rpow_const (fun _ => Or.inr hb.le)))
  have ht : F '' (below f ×ˢ below f) ⊆ below f := by
    rintro _ ⟨⟨⟨u,s⟩,⟨v,t⟩⟩,⟨hs,ht⟩,rfl⟩
    exact (mul_le_mul (Real.rpow_le_rpow (le_max_right s 0) (max_le hs (hn u)) ha.le)
      (Real.rpow_le_rpow (le_max_right t 0) (max_le ht (hn v)) hb.le)
      (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (hn _) _)).trans (hf u v a b ha hb he)
  have hxy : ((x,roof f x),(y,roof f y)) ∈ closure (below f ×ˢ below f) := by
    rw [closure_prod_eq]
    exact ⟨roof_mem h x,roof_mem h y⟩
  have H := closure_mono ht (mem_closure_image hc.continuousAt hxy)
  simp only [F,max_eq_left ((hn x).trans (le_roof h x)),max_eq_left ((hn y).trans (le_roof h y))] at H
  exact le_csSup (above_bdd h _) H

theorem roof_ae (hf : LC f) (hn : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ C) :
    roof f =ᵐ[volume] f := by
  have hh : ∀ᵐ x ∂(volume : Measure (Point d)), ∀ q : ℚ, 0 < (q:ℝ) →
      x ∉ frontier {z | (q:ℝ) ≤ f z} := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : 0 < (q:ℝ)
    · have hq' := (level_convex hf hq).addHaar_frontier volume
      filter_upwards [show ∀ᵐ x ∂volume, x ∉ frontier {z | (q:ℝ) ≤ f z} from
        by rw [ae_iff]; simpa using hq'] with x hx _
      exact hx
    · exact ae_of_all _ fun _ h' => (hq h').elim
  filter_upwards [hh] with x hx
  refine le_antisymm ?_ (le_roof h x)
  by_contra! hlt
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
  apply hx q (lt_of_le_of_lt (hn x) hq)
  rw [frontier]
  refine ⟨?_,fun hi => hq.not_ge (interior_subset hi)⟩
  apply _root_.mem_closure_iff.mpr
  intro o ho hxo
  obtain ⟨⟨y,s⟩,⟨hy,hs⟩,he⟩ := _root_.mem_closure_iff.mp (roof_mem h x)
    (o ×ˢ Ioi (q:ℝ)) (ho.prod isOpen_Ioi) ⟨hxo,hq'⟩
  exact ⟨y,hy,le_trans (show (q:ℝ) < s from hs).le (show s ≤ f y from he)⟩

theorem borell : BorellDensity := by
  intro d _ N hf
  obtain ⟨f,C,hn,h,hf',he⟩ := lc_version N hf
  refine ⟨roof f,?_,fun x => (hn x).trans (le_roof h x),roof_usc h,roof_lc hf' hn h⟩
  unfold densityLaw
  refine (Measure.withDensity_rnDeriv_eq _ _ (ac N hf)).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [roof_ae hf' hn h,he,Measure.rnDeriv_lt_top N.μ volume] with x hx hx' hfin
  rw [hx,hx',ENNReal.ofReal_toReal hfin.ne]

end PilotLean.B.Density

end
