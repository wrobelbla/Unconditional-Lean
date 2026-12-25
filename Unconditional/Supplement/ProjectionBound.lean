module

public import Unconditional.Statement.Section45

@[expose] public section

/-! Coordinate projection bounds preceding Lemma 5.2. -/
noncomputable section
namespace Paper45
open Unconditional MeasureTheory Set PilotLean.A
open scoped ENNReal

variable {n : ℕ} (K : Body (n+1)) (i : Fin (n+1))

/-- The tangent to 2u³/3 at u = √6/2 controls the second moment on each section. -/
private theorem cubic {u : ℝ} (hu : 0 ≤ u) :
    3 * u - Real.sqrt 6 ≤ (∫ t in Icc (-u) u, t ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hu),
    integral_pow]
  norm_num
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have he' : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by rw [pow_succ,he]
  have h := mul_nonneg (sq_nonneg (u - Real.sqrt 6 / 2))
    (add_nonneg hu (Real.sqrt_nonneg 6))
  linarith only [h,he',congrArg (fun x => u*x) he]

theorem projection_lower (hk : Isotropic K) :
    1 / Real.sqrt 6 ≤ volume.real (K.base i) := by
  obtain ⟨hv,_,_,hcov⟩ := hk
  let f (x : Point (n+1)) := x i ^ 2
  have hf : IntegrableOn f K.carrier :=
    ((continuous_apply i).pow 2).continuousOn.integrableOn_compact K.compact
  obtain ⟨hi,he⟩ := K.fubini_coordinate i hf
  have hb : (∫ z, K.sliceIntegral i f z) ≤ 1/2 :=
    he.symm.trans_le ((scalarCovariance_coord hcov i).trans_le
      (scale_bound K (Nat.succ_pos n) hv hcov))
  have hg (z : Point n) (hz : z ∈ K.base i) :
      3 * K.radius i z - Real.sqrt 6 ≤ K.sliceIntegral i f z := by
    rw [Body.sliceIntegral,K.coordSection_eq_Icc i (K.coordSection_nonempty i hz)]
    simp only [f, Function.update_self]
    exact cubic (K.radius_nonneg i z)
  have hl := setIntegral_le_integral (s := K.base i) hi
    (ae_of_all _ fun z => integral_nonneg (fun _ => sq_nonneg _))
  have h₁ := ((K.radius_integral i).1.restrict (s := K.base i)).const_mul 3
  have h₂ : IntegrableOn (fun _ => Real.sqrt 6) (K.base i) :=
    integrableOn_const (K.base_compact i).measure_lt_top.ne
  have h := (setIntegral_mono_on (h₁.sub h₂) hi.restrict
    (K.base_compact i).measurableSet hg).trans (hl.trans hb)
  simp only [Pi.sub_apply] at h
  rw [integral_sub h₁ h₂,integral_const_mul,setIntegral_const,smul_eq_mul] at h
  exact (div_le_iff₀ (by positivity : 0 < Real.sqrt 6)).mpr (by
    linarith only [h,K.radius_normalization i hv])

private theorem cutBound (hv : volume K.carrier = 1) {h : ℝ} (hh : 0 < h) :
    coordTail K i h ≤ 2 * ∫ z in K.base i, max (K.radius i z - h) 0 := by
  let S := {x : Point (n+1) | h ≤ |x i|}
  have hs : MeasurableSet S := measurableSet_le measurable_const (continuous_apply i).abs.measurable
  let f := S.indicator (fun _ => (1 : ℝ))
  have hf : IntegrableOn f K.carrier :=
    (integrableOn_const (C := (1:ℝ)) K.compact.measure_lt_top.ne).indicator hs
  obtain ⟨hi,he⟩ := K.fubini_coordinate i hf
  have he' : coordTail K i h = ∫ z, K.sliceIntegral i f z := by
    rw [← he,coordTail,uniform_eq K hv,← integral_indicator_one hs]
    rfl
  rw [he',← integral_const_mul]
  have hi' : IntegrableOn (fun z => 2 * max (K.radius i z - h) 0) (K.base i) :=
    (((K.radius_integral i).1.restrict.sub
      (integrableOn_const (C := h) (K.base_compact i).measure_lt_top.ne)).pos_part).const_mul 2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := K.base i)
    (fun z hz => by rw [K.radius_outside i hz,zero_sub,max_eq_right (neg_nonpos.mpr hh.le),mul_zero])]
  apply integral_mono hi
  · apply (integrable_indicator_iff (K.base_compact i).measurableSet).mpr hi' |>.congr
    filter_upwards with z
    by_cases hz : z ∈ K.base i
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      rw [K.radius_outside i hz,zero_sub,max_eq_right (neg_nonpos.mpr hh.le),mul_zero]
  intro z
  let u := K.radius i z
  let T := {t : ℝ | h ≤ |t|}
  have hm : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  have hz : K.sliceIntegral i f z =
      volume.real (T ∩ K.coordSection i (Body.basePoint i z)) := by
    have hu (t : ℝ) : f (Function.update (Body.basePoint i z) i t) = T.indicator (1 : ℝ → ℝ) t := by
      simp only [f, S, T, Set.indicator,mem_ofPred_eq,Function.update_self,Pi.one_apply]
    rw [Body.sliceIntegral]
    simp_rw [hu]
    rw [integral_indicator_one hm, measureReal_restrict_apply hm]
  have hs' : T ∩ K.coordSection i (Body.basePoint i z) ⊆ Icc (-u) (-h) ∪ Icc h u := by
    intro t ht
    have hl := K.le_halfLength i ht.2
    have hr := K.le_halfLength i (K.neg_mem_coordSection i ht.2)
    rcases le_abs.mp (show h ≤ |t| from ht.1) with h₁|h₁
    · exact Or.inr ⟨h₁,hl⟩
    · exact Or.inl ⟨neg_le.mp hr, le_neg.mpr h₁⟩
  rw [hz]
  refine (measureReal_mono hs' (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne).trans
    ((measureReal_union_le _ _).trans ?_)
  dsimp only
  rw [Real.volume_real_Icc,Real.volume_real_Icc,show -h - -u = u - h by ring,two_mul]

/-- If M is the central section area and p(t) the section area at t, then
M times the mean absolute coordinate is at most 1/2. Integrate the inequality
M p(t+s) ≤ p(t) p(s) twice on the positive half-line. -/
private theorem sectionMean (hv : volume K.carrier = 1) :
    volume.real (K.base i) * means K i ≤ 1/2 := by
  let μ := volume.restrict (K.base i)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (K.base_compact i).measure_lt_top.ne
  let p := sectionTail μ (K.radius i)
  have hp0 : p 0 = volume.real (K.base i) := by
    simp [p,sectionTail,K.radius_nonneg i,μ]
  have hp : ∀ s, 0 ≤ p s := fun _ => measureReal_nonneg
  have hi : Integrable (K.radius i) μ := (K.radius_integral i).1.restrict
  have hint : (∫ s in Ioi 0, p s) = 1/2 := by
    change (∫ s in Ioi (0 : ℝ), μ.real {z | s ≤ K.radius i z}) = 1/2
    rw [← hi.integral_eq_integral_meas_le (Filter.Eventually.of_forall (K.radius_nonneg i))]
    change (∫ z in K.base i, K.radius i z) = 1/2
    linarith only [K.radius_normalization i hv]
  have hpi : IntegrableOn p (Ioi 0) := Integrable.of_integral_ne_zero (by rw [hint]; norm_num)
  have hl : SectionLogConcave p := K.radius_logConcave i PilotLean.Check.geometry.bm
  have hcut (h : ℝ) (hh : 0 < h) : p 0 * coordTail K i h ≤ p h := by
    have hu : Integrable (fun z => max (K.radius i z - h) 0) μ :=
      (hi.sub (integrable_const h)).pos_part
    have he : (∫ z, max (K.radius i z - h) 0 ∂μ) = ∫ s in Ioi 0, p (s + h) := by
      rw [hu.integral_eq_integral_meas_le (Filter.Eventually.of_forall (fun _ => le_max_right _ _))]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro s hs
      change μ.real {z | s ≤ max (K.radius i z - h) 0} = μ.real {z | s + h ≤ K.radius i z}
      simp only [le_max_iff, not_le.mpr (show 0 < s from hs), or_false, le_sub_iff_add_le]
    have hb : p 0 * (∫ s in Ioi 0, p (s+h)) ≤ p h * (1/2) := by
      rw [← hint, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ (fun _ => mul_nonneg (hp _) (hp _)))
        (hpi.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (section_tail_mul hp hl hs hh).trans_eq (mul_comm _ _)
    rw [← he] at hb
    refine (mul_le_mul_of_nonneg_left (cutBound K i hv hh) (hp 0)).trans ?_
    dsimp only [μ] at hb
    linarith only [hb]
  have hi' : Integrable (fun x => |x i|) K.uniform := by
    rw [uniform_eq K hv]
    exact (continuous_apply i).abs.continuousOn.integrableOn_compact K.compact
  rw [← hp0,means,hi'.integral_eq_integral_meas_le (ae_of_all _ fun _ => abs_nonneg _),
    ← integral_const_mul,← hint]
  refine integral_mono_of_nonneg (ae_of_all _ (fun _ => mul_nonneg (hp _) measureReal_nonneg))
    hpi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  exact hcut h hh

theorem projection_upper (hk : Isotropic K) :
    volume.real (K.base i) ≤ Real.sqrt (Real.pi * Real.exp 1) := by
  obtain ⟨hv,L,hL,hcov⟩ := hk
  have hlow := scale_lower (n+1) (Nat.succ_pos n) K hv L hL hcov
  have h₂ := coord_moment K hv i
  rw [uniform_eq K hv,scalarCovariance_coord hcov i] at h₂
  have hm := sectionMean K i hv
  have hn : 0 ≤ means K i := integral_nonneg fun _ => abs_nonneg _
  have h₃ := pow_le_pow_left₀ (mul_nonneg measureReal_nonneg hn) hm 2
  rw [mul_pow] at h₃
  have h₄ := pow_le_pow_left₀ (by positivity) hlow 2
  rw [inv_pow, Real.sq_sqrt (by positivity)] at h₄
  have hp : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have h₅ := (inv_le_iff_one_le_mul₀' hp).mp (h₄.trans h₂)
  apply Real.le_sqrt_of_sq_le
  have h₆ := mul_le_mul_of_nonneg_left h₅ (sq_nonneg (volume.real (K.base i)))
  have h₇ := mul_le_mul_of_nonneg_left h₃ hp.le
  linarith only [h₆,h₇]

end Paper45
end
