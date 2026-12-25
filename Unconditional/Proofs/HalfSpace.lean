module

public import Unconditional.Proofs.VectorInterpolation
public import Unconditional.Proofs.HeatPowers
public import Unconditional.Proofs.Cutoffs

@[expose] public section

/-! Half-space projections via the Cotlar identity and interpolation. -/

noncomputable section
namespace PilotLean.B.Cone
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc
open scoped ENNReal FourierTransform SchwartzMap Topology ContDiff Convolution RealInnerProductSpace
variable {d : ℕ} {p q : ℝ}

abbrev Y (d : ℕ) := Lp ℂ 2 (volume : Measure (Euclid d))
abbrev Z (d : ℕ) (p : ℝ) := Lp ℂ (lpIndex p) (volume : Measure (Euclid d))

set_option maxHeartbeats 600000 in
theorem inverse_ae {w : Y d} {F : Euclid d → ℂ}
    (h : ⇑w =ᵐ[volume] F) (hi : Integrable F) : ⇑(𝓕⁻ w : Y d) =ᵐ[volume] 𝓕⁻ F := by
  have hc : Continuous (𝓕⁻ F) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner.neg hi
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable ?_
  intro g hg hg'
  let φ : 𝓢(Euclid d, ℂ) := (hg'.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have he := congrArg (fun T : 𝓢'(Euclid d, ℂ) => T φ) (Lp.fourierInv_toTemperedDistribution_eq w)
  rw [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  simp_rw [Complex.real_smul]
  change (∫ x, φ x • (𝓕⁻ w : Y d) x) = ∫ x, φ x • 𝓕⁻ F x
  rw [← he]
  refine Eq.trans (integral_congr_ae (g := fun x => (𝓕⁻ φ) x • F x) ?_) ?_
  · filter_upwards [h] with x hx using by rw [hx]
  have hv := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner.neg (φ.integrable (μ := volume)) hi
  rw [show (-innerₗ (Euclid d)).flip = -innerₗ (Euclid d) from
    congrArg Neg.neg (flip_innerₗ (Euclid d))] at hv
  rw [SchwartzMap.fourierInv_coe]
  exact hv

def Nice (F : Euclid d → ℂ) : Prop := Integrable F ∧ ∃ M : ℝ, ∀ x, ‖F x‖ ≤ M
variable {F G : Euclid d → ℂ}

theorem Nice.mem (hF : Nice F) : MemLp F 2 volume := by
  obtain ⟨hl,M,hM⟩ := hF
  apply (memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable).mpr
  refine (hl.norm.const_mul M).mono' (hl.aestronglyMeasurable.norm.pow 2) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖F x‖),sq]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

theorem Nice.sub (hF : Nice F) (hG : Nice G) : Nice (F-G) := by
  obtain ⟨hl,M,hM⟩ := hF
  obtain ⟨hl',N,hN⟩ := hG
  exact ⟨hl.sub hl',M+N,fun x => (norm_sub_le _ _).trans (add_le_add (hM x) (hN x))⟩

theorem Nice.restrict (hF : Nice F) {S : Set (Euclid d)} (hs : MeasurableSet S) :
    Nice (S.indicator F) := by
  obtain ⟨hl,M,hM⟩ := hF
  refine ⟨hl.indicator hs,M,fun x => ?_⟩
  exact (norm_indicator_le_norm_self _ _).trans (hM _)

def square (F : Euclid d → ℂ) := F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] F

theorem Nice.square (hF : Nice F) : Nice (Cone.square F) := by
  obtain ⟨hl,M,hM⟩ := hF
  refine ⟨hl.integrable_convolution _ hl, ∫ t, ‖F t‖ * M,fun x => ?_⟩
  rw [Cone.square,convolution_mul]
  refine norm_integral_le_of_norm_le (hl.norm.mul_const _) (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem inv_square (hF : Nice F) :
    𝓕⁻ (square F) = fun x => (𝓕⁻ F x)^2 := by
  funext x
  rw [square,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
    Real.fourier_mul_convolution_eq hF.1 hF.1,sq]

theorem inv_sub (hF : Nice F) (hG : Nice G) :
    𝓕⁻ (F-G) = 𝓕⁻ F - 𝓕⁻ G := by
  have hadd : 𝓕⁻ ((F-G)+G) = 𝓕⁻ (F-G) + 𝓕⁻ G :=
    VectorFourier.fourierIntegral_add (e := Real.fourierChar) (L := -innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner.neg (hF.1.sub hG.1) hG.1
  rw [sub_add_cancel] at hadd
  exact eq_sub_iff_add_eq.mpr hadd.symm

theorem Nice.iso (hF : Nice F) : eLpNorm (𝓕⁻ F) 2 volume = eLpNorm F 2 volume := by
  let v : Y d := hF.mem.toLp F
  have he : ⇑v =ᵐ[volume] F := hF.mem.coeFn_toLp
  have hn := (Lp.fourierTransformₗᵢ (Euclid d) ℂ).symm.norm_map v
  change ‖(𝓕⁻ v : Y d)‖ = ‖v‖ at hn
  rw [← eLpNorm_congr_ae (inverse_ae he hF.1),← eLpNorm_congr_ae he,← Lp.eNorm_def,
    ← Lp.eNorm_def,← ofReal_norm,← ofReal_norm,hn]

def cone (v : Euclid d) := {ξ | 0 < ⟪ξ,v⟫}
theorem meas (v : Euclid d) : MeasurableSet (cone v) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem cotlar (v : Euclid d) (F : Euclid d → ℂ) :
    (cone v).indicator (square ((cone v).indicator F) - square ((cone v)ᶜ.indicator F)) =
      square ((cone v).indicator F) := by
  funext ξ
  by_cases h : ξ ∈ cone v
  · rw [Set.indicator_of_mem h,Pi.sub_apply,sub_eq_self,square,convolution_mul]
    refine (integral_congr_ae (g := fun _ => (0:ℂ)) (ae_of_all _ ?_)).trans (integral_zero _ _)
    intro t
    by_cases ht : t ∈ cone v
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht),zero_mul]
    have hx : ξ-t ∈ cone v := by
      change 0 < ⟪ξ,v⟫ at h
      change ¬0 < ⟪t,v⟫ at ht
      change 0 < ⟪ξ-t,v⟫
      rw [inner_sub_left]; linarith
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),mul_zero]
  · rw [Set.indicator_of_notMem h,eq_comm,square,convolution_mul]
    refine (integral_congr_ae (g := fun _ => (0:ℂ)) (ae_of_all _ ?_)).trans (integral_zero _ _)
    intro t
    by_cases ht : t ∈ cone v
    · have hx : ξ-t ∉ cone v := by
        change ¬0 < ⟪ξ,v⟫ at h
        change 0 < ⟪t,v⟫ at ht
        change ¬0 < ⟪ξ-t,v⟫
        rw [inner_sub_left]; linarith
      rw [Set.indicator_of_notMem hx,mul_zero]
    rw [Set.indicator_of_notMem ht,zero_mul]

theorem Nice.mem_inv (hF : Nice F) (hp : 2 ≤ p) : MemLp (𝓕⁻ F) (lpIndex p) volume := by
  have hc : Continuous (𝓕⁻ F) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner.neg hF.1
  have h2 : MemLp (𝓕⁻ F) 2 volume := by rw [MemLp, hF.iso]; exact hF.mem.eLpNorm_lt_top
  apply (integrable_norm_rpow_iff hc.aestronglyMeasurable (nonzero_index p) (finite_index p)).mp
  rw [lpIndex_eq (by linarith : 1 ≤ p), ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
  let M := ∫ x, ‖F x‖
  refine ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp h2 |>.mul_const
    (M^(p-2))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have he : ‖𝓕⁻ F x‖ ^ p = ‖𝓕⁻ F x‖ ^ 2 * ‖𝓕⁻ F x‖ ^ (p-2) := by
    rw [← Real.rpow_two, ← Real.rpow_add' (norm_nonneg _) (by linarith),
      show (2:ℝ)+(p-2) = p by ring]
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
    (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (by linarith)) (sq_nonneg _)

def N {E : Type} [NormedAddCommGroup E] (p : ℝ) (f : Euclid d → E) :=
  (eLpNorm f (lpIndex p) volume).toReal

theorem N_nonneg {E : Type} [NormedAddCommGroup E] (p : ℝ) (f : Euclid d → E) :
    0 ≤ N p f := ENNReal.toReal_nonneg

theorem N_sub (hF : MemLp F (lpIndex p) volume) (hG : MemLp G (lpIndex p) volume) :
    N p (F-G) ≤ N p F + N p G := by
  unfold N
  rw [← ENNReal.toReal_add hF.eLpNorm_ne_top hG.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF.eLpNorm_ne_top,hG.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (Fact.out : 1 ≤ lpIndex p))

theorem double_eq (hp : 2 ≤ p) : lpIndex (2*p) = lpIndex p * 2 := by
  rw [lpIndex_eq (by linarith : 1 ≤ 2*p), lpIndex_eq (by linarith : 1 ≤ p),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,mul_comm]

theorem N_sq (hp : 2 ≤ p) (hF : MemLp F (lpIndex (2*p)) volume) :
    N p (fun x => F x ^ 2) = N (2*p) F ^ 2 := by
  unfold N
  have he := eLpNorm_norm_rpow (p := lpIndex p) F hF.aestronglyMeasurable (by norm_num : (0:ℝ) < 2)
  rw [ENNReal.ofReal_ofNat, ← double_eq hp] at he
  simp_rw [Real.rpow_two] at he
  rw [← Real.rpow_two, ENNReal.toReal_rpow,← he]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (f := fun x => F x ^ 2) (g := fun x => ‖F x‖ ^ 2) (hF.aestronglyMeasurable.pow 2) (hF.aestronglyMeasurable.norm.pow 2)
    (ae_of_all _ fun x => by rw [norm_pow,Real.norm_of_nonneg (sq_nonneg ‖F x‖)]))

theorem N_mul (hp : 2 ≤ p) (hF : MemLp F (lpIndex (2*p)) volume)
    (hG : MemLp G (lpIndex (2*p)) volume) :
    N p (F * G) ≤ N (2*p) F * N (2*p) G := by
  have : ENNReal.HolderTriple (lpIndex (2*p)) (lpIndex (2*p)) (lpIndex p) := by
    constructor
    rw [double_eq hp, ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)),
      ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  unfold N
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hF.aestronglyMeasurable hG.aestronglyMeasurable)

theorem estimate (hp : 2 ≤ p) {C : ℝ} (hC : 0 < C) (v : Euclid d)
    (h : ∀ F : Euclid d → ℂ, Nice F →
      N p (𝓕⁻ ((cone v).indicator F)) ≤ C * N p (𝓕⁻ F))
    (F : Euclid d → ℂ) (hF : Nice F) :
    N (2*p) (𝓕⁻ ((cone v).indicator F)) ≤ (3*C+1) * N (2*p) (𝓕⁻ F) := by
  let G := (cone v).indicator F
  let H := (cone v)ᶜ.indicator F
  have hg : Nice G := hF.restrict (meas v)
  have hh : Nice H := hF.restrict (meas v).compl
  have hf' := hF.mem_inv (by linarith : 2 ≤ 2*p)
  have hg' := hg.mem_inv (by linarith : 2 ≤ 2*p)
  have hh' := hh.mem_inv (by linarith : 2 ≤ 2*p)
  have he : 𝓕⁻ H = 𝓕⁻ F - 𝓕⁻ G := by rw [show H = F-G from Set.indicator_compl _ _, inv_sub hF hg]
  have hw : (fun x => (𝓕⁻ G x)^2) - (fun x => (𝓕⁻ H x)^2) =
      𝓕⁻ F * (𝓕⁻ G - 𝓕⁻ H) := by
    rw [he]
    funext x
    simp only [Pi.mul_apply,Pi.sub_apply]
    ring
  have hs := h _ (hg.square.sub hh.square)
  rw [cotlar, inv_sub hg.square hh.square, inv_square hg, inv_square hh, hw,N_sq hp hg'] at hs
  have hl := (N_mul hp hf' (hg'.sub hh')).trans
    (mul_le_mul_of_nonneg_left (N_sub hg' hh') (N_nonneg _ _))
  have hl' : N (2*p) (𝓕⁻ H) ≤ N (2*p) (𝓕⁻ F) + N (2*p) (𝓕⁻ G) := by
    rw [he]
    exact N_sub hf' hg'
  have ha := hs.trans (mul_le_mul_of_nonneg_left hl hC.le)
  generalize N (2*p) (𝓕⁻ H) = z at ha hl'
  change N (2*p) (𝓕⁻ G) ≤ _
  have hx := N_nonneg (2*p) (𝓕⁻ F)
  have hy := N_nonneg (2*p) (𝓕⁻ G)
  generalize N (2*p) (𝓕⁻ G) = y at *
  generalize N (2*p) (𝓕⁻ F) = x at *
  by_cases hxy : y ≤ x
  · nlinarith
  by_contra! hno
  have hb : y^2 ≤ C * (x * (3*y)) :=
    ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hx) hC.le)
  nlinarith [mul_lt_mul_of_pos_right (show 3*C*x < y by nlinarith) (show 0 < y by linarith)]

theorem dyadic (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (v : Euclid d) (F : Euclid d → ℂ), Nice F →
      N (2^(n+1)) (𝓕⁻ ((cone v).indicator F)) ≤ C * N (2^(n+1)) (𝓕⁻ F) := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,fun d v F hF => ?_⟩
    rw [zero_add,pow_one,one_mul,N,N,Heat.lp_two,(hF.restrict (meas v)).iso,hF.iso]
    exact ENNReal.toReal_mono hF.mem.eLpNorm_ne_top
      (eLpNorm_indicator_le F (meas v).nullMeasurableSet)
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨3*C + 1,by positivity,fun d v F hF => ?_⟩
    rw [pow_succ' (2:ℝ) (n+1)]
    have hh : (2:ℝ) ≤ 2^(n+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
    exact estimate hh hC v (H d v) F hF

open PilotLean.D.Interpolation (cutoff_op bump cutoff_tendsto)
theorem closed_bound (p : ℝ) (L : Y d →L[ℂ] Y d) (C : ℝ) :
    IsClosed {z : Y d × Z d p | eLpNorm (L z.1) (lpIndex p) volume ≤ ENNReal.ofReal (C * ‖z.2‖)} := by
    refine IsSeqClosed.isClosed ?_
    intro z x hz ht
    have hu := L.continuous.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp ht)
    obtain ⟨k,hk,hf⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
    have hv := (ENNReal.continuous_ofReal.comp
      ((continuous_const (y := C)).mul (continuous_snd (X := Y d) (Y := Z d p)).norm)).continuousAt.tendsto.comp
        (ht.comp hk.tendsto_atTop)
    change Tendsto (fun n => ENNReal.ofReal (C * ‖(z (k n)).2‖)) atTop (𝓝 (ENNReal.ofReal (C * ‖x.2‖))) at hv
    change eLpNorm (L x.1) (lpIndex p) volume ≤ ENNReal.ofReal (C * ‖x.2‖)
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := lpIndex p)
      (fun i => Lp.aestronglyMeasurable (L (z (k i)).1)) _ (Lp.aestronglyMeasurable (L x.1)) hf).trans ?_
    rw [← hv.liminf_eq]
    refine liminf_le_liminf ?_
    exact Eventually.of_forall fun i => hz (k i)

theorem dense_pair (hp : 2 ≤ p) (R : Y d → Z d p → Prop) (hc : IsClosed {z : Y d × Z d p | R z.1 z.2})
    (h : ∀ φ : 𝓢(Euclid d, ℂ), R (φ.toLp 2 volume) (φ.toLp (lpIndex p) volume))
    (f : Y d) (g : Z d p) (he : ⇑f =ᵐ[volume] g) : R f g := by
  have hs : (2:ℝ≥0∞) ≤ lpIndex p := by
    rw [← Heat.lp_two]
    exact max_le_max le_rfl (ENNReal.ofReal_le_ofReal hp)
  choose A hA using fun i => cutoff_op hs (bump d i)
  choose B hB using fun i => cutoff_op (a := lpIndex p) le_rfl (bump d i)
  have hu := cutoff_tendsto (by norm_num : (2:ℝ≥0∞) ≠ ⊤) f (fun i => A i g) (fun i => by
    refine (hA i g).trans ?_
    filter_upwards [he] with x hx using by rw [hx])
  have hv := cutoff_tendsto (finite_index p) g (fun i => B i g) (fun i => hB i g)
  refine hc.mem_of_tendsto (hu.prodMk_nhds hv) (Eventually.of_forall fun i => ?_)
  refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure (Euclid d)))
    (p := lpIndex p) (finite_index p)).induction_on (p := fun v => R (A i v) (B i v)) g
    (hc.preimage ((A i).continuous.prodMk (B i).continuous)) ?_
  intro ψ
  let φ := bump d i
  let k := fun x => (φ x : ℂ) * ψ x
  have hk : HasCompactSupport k := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hd : ContDiff ℝ ∞ k := (Complex.ofRealCLM.contDiff.comp φ.contDiff).mul ψ.smooth'
  let s := hk.toSchwartzMap hd
  have ha : A i (ψ.toLp (lpIndex p) volume) = s.toLp 2 volume := by
    apply Lp.ext
    refine ((hA i _).trans ?_)
    filter_upwards [ψ.coeFn_toLp (lpIndex p) volume,s.coeFn_toLp 2 volume] with x hx ex
    rw [hx,ex]
    rfl
  have hb : B i (ψ.toLp (lpIndex p) volume) = s.toLp (lpIndex p) volume := by
    apply Lp.ext
    refine ((hB i _).trans ?_)
    filter_upwards [ψ.coeFn_toLp (lpIndex p) volume,s.coeFn_toLp (lpIndex p) volume] with x hx ex
    rw [hx,ex]
    rfl
  rw [SchwartzMap.toLpCLM_apply,ha,hb]
  exact h s

set_option maxHeartbeats 600000 in
theorem eu_bound {L : Y d →L[ℂ] Y d} {C : ℝ} (hp : 2 ≤ p) (hC : 0 ≤ C)
    (h : ∀ φ : 𝓢(Euclid d, ℂ), N p (L (φ.toLp 2 volume)) ≤ C * ‖φ.toLp (lpIndex p) volume‖ ∧
      MemLp (L (φ.toLp 2 volume)) (lpIndex p) volume)
    (f : Y d) (g : Z d p) (he : ⇑f =ᵐ[volume] g) :
    eLpNorm (L f) (lpIndex p) volume ≤ ENNReal.ofReal (C * ‖g‖) := by
  refine dense_pair hp (fun u v => eLpNorm (L u) (lpIndex p) volume ≤ ENNReal.ofReal (C * ‖v‖)) (closed_bound p L C) (fun s => ?_) f g he
  exact (ENNReal.toReal_le_toReal (h s).2.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
    (by rw [ENNReal.toReal_ofReal (by positivity)]; exact (h s).1)

theorem multi (a : Euclid d → ℂ) (ha : Measurable a) (ha' : ∀ x, ‖a x‖ ≤ 1) :
    ∃ T : Y d →L[ℂ] Y d, ∀ f : Y d, ⇑(T f) =ᵐ[volume] fun x => a x * f x := by
  have hm (f : Y d) : MemLp (fun x => a x * f x) 2 volume := by
    refine (Lp.memLp f).mono (ha.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha' x)
  let R (f : Y d) := (hm f).toLp _
  have hr (f : Y d) : ⇑(R f) =ᵐ[volume] fun x => a x * f x := (hm f).coeFn_toLp
  let L : Y d →ₗ[ℂ] Y d :=
    { toFun := R
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hr (f + g), hr f, hr g, Lp.coeFn_add f g,
          Lp.coeFn_add (R f) (R g)] with x h h₁ h₂ h₃ h₄
        rw [h, h₄, Pi.add_apply, h₁, h₂, h₃, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hr (c • f), hr f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (R f)] with x h h₁ h₂ h₃
        simp [h, h₃, h₁, h₂, mul_left_comm] }
  refine ⟨L.mkContinuous 1 ?_, hr⟩
  intro f
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hr f] with x hx
  change ‖R f x‖ ≤ ‖f x‖
  rw [hx,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha' x)

def Projection (v : Euclid d) (L : Y d →L[ℂ] Y d) : Prop :=
  ∀ f : Y d, ⇑(𝓕 (L f) : Y d) =ᵐ[volume] (cone v).indicator ⇑(𝓕 f : Y d)

theorem projection (v : Euclid d) : ∃ L, Projection v L := by
  let a := (cone v).indicator (fun _ => (1:ℂ))
  obtain ⟨M,hm⟩ := multi a (measurable_const.indicator (meas v))
    (fun x => (norm_indicator_le_norm_self _ _).trans (norm_one.le))
  let E := (Lp.fourierTransformₗᵢ (Euclid d) ℂ)
  refine ⟨E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (M.comp E.toContinuousLinearEquiv.toContinuousLinearMap),?_⟩
  intro f
  change ⇑(E (E.symm (M (E f)))) =ᵐ[volume] (cone v).indicator ⇑(E f)
  rw [E.apply_symm_apply]
  refine (hm (E f)).trans (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ cone v <;> simp [a,h]

variable {v : Euclid d} {L : Y d →L[ℂ] Y d}

theorem projection_test (hL : Projection v L) (φ : 𝓢(Euclid d, ℂ)) :
    ⇑(L (φ.toLp 2 volume)) =ᵐ[volume] 𝓕⁻ ((cone v).indicator (𝓕 (φ : Euclid d → ℂ))) := by
  have he := hL (φ.toLp 2 volume)
  rw [SchwartzMap.toLp_fourier_eq] at he
  have hh : ⇑(𝓕 (L (φ.toLp 2 volume)) : Y d) =ᵐ[volume]
      (cone v).indicator (𝓕 (φ : Euclid d → ℂ)) := by
    refine he.trans ?_
    rw [← SchwartzMap.fourier_coe]
    filter_upwards [(𝓕 φ).coeFn_toLp 2 volume] with x hx
    by_cases h : x ∈ cone v <;> simp [h,hx]
  have hi : Integrable (𝓕 (φ : Euclid d → ℂ)) := (𝓕 φ).integrable
  have hm := inverse_ae hh (hi.indicator (meas v))
  rw [FourierTransform.fourierInv_fourier_eq] at hm
  exact hm

theorem dyadic_op (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {v : Euclid d} {L : Y d →L[ℂ] Y d}, Projection v L →
      ∀ (f : Y d) (g : Z d (2^(n+1))), ⇑f =ᵐ[volume] g →
      eLpNorm (L f) (lpIndex (2^(n+1))) volume ≤ ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨C,hC,H⟩ := dyadic n
  have hp : (2:ℝ) ≤ 2^(n+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨C,hC,?_⟩
  intro d v L hL
  refine eu_bound hp hC.le (fun φ => ?_)
  have hf : Nice (𝓕 (φ : Euclid d → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact ⟨(𝓕 φ).integrable,_, (𝓕 φ).norm_le_seminorm ℝ⟩
  have hb := H d v _ hf
  rw [φ.continuous.fourierInv_fourier_eq φ.integrable hf.1] at hb
  have he := projection_test hL φ
  refine ⟨?_, ((hf.restrict (meas v)).mem_inv hp).ae_eq he.symm⟩
  rw [N,eLpNorm_congr_ae he,SchwartzMap.norm_toLp]
  exact hb

theorem pt_maps (d : ℕ) :
    ∃ (E : X d 2 →L[ℂ] Y d) (P : Y d →L[ℂ] X d 2),
      (∀ f, ⇑(E f) =ᵐ[volume] ⇑f ∘ toPt d) ∧
      (∀ g, ⇑(P g) =ᵐ[volume] ⇑g ∘ toEu d) := by
  suffices h : ∀ (a : ℝ≥0∞) [Fact (1 ≤ a)], a = 2 →
      ∃ (E : Lp ℂ a (volume : Measure (Point d)) →L[ℂ] Y d)
        (P : Y d →L[ℂ] Lp ℂ a (volume : Measure (Point d))),
        (∀ f, ⇑(E f) =ᵐ[volume] ⇑f ∘ toPt d) ∧
        (∀ g, ⇑(P g) =ᵐ[volume] ⇑g ∘ toEu d) from h _ Heat.lp_two
  intro a _ ha
  subst a
  exact ⟨(Lp.compMeasurePreservingₗᵢ ℂ _ (ptMP d)).toContinuousLinearMap,
    (Lp.compMeasurePreservingₗᵢ ℂ _ (euMP d)).toContinuousLinearMap,
    fun f => Lp.coeFn_compMeasurePreserving f (ptMP d),
    fun g => Lp.coeFn_compMeasurePreserving g (euMP d)⟩

def Bound (R : ColumnCalc.End d 2) (p q C : ℝ) : Prop :=
  ∀ (f g : X d 2) (a : X d p) (b : X d q), ⇑f =ᵐ[volume] a → ⇑g =ᵐ[volume] b →
    ‖pairing d Real.HolderConjugate.two_two (R f) g‖ ≤ C * ‖a‖ * ‖b‖

theorem dyadic_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (v : Euclid d) (L : Y d →L[ℂ] Y d), Projection v L →
      ∀ (E : X d 2 →L[ℂ] Y d) (P : Y d →L[ℂ] X d 2),
      (∀ f, ⇑(E f) =ᵐ[volume] ⇑f ∘ toPt d) →
      (∀ g, ⇑(P g) =ᵐ[volume] ⇑g ∘ toEu d) →
      ∀ q : ℝ, Real.HolderConjugate (2^(n+1)) q →
        Bound (P.comp (L.comp E)) (2^(n+1)) q C := by
  obtain ⟨C,hC,H⟩ := dyadic_op n
  refine ⟨C,hC,?_⟩
  intro d v L hL E P hE hP q hq f g a b ha hb
  let e := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := lpIndex (2^(n+1))) ℂ _ (ptMP d)
  have he : ⇑(E f) =ᵐ[volume] e a :=
    (hE f).trans (((ptMP d).quasiMeasurePreserving.ae_eq_comp ha).trans
      (Lp.coeFn_compMeasurePreserving a (ptMP d)).symm)
  have hl := H hL (E f) (e a) he
  rw [e.norm_map] at hl
  have hh : MemLp (L (E f)) (lpIndex (2^(n+1))) volume := hl.trans_lt ENNReal.ofReal_lt_top
  let u := (hh.comp_measurePreserving (euMP d)).toLp _
  have hu : ⇑(P (L (E f))) =ᵐ[volume] u :=
    (hP _).trans (hh.comp_measurePreserving (euMP d)).coeFn_toLp.symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pairing_congr Real.HolderConjugate.two_two hq hu hb]
  refine (pairing_le hq u b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Lp.norm_def,eLpNorm_congr_ae (hh.comp_measurePreserving (euMP d)).coeFn_toLp,
    eLpNorm_comp_measurePreserving hh.aestronglyMeasurable (euMP d)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal (by positivity))

end PilotLean.B.Cone
end

noncomputable section
namespace PilotLean.B.Cone
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc
open scoped ENNReal FourierTransform SchwartzMap Topology ContDiff Convolution RealInnerProductSpace
open Complex.HadamardThreeLines
variable {d : ℕ} {p q r s u v : ℝ} {R : ColumnCalc.End d 2}

theorem endpoint {a b C : ℝ} (hpr : Real.HolderConjugate p r)
    (hab : Real.HolderConjugate a b) (hU : Bound R a b C)
    {f : Simple d p} {g : Simple d r} {F G : ℂ → X d 2}
    (hf : General.OnCurve f u q F) (hg : General.OnCurve g v s G)
    {z : ℂ} (hz : (General.beta p u q z).re = p / a) (hz' : (General.beta r v s z).re = r / b) :
    ‖pairing d Real.HolderConjugate.two_two (R (F z)) (G z)‖ ≤
      C * ‖(f : X d p)‖ ^ (p / a) * ‖(g : X d r)‖ ^ (r / b) := by
  obtain ⟨F', _, hF'⟩ := curve_exists f a _ (General.beta_diff p u q)
  obtain ⟨G', _, hG'⟩ := curve_exists g b _ (General.beta_diff r v s)
  have he := hU (F z) (G z) (F' z) (G' z) ((hf z).trans (hF' z).symm)
    ((hg z).trans (hG' z).symm)
  rw [General.curve_norm (u := u) (q := q) (f := f) (F := F') hF'
    (Real.holderConjugate_iff.mp hpr).1 (Real.holderConjugate_iff.mp hab).1 hz,
    General.curve_norm (u := v) (q := s) (f := g) (F := G') hG'
    (Real.holderConjugate_iff.mp hpr.symm).1 (Real.holderConjugate_iff.mp hab.symm).1 hz'] at he
  exact he

theorem center {f : Simple d p} {F : ℂ → X d 2} (hf : General.OnCurve f u q F)
    (hp : 1 < p) {θ : ℝ} (he : 1 / p = (1-θ) / u + θ / q)
    {x : X d 2} (hx : ⇑x =ᵐ[volume] (f : X d p)) : F θ = x := by
  apply Lp.ext
  filter_upwards [hf θ,hx] with x h h'
  rw [h, General.beta_mid hp he, h']
  simp [twist]

theorem interpolate_simple {θ A B : ℝ} (hpr : Real.HolderConjugate p r)
    (hqs : Real.HolderConjugate q s) (huv : Real.HolderConjugate u v) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (he : 1 / p = (1-θ) / u + θ / q)
    (ha : 0 < A) (hb : 0 < B) (hu : Bound R u v A) (hv : Bound R q s B)
    (f : Simple d p) (g : Simple d r) (x y : X d 2)
    (hx : ⇑x =ᵐ[volume] (f : X d p)) (hy : ⇑y =ᵐ[volume] (g : X d r)) :
    ‖pairing d Real.HolderConjugate.two_two (R x) y‖ ≤
      A ^ (1-θ) * B ^ θ * ‖(f : X d p)‖ * ‖(g : X d r)‖ := by
  have hp := (Real.holderConjugate_iff.mp hpr).1
  have hr := (Real.holderConjugate_iff.mp hpr.symm).1
  have he' := General.dual_parameters hpr hqs huv he
  obtain ⟨F, hdF, hf⟩ := curve_exists f 2 _ (General.beta_diff p u q)
  obtain ⟨G, hdG, hg⟩ := curve_exists g 2 _ (General.beta_diff r v s)
  change General.OnCurve f u q F at hf
  change General.OnCurve g v s G at hg
  let H := fun z => pairing d Real.HolderConjugate.two_two (R (F z)) (G z)
  have hd : Differentiable ℂ H :=
    ((pairing d Real.HolderConjugate.two_two).differentiable.comp (R.differentiable.comp hdF)).clm_apply hdG
  have hbounded : BddAbove ((norm ∘ H) '' verticalClosedStrip 0 1) := by
    obtain ⟨C, hC, hF⟩ := General.curve_bdd hf hdF
    obtain ⟨D, _, hG⟩ := General.curve_bdd hg hdG
    refine ⟨‖R‖ * C * D, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (pairing_le Real.HolderConjugate.two_two _ _).trans ?_
    exact mul_le_mul ((R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hF z hz) (norm_nonneg _))) (hG z hz)
      (norm_nonneg _) (by positivity)
  have hleft : ∀ z ∈ Complex.re ⁻¹' {0}, ‖H z‖ ≤
      A * ‖(f : X d p)‖ ^ (p / u) * ‖(g : X d r)‖ ^ (r / v) := by
    intro z hz
    change z.re = 0 at hz
    exact endpoint hpr huv hu hf hg
      (by rw [General.beta_re, hz]; ring) (by rw [General.beta_re, hz]; ring)
  have hright : ∀ z ∈ Complex.re ⁻¹' {1}, ‖H z‖ ≤
      B * ‖(f : X d p)‖ ^ (p / q) * ‖(g : X d r)‖ ^ (r / s) := by
    intro z hz
    change z.re = 1 at hz
    exact endpoint hpr hqs hv hf hg
      (by rw [General.beta_re, hz]; ring) (by rw [General.beta_re, hz]; ring)
  have hm : (θ : ℂ) ∈ verticalClosedStrip 0 1 := ⟨hθ, hθ'⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' H hm hd.diffContOnCl
    hbounded hleft hright
  dsimp only [H, Complex.ofReal_re] at h
  rw [center hf hp he hx, center hg hr he' hy,
      General.power_mix hp hr ha.le hb.le (norm_nonneg _) (norm_nonneg _) he he'] at h
  exact h

theorem paired_simple {p : ℝ} (f : X d 2) (g : X d p) (h : ⇑f =ᵐ[volume] g) :
    ∃ (F : ℕ → X d 2) (G : ℕ → Simple d p), Tendsto F atTop (𝓝 f) ∧
      Tendsto (fun n => (G n : X d p)) atTop (𝓝 g) ∧
      ∀ n, ⇑(F n) =ᵐ[volume] (G n : X d p) := by
  let a := (Lp.stronglyMeasurable f).measurable
  let u := fun n => SimpleFunc.approxOn f a (Set.range f ∪ {0}) 0 (by simp) n
  have hp := (Lp.memLp g).ae_eq h.symm
  have hf := Lp.memLp f
  let m := SimpleFunc.memLp_approxOn_range a hf
  let n' := SimpleFunc.memLp_approxOn_range a hp
  refine ⟨fun n => (m n).toLp _,fun n => (u n).toLp (n' n),?_,?_,?_⟩
  · have hh : hf.toLp _ = f := Lp.ext hf.coeFn_toLp
    have hh' := SimpleFunc.tendsto_approxOn_range_Lp (finite_index 2) a hf
    rw [hh] at hh'
    exact hh'
  · have hh : hp.toLp _ = g := Lp.ext (hp.coeFn_toLp.trans h)
    rw [← hh]
    exact SimpleFunc.tendsto_approxOn_range_Lp (finite_index p) a hp
  · intro n
    exact (m n).coeFn_toLp.trans (n' n).coeFn_toLp.symm

theorem interpolate {θ A B : ℝ} (hpr : Real.HolderConjugate p r)
    (hqs : Real.HolderConjugate q s) (huv : Real.HolderConjugate u v) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (he : 1 / p = (1-θ) / u + θ / q)
    (ha : 0 < A) (hb : 0 < B) (hu : Bound R u v A) (hv : Bound R q s B) :
    Bound R p r (A^(1-θ) * B^θ) := by
  intro x y f g ex ey
  obtain ⟨X₁,F,hx,hf,hF⟩ := paired_simple x f ex
  obtain ⟨Y₁,G,hy,hg,hG⟩ := paired_simple y g ey
  have hc : Continuous (fun z : X d 2 × X d 2 => pairing d Real.HolderConjugate.two_two (R z.1) z.2) :=
    ((pairing d Real.HolderConjugate.two_two).continuous.comp
      (R.continuous.comp continuous_fst)).clm_apply continuous_snd
  have ht := hc.continuousAt.tendsto.comp (hx.prodMk_nhds hy)
  exact le_of_tendsto_of_tendsto ht.norm ((tendsto_const_nhds.mul hf.norm).mul hg.norm)
    (Eventually.of_forall fun n => interpolate_simple hpr hqs huv hθ hθ' he ha hb hu hv
      (F n) (G n) (X₁ n) (Y₁ n) (hF n) (hG n))
theorem general_bound (hqp : Real.HolderConjugate q p) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (v : Euclid d) (L : Y d →L[ℂ] Y d), Projection v L →
      ∀ (E : X d 2 →L[ℂ] Y d) (P : Y d →L[ℂ] X d 2),
      (∀ f, ⇑(E f) =ᵐ[volume] ⇑f ∘ toPt d) →
      (∀ g, ⇑(P g) =ᵐ[volume] ⇑g ∘ toEu d) →
      Bound (P.comp (L.comp E)) q p C := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt q (by norm_num : (1:ℝ) < 2)
  let r : ℝ := 2^(n+1)
  have hr : q < r := hn.trans_le (by rw [show r = 2^(n+1) from rfl,pow_succ]; linarith)
  have hr' : (1:ℝ) < 2^(n+1) := by change 1 < r; linarith
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hp : 0 < 1 / 2 - 1/r :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  let θ := (1/2 - 1/q)/(1/2 - 1/r)
  have ht : 0 ≤ θ := div_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq)) hp.le
  have ht' : θ ≤ 1 := (div_le_one hp).mpr
    (sub_le_sub_left (one_div_le_one_div_of_le hq0 hr.le) _)
  have he : 1 / q = (1-θ)/2 + θ/r := by
    have hu : θ*(1/2-1/r)=1/2-1/q := div_mul_cancel₀ _ hp.ne'
    linear_combination hu
  obtain ⟨C,hC,H⟩ := dyadic_bound n
  obtain ⟨B,hB,K⟩ := dyadic_bound 0
  rw [zero_add,pow_one] at K
  refine ⟨B^(1-θ) * C^θ, by positivity, ?_⟩
  intro d v L hl E P hE hP
  exact interpolate hqp (Real.HolderConjugate.conjExponent hr') Real.HolderConjugate.two_two
    ht ht' he hB hC (K v L hl E P hE hP 2 Real.HolderConjugate.two_two)
    (H v L hl E P hE hP _ (Real.HolderConjugate.conjExponent hr'))

theorem transpose {F G : Euclid d → ℂ} (hF : Integrable F) (hG : Integrable G) :
    (∫ ξ, F ξ * 𝓕 G ξ) = ∫ x, 𝓕⁻ F x * G (-x) := by
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner hF hG
  rw [flip_innerₗ] at he
  rw [← show (∫ x, 𝓕 F x * G x) = ∫ ξ, F ξ * 𝓕 G ξ from he]
  rw [← integral_neg_eq_self (fun x => 𝓕 F x * G x)]
  simp_rw [Real.fourierInv_eq_fourier_neg]

theorem x_model {r : ℝ} {F : Euclid d → ℂ} (hf : MemLp F (lpIndex r) volume) :
    ∃ a : X d r, ⇑a =ᵐ[volume] F ∘ toEu d ∧ ‖a‖ = N r F := by
  let h := hf.comp_measurePreserving (euMP d)
  refine ⟨h.toLp _,h.coeFn_toLp,?_⟩
  rw [Lp.norm_def,eLpNorm_congr_ae h.coeFn_toLp,
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (euMP d),N]

theorem model_pair {F G : Euclid d → ℂ} {f g : X d 2}
    (hf : ⇑f =ᵐ[volume] F ∘ toEu d) (hg : ⇑g =ᵐ[volume] G ∘ toEu d) :
    pairing d Real.HolderConjugate.two_two f g = ∫ x, F x * G x := by
  have he : MeasurableEmbedding (toEu d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph.measurableEmbedding
  rw [pairing_integral, ← (euMP d).integral_comp he (fun x => F x * G x)]
  exact integral_congr_ae (hf.mul hg)

theorem half_bound (hqp : Real.HolderConjugate q p) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (v : Euclid d) (F G : Euclid d → ℂ),
      Nice F → Nice G → MemLp G (lpIndex p) volume →
      ‖∫ ξ, (cone v).indicator F ξ * 𝓕 G ξ‖ ≤ C * N q (𝓕⁻ F) * N p G := by
  obtain ⟨C,hC,H⟩ := general_bound hqp hq
  refine ⟨C,hC,?_⟩
  intro d v F G hF hG hg
  obtain ⟨L,hL⟩ := projection v
  obtain ⟨E,P,hE,hP⟩ := pt_maps d
  let Q := fun x => G (-x)
  have hn := Measure.measurePreserving_neg (volume : Measure (Euclid d))
  have hq' := hF.mem_inv (p := 2) le_rfl
  have hq'' := hF.mem_inv hq
  have h2 : MemLp Q (lpIndex 2) volume := by
    rw [Heat.lp_two]
    exact hG.mem.comp_measurePreserving hn
  obtain ⟨x,hx,_⟩ := x_model hq'
  obtain ⟨a,ha,ha'⟩ := x_model hq''
  obtain ⟨y,hy,_⟩ := x_model h2
  obtain ⟨b,hb,hb'⟩ := x_model (hg.comp_measurePreserving hn)
  have hz := H v L hL E P hE hP x y a b (hx.trans ha.symm) (hy.trans hb.symm)
  let w : Y d := hF.mem.toLp _
  have hw : ⇑w =ᵐ[volume] F := hF.mem.coeFn_toLp
  have he : E x = (𝓕⁻ w : Y d) := by
    apply Lp.ext
    refine (hE x).trans (((ptMP d).quasiMeasurePreserving.ae_eq_comp hx).trans ?_)
    exact (inverse_ae hw hF.1).symm
  have hf : ⇑(𝓕 (L (E x)) : Y d) =ᵐ[volume] (cone v).indicator F := by
    refine (hL _).trans ?_
    rw [he,FourierTransform.fourier_fourierInv_eq]
    filter_upwards [hw] with z h
    by_cases hz : z ∈ cone v <;> simp [hz,h]
  have hi := hF.1.indicator (meas v)
  have hr := inverse_ae hf hi
  rw [FourierTransform.fourierInv_fourier_eq] at hr
  have he' := (hP (L (E x))).trans ((euMP d).quasiMeasurePreserving.ae_eq_comp hr)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,model_pair he' hy,ha',hb'
    ] at hz
  unfold N at hz
  rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hn] at hz
  rw [transpose hi hG.1]
  exact hz

end PilotLean.B.Cone
end
