module

public import Unconditional.Proofs.Rotations
public import Unconditional.Proofs.DiagonalDuality

@[expose] public section

/-! Riesz comparison for the convolution model, in both directions. -/

noncomputable section
namespace PilotLean.B.Model
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc Cone Rotate Finset
open scoped ENNReal FourierTransform SchwartzMap Topology RealInnerProductSpace
variable {d : ℕ} {p q : ℝ} {T : Rep} {m : Sym d}

set_option maxHeartbeats 560000 in
theorem test_symbol (h : KernelAction T) (hq : 1 < q) {m : Sym d} (hm : KernelSpan m)
    (f : 𝓢(Euclid d, ℂ)) (a : X d q) (ha : ⇑a =ᵐ[volume] f ∘ toEu d) :
    ∃ g : Euclid d → ℂ, Continuous g ∧ Integrable g ∧
      ⇑(T d q m a) =ᵐ[volume] g ∘ toEu d ∧
      ∀ ξ : Euclid d, 𝓕 g ξ = m (toPt d ξ) * 𝓕 (f : Euclid d → ℂ) ξ := by
  induction hm with
  | kernel μ z b m hz hb hw =>
    obtain ⟨hc, hi, he⟩ := weighted_transform hz hb hw f
    refine ⟨_, hc, hi, ?_, he⟩
    refine (h d q hq _ μ z b m hz hb hw a (f ∘ toEu d) ha).trans ?_
    exact ae_of_all _ fun x => by
      simp only [Function.comp_apply, toEu, WithLp.equiv_symm_apply, WithLp.toLp_sub]
  | sub _ _ ih ih' =>
    obtain ⟨g, hg, hi, he, hf⟩ := ih
    obtain ⟨k, hk, hj, he', hf'⟩ := ih'
    refine ⟨g-k, hg.sub hk, hi.sub hj, ?_, ?_⟩
    · rw [map_sub, sub_apply]
      exact (Lp.coeFn_sub _ _).trans (he.sub he')
    · have hs : 𝓕 (g + -k) = 𝓕 g + 𝓕 (-k) :=
        VectorFourier.fourierIntegral_add (e := Real.fourierChar) (L := innerₗ (Euclid d))
          Real.continuous_fourierChar (by exact continuous_fst.inner continuous_snd) hi hj.neg
      intro ξ
      have hn : 𝓕 (-k) ξ = -𝓕 k ξ := by
        simp [Real.fourier_eq', integral_neg]
      rw [sub_eq_add_neg g k, hs, Pi.add_apply, hn, hf, hf', Pi.sub_apply, sub_mul, sub_eq_add_neg]
  | smul v _ ih =>
    obtain ⟨g,hg,hi,he,hf⟩ := ih
    refine ⟨v • g, hg.const_smul v, hi.smul v, ?_, ?_⟩
    · rw [map_smul, smul_apply]
      exact (Lp.coeFn_smul _ _).trans (he.const_smul v)
    · intro ξ
      rw [Pi.smul_apply, Complex.real_smul, mul_assoc, ← hf, Real.fourier_eq',
        Real.fourier_eq', ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring

theorem bounded_kernel (hm : KernelSpan m) : ∃ K : ℝ, ∀ ξ, ‖m ξ‖ ≤ K := by
  induction hm with
  | kernel μ z b m _ _ hw =>
    refine ⟨∫ y, ‖b y‖ ∂μ, fun ξ => ?_⟩
    rw [← hw]
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  | sub _ _ ih ih' =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨L,hL⟩ := ih'
    exact ⟨K+L, fun ξ => (norm_sub_le _ _).trans (add_le_add (hK ξ) (hL ξ))⟩
  | smul v _ ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨‖v‖*K, fun ξ => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hK ξ) (norm_nonneg _)

def test (p : ℝ) (f : 𝓢(Euclid d, ℂ)) : X d p :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (euMP d) (f.toLp (lpIndex p) volume)

theorem test_ae (p : ℝ) (f : 𝓢(Euclid d, ℂ)) : ⇑(test p f) =ᵐ[volume] f ∘ toEu d :=
  (Lp.coeFn_compMeasurePreserving (f.toLp (lpIndex p) volume) (euMP d)).trans
    ((euMP d).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp _ volume))

theorem test_norm (p : ℝ) (f : 𝓢(Euclid d, ℂ)) :
    ‖test p f‖ = N p (f : Euclid d → ℂ) := by
  rw [test,LinearIsometry.norm_map,SchwartzMap.norm_toLp,N]

theorem index_finite (p : ℝ) : lpIndex p ≠ ∞ := by
  unfold lpIndex
  exact (max_lt (by simp) ENNReal.ofReal_lt_top).ne

theorem test_dense (d : ℕ) (p : ℝ) : DenseRange (test (d := d) p) := by
  let L : Z d p →ₗᵢ[ℂ] X d p := Lp.compMeasurePreservingₗᵢ ℂ _ (euMP d)
  have he : Function.Surjective L := by
    intro g
    refine ⟨Lp.compMeasurePreserving _ (ptMP d) g, Lp.ext ?_⟩
    exact (Lp.coeFn_compMeasurePreserving _ (euMP d)).trans
      ((euMP d).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g (ptMP d)))
  exact he.denseRange.comp
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure (Euclid d)))
      (index_finite p)) L.continuous

theorem vector_norm {ι : Type} [Fintype ι] (u : ι → X d p) :
    ‖vectorLp u‖ = (eLpNorm (asVector u) (lpIndex p) volume).toReal := by
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (asVector_memLp u).coeFn_toLp)

theorem vector_univ (u : Fin d → X d p) :
    ‖vectorLp (fun j : (univ : Finset (Fin d)) => u j.val)‖ = ‖vectorLp u‖ := by
  rw [vector_norm,vector_norm]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (asVector_memLp (fun j : (univ : Finset (Fin d)) => u j.val)).aestronglyMeasurable
    (asVector_memLp u).aestronglyMeasurable ?_)
  refine ae_of_all _ fun x => ?_
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_attach univ (fun j => ‖u j x‖ ^ 2))

theorem assemble_model {a : Fin d → Euclid d → ℂ} {u : Fin d → X d p}
    (hu : ∀ j, ⇑(u j) =ᵐ[volume] a j ∘ toEu d) :
    MemLp (assemble a) (lpIndex p) volume ∧ N p (assemble a) = ‖vectorLp u‖ := by
  have he : asVector u =ᵐ[volume] assemble a ∘ toEu d := by
    filter_upwards [ae_all_iff.mpr hu] with x hx
    exact PiLp.ext hx
  have hm := (asVector_memLp u).ae_eq he
  refine ⟨hm.comp_measurePreserving (ptMP d),?_⟩
  rw [vector_norm,eLpNorm_congr_ae he]
  exact (congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (ptMP d)))

theorem vector_cont (d : ℕ) (p : ℝ) :
    Continuous (vectorLp (ι := Fin d) (q := lpIndex p) (μ := (volume : Measure (Point d)))) := by
  let L := vectorLp (ι := Fin d) (q := lpIndex p) (μ := (volume : Measure (Point d)))
  refine (L.mkContinuous (d : ℝ) ?_).continuous
  intro u
  unfold L
  rw [vector_norm]
  let g := fun j x => ‖u j x‖
  have he : eLpNorm (asVector u) (lpIndex p) volume ≤ ∑ j, eLpNorm (g j) (lpIndex p) volume := by
    apply le_trans _ (eLpNorm_sum_le (by exact Fact.out))
    refine eLpNorm_mono_ae (asVector_memLp u).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    unfold g
    rw [EuclideanSpace.norm_eq,Finset.sum_apply, Real.norm_of_nonneg
      (sum_nonneg fun _ _ => norm_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => norm_nonneg _,
      sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
  have h : ∀ j, eLpNorm (g j) (lpIndex p) volume ≠ ∞ := fun j =>
    (Lp.memLp (u j)).norm.eLpNorm_ne_top
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => h i) he).trans ?_
  rw [ENNReal.toReal_sum (fun i _ => h i),show (d : ℝ) * ‖u‖ = ∑ _ : Fin d, ‖u‖ by simp]
  apply sum_le_sum
  intro i _
  rw [show eLpNorm (g i) (lpIndex p) volume = eLpNorm (u i) (lpIndex p) volume from
    eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
  exact norm_le_pi_norm u i

theorem V_nonneg {n : Arr d} {K : ℝ} (h : V T q univ n K) : 0 ≤ K := by
  let s := Metric.ball (0 : Point d) 1
  have hs : IsOpen s := Metric.isOpen_ball
  have hr : 0 < (volume : Measure (Point d)) s :=
    hs.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)
  have ht : (volume : Measure (Point d)) s ≠ ∞ := measure_ball_lt_top.ne
  let v : X d q := indicatorConstLp _ hs.measurableSet ht (1 : ℂ)
  have hv : 0 < ‖v‖ := by
    have hq : lpIndex q ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    unfold v
    rw [norm_indicatorConstLp hq (index_finite q),measureReal_def]
    exact mul_pos (by simp) (Real.rpow_pos_of_pos (ENNReal.toReal_pos hr.ne' ht) _)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h v)) hv

def Good (F : Euclid d → ℂ) : Prop :=
  Continuous F ∧ Integrable F ∧ Integrable (𝓕 F)

theorem good_schwartz (f : 𝓢(Euclid d, ℂ)) : Good (f : Euclid d → ℂ) :=
  ⟨f.continuous, f.integrable, (𝓕 f).integrable⟩

theorem nice_schwartz (f : 𝓢(Euclid d, ℂ)) : Nice (f : Euclid d → ℂ) :=
  ⟨f.integrable, _, fun x => f.norm_le_seminorm ℝ x⟩

theorem Good.nice {F : Euclid d → ℂ} (h : Good F) : Nice (𝓕 F) :=
  ⟨h.2.2, _, VectorFourier.norm_fourierIntegral_le_integral_norm
    Real.fourierChar volume (innerₗ (Euclid d)) F⟩

theorem Good.inv {F : Euclid d → ℂ} (h : Good F) : 𝓕⁻ (𝓕 F) = F :=
  h.1.fourierInv_fourier_eq h.2.1 h.2.2

theorem T_model (ht : KernelAction T) (hq : 1 < q) (hm : FiniteSymbol m)
    (f : 𝓢(Euclid d, ℂ)) :
    ∃ F : Euclid d → ℂ, Good F ∧ ⇑(T d q m (test q f)) =ᵐ[volume] F ∘ toEu d ∧
      ∀ ξ, 𝓕 F ξ = m (toPt d ξ) * 𝓕 (f : Euclid d → ℂ) ξ := by
  obtain ⟨F,hc,hi,he,hF⟩ := test_symbol ht hq (finite_in_kernelSpan hm) _ _ (test_ae q f)
  obtain ⟨K,hK⟩ := bounded_kernel (finite_in_kernelSpan hm)
  exact ⟨F, ⟨hc,hi,(Heat.domination (f := f) hK hi (ae_of_all _ hF)).1⟩,he,hF⟩

theorem U_model {U : MultiplierOp d (lpIndex p)} (hu : HasSymbol U m)
    (g : 𝓢(Euclid d, ℂ)) :
    ∃ G : Euclid d → ℂ, Nice G ∧ ⇑(U (g.toLp _ volume)) =ᵐ[volume] G ∧
      ∀ᵐ ξ, 𝓕 G ξ = m (toPt d ξ) * 𝓕 (g : Euclid d → ℂ) ξ := by
  obtain ⟨G,_,hi,he,hb,hF⟩ := hu g
  exact ⟨G, ⟨hi,hb⟩,he,hF⟩

theorem mix_integrable {a : Fin d → Euclid d → ℂ} (ha : ∀ j, Integrable (a j)) (z : Point d) :
    Integrable (mix a z) :=
  integrable_finsetSum _ (fun j _ => (ha j).const_mul (z j : ℂ))

theorem mix_nice {a : Fin d → Euclid d → ℂ} (ha : ∀ j, Nice (a j)) (z : Point d) :
    Nice (mix a z) := by
  choose B hB using fun j => (ha j).2
  refine ⟨mix_integrable (fun j => (ha j).1) z, ∑ j, ‖(z j : ℂ)‖ * B j, fun x => ?_⟩
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hB j x) (norm_nonneg _))

theorem fourier_mix {a : Fin d → Euclid d → ℂ} (ha : ∀ j, Integrable (a j)) (z : Point d) :
    𝓕 (mix a z) = mix (fun j => 𝓕 (a j)) z := by
  ext ξ
  let e (x : Euclid d) := Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hi (j : Fin d) : Integrable (fun x => (z j : ℂ) * (e x * a j x)) := by
    refine Integrable.const_mul ?_ _
    apply (ha j).mono (he.aestronglyMeasurable.mul (ha j).1)
    exact ae_of_all _ fun x => by
      simp only [Pi.mul_apply, norm_mul, show ‖e x‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
        one_mul, le_refl]
  rw [Real.fourier_eq']
  change (∫ x, e x * (∑ j, (z j : ℂ) * a j x)) = _
  simp_rw [Finset.mul_sum,mul_left_comm (e _) (↑(z _))]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact sum_congr rfl fun j _ => by dsimp only; rw [integral_const_mul,Real.fourier_eq']; rfl

theorem mix_good {a : Fin d → Euclid d → ℂ} (ha : ∀ j, Good (a j)) (z : Point d) :
    Good (mix a z) := by
  have hi : ∀ j, Integrable (a j) := fun j => (ha j).2.1
  refine ⟨continuous_finsetSum _ fun j _ => continuous_const.mul (ha j).1, mix_integrable hi z,?_⟩
  rw [fourier_mix hi]
  exact mix_integrable (fun j => (ha j).2.2) z

theorem mix_ae {a : Fin d → Euclid d → ℂ} {u : Fin d → Z d p}
    (hu : ∀ j, ⇑(u j) =ᵐ[volume] a j) (z : Point d) :
    ⇑(∑ j, (z j : ℂ) • u j) =ᵐ[volume] mix a z := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h : ∀ᵐ x ∂volume, ∀ j, ((z j : ℂ) • u j) x = (z j : ℂ) * a j x :=
    ae_all_iff.mpr fun j => (Lp.coeFn_smul _ _).trans ((hu j).const_smul (z j : ℂ))
  filter_upwards [h] with x hx
  rw [Finset.sum_apply]
  exact sum_congr rfl fun j _ => hx j

theorem mix_U {a G : Fin d → Euclid d → ℂ} {u : Fin d → Z d p}
    (U : MultiplierOp d (lpIndex p)) (hu : ∀ j, ⇑(u j) =ᵐ[volume] a j)
    (hG : ∀ j, ⇑(U (u j)) =ᵐ[volume] G j) (z : Point d) :
    MemLp (mix G z) (lpIndex p) volume ∧ N p (mix G z) ≤ ‖U‖ * N p (mix a z) := by
  let v := ∑ j, (z j : ℂ) • u j
  have he : ⇑(U v) =ᵐ[volume] mix G z := by
    unfold v
    rw [map_sum]
    simp only [map_smul]
    exact mix_ae hG z
  refine ⟨(Lp.memLp _).ae_eq he,?_⟩
  have h := U.le_opNorm v
  unfold v at he h
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae he,eLpNorm_congr_ae (mix_ae hu z)] at h
  exact h

theorem product_int {F G : Euclid d → ℂ} (hF : Good F) (hG : Integrable G) :
    Integrable (fun ξ => 𝓕 F ξ * 𝓕 G ξ) := by
  have hc : Continuous (𝓕 G) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hG
  refine (hF.2.2.norm.mul_const (∫ x, ‖G x‖)).mono' (hF.2.2.1.mul hc.aestronglyMeasurable) ?_
  exact ae_of_all _ fun ξ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ (Euclid d)) G ξ) (norm_nonneg _)

theorem flip_model {F G : Euclid d → ℂ} {f : X d q} {g : X d p}
    (hf : ⇑f =ᵐ[volume] F ∘ toEu d) (hg : ⇑g =ᵐ[volume] G ∘ toEu d)
    (hF : Good F) (hG : Integrable G) :
    Dual.flipPair f g = ∫ ξ, 𝓕 F ξ * 𝓕 G ξ := by
  rw [Cone.transpose hF.2.2 hG,hF.inv]
  have he : MeasurableEmbedding (toEu d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph.measurableEmbedding
  rw [Dual.flipPair, ← (euMP d).integral_comp he (fun x => F x * G (-x))]
  refine integral_congr_ae ?_
  filter_upwards [hf,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hg] with x hx hx'
  rw [hx,hx']
  rfl

def reflect (d : ℕ) (p : ℝ) : X d p →ₗᵢ[ℂ] X d p :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (Measure.measurePreserving_neg volume)

theorem flip_eq (h : Real.HolderConjugate q p) (f : X d q) (g : X d p) :
    Dual.flipPair f g = pairing d h f (reflect d p g) := by
  rw [pairing_integral,Dual.flipPair]
  have he : ⇑(reflect d p g) =ᵐ[volume] fun x => g (-x) :=
    Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg volume)
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem flip_estimate (h : Real.HolderConjugate q p) {g : X d p} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ f : 𝓢(Euclid d, ℂ), ‖Dual.flipPair (test q f) g‖ ≤ K * ‖test q f‖) :
    ‖g‖ ≤ K := by
  rw [← (reflect d p).norm_map g]
  apply norm_of_pairing_bound h.symm _ hK
  intro t
  refine (test_dense d q).induction_on t
    (isClosed_le (pairing d h.symm _).continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro f
  rw [pairing_integral]
  specialize hb f
  rw [flip_eq h,pairing_integral] at hb
  simpa only [mul_comm] using hb

theorem vector_estimate (h : Real.HolderConjugate q p) {u : Fin d → X d q}
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ g : Fin d → 𝓢(Euclid d, ℂ),
      ‖∑ j, Dual.flipPair (u j) (test p (g j))‖ ≤ K * ‖vectorLp (fun j => test p (g j))‖) :
    ‖vectorLp u‖ ≤ K := by
  have he : ∀ g : Fin d → X d p, ‖∑ j, Dual.flipPair (u j) (g j)‖ ≤ K * ‖vectorLp g‖ := by
    intro g
    have hc : Continuous (fun w : Fin d → X d p => ∑ j, Dual.flipPair (u j) (w j)) := by
      simp_rw [flip_eq h]
      exact continuous_finsetSum _ fun j _ =>
        (pairing d h (u j)).continuous.comp ((reflect d p).continuous.comp (continuous_apply j))
    exact (DenseRange.piMap (fun _ : Fin d => test_dense d p)).induction_on g
      (isClosed_le hc.norm (continuous_const.mul (vector_cont d p).norm)) hb
  obtain ⟨r,hr,hr'⟩ := Dual.norm_axis u
  refine hr.trans (norm_of_pairing_bound h r hK ?_)
  intro t
  obtain ⟨g,hg,hg'⟩ := Dual.flip_witness h u r hr' t
  rw [← hg']
  exact (he g).trans (mul_le_mul_of_nonneg_left hg hK)

theorem V_test {n : Arr d} {K : ℝ} (hb : ∀ f : 𝓢(Euclid d, ℂ),
    ‖vectorLp (fun j => T d q (n j) (test q f))‖ ≤ K * ‖test q f‖) :
    V T q univ n K := by
  intro v
  rw [vector_univ (fun j => T d q (n j) v)]
  have hc : Continuous (fun x : X d q => vectorLp (fun j => T d q (n j) x)) :=
    (vector_cont d q).comp (continuous_pi fun j => (T d q (n j)).continuous)
  exact (test_dense d q).induction_on v
    (isClosed_le hc.norm (continuous_const.mul continuous_norm)) hb

theorem U_test {U : MultiplierOp d (lpIndex p)} (h : Real.HolderConjugate q p)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ g f : 𝓢(Euclid d, ℂ),
      ‖Dual.flipPair (test q f)
        (Lp.compMeasurePreserving _ (euMP d) (U (g.toLp _ volume)))‖ ≤
        K * ‖test p g‖ * ‖test q f‖) :
    ‖U‖ ≤ K := by
  apply U.opNorm_le_bound hK
  intro v
  refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure (Euclid d)))
    (index_finite p)).induction_on v
    (isClosed_le U.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro g
  have he := flip_estimate h (mul_nonneg hK (norm_nonneg _)) (hb g)
  rw [test,LinearIsometry.norm_map] at he
  rw [SchwartzMap.toLpCLM_apply,← (Lp.compMeasurePreservingₗᵢ ℂ _ (euMP d)).norm_map (U _)]
  exact he

end PilotLean.B.Model
end

noncomputable section
namespace PilotLean.B.Stein
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc Cone Rotate Model Finset
open scoped ENNReal FourierTransform SchwartzMap Topology RealInnerProductSpace
variable {d : ℕ} {p q C : ℝ} {T : Rep} {m : Sym d} {n : Arr d} {U : MultiplierOp d (lpIndex p)}

def Half (q p C : ℝ) : Prop :=
  ∀ (d : ℕ) (v : Euclid d) (F G : Euclid d → ℂ),
    Nice F → Nice G → MemLp G (lpIndex p) volume →
    ‖∫ ξ, (cone v).indicator F ξ * 𝓕 G ξ‖ ≤ C * N q (𝓕⁻ F) * N p G

theorem Half.apply (H : Half q p C) (v : Euclid d) {F G : Euclid d → ℂ}
    (hF : Good F) (hG : Nice G) (hg : MemLp G (lpIndex p) volume) :
    ‖∫ ξ, (cone v).indicator (fun η => 𝓕 F η * 𝓕 G η) ξ‖ ≤ C * N q F * N p G := by
  simp_rw [Set.indicator_mul_left (cone v) (𝓕 F) (𝓕 G)]
  simpa only [hF.inv] using H d v _ _ hF.nice hG hg

theorem left_vector (hq : 1 < q) (hC : 0 ≤ C) (H : Half q p C)
    {F : Fin d → Euclid d → ℂ} {u : Fin d → X d q} (hF : ∀ j, Good (F j))
    (hu : ∀ j, ⇑(u j) =ᵐ[volume] F j ∘ toEu d)
    (g : 𝓢(Euclid d, ℂ)) :
    ‖∫ ξ, ∑ j, ratio j ξ * (𝓕 (F j) ξ * 𝓕 (g : Euclid d → ℂ) ξ)‖ ≤
      C * factor q * ‖vectorLp u‖ * ‖test p g‖ := by
  obtain ⟨hm,he⟩ := assemble_model hu
  rw [← he,test_norm]
  let w (j : Fin d) (ξ : Euclid d) := 𝓕 (F j) ξ * 𝓕 (g : Euclid d → ℂ) ξ
  have hi : ∀ j, Integrable (w j) := fun j => product_int (hF j) g.integrable
  have hb (z : Point d) :
      ‖∫ ξ, (cone (toEu d z)).indicator (mix w z) ξ‖ ≤ C * N p (g : Euclid d → ℂ) * N q (mix F z) := by
    have hw : mix w z = fun ξ => 𝓕 (mix F z) ξ * 𝓕 (g : Euclid d → ℂ) ξ := by
      rw [fourier_mix (fun j => (hF j).2.1)]
      ext ξ
      simp only [mix,w,Finset.sum_mul,mul_assoc]
    rw [hw,mul_right_comm C]
    exact H.apply _ (mix_good hF z) (nice_schwartz g) (g.memLp _ _)
  have hc := mul_nonneg hC (N_nonneg p (g : Euclid d → ℂ))
  apply (rotate_bound hq hc (fun j => (hF j).1.measurable) hm hi hb).trans
  exact le_of_eq (by ring)

theorem right_vector (hp : 1 < p) (hC : 0 ≤ C) (H : Half q p C)
    (f : 𝓢(Euclid d, ℂ)) (g : Fin d → 𝓢(Euclid d, ℂ))
    {G : Fin d → Euclid d → ℂ} (hG : ∀ j, Nice (G j))
    (hu : ∀ j, ⇑(U ((g j).toLp _ volume)) =ᵐ[volume] G j) :
    ‖∫ ξ, ∑ j, ratio j ξ * (𝓕 (f : Euclid d → ℂ) ξ * 𝓕 (G j) ξ)‖ ≤
      C * factor p * ‖U‖ * ‖test q f‖ * ‖vectorLp (fun j => test p (g j))‖ := by
  let a := fun j => (g j : Euclid d → ℂ)
  obtain ⟨hm,he⟩ := assemble_model (a := a) (fun j => test_ae p (g j))
  rw [← he,test_norm]
  let w (j : Fin d) (ξ : Euclid d) := 𝓕 (f : Euclid d → ℂ) ξ * 𝓕 (G j) ξ
  have hi : ∀ j, Integrable (w j) := fun j => product_int (good_schwartz f) (hG j).1
  have hc := mul_nonneg hC (N_nonneg q (f : Euclid d → ℂ))
  have hb (z : Point d) :
      ‖∫ ξ, (cone (toEu d z)).indicator (mix w z) ξ‖ ≤
        C * N q (f : Euclid d → ℂ) * ‖U‖ * N p (mix a z) := by
    have hw : mix w z = fun ξ => 𝓕 (f : Euclid d → ℂ) ξ * 𝓕 (mix G z) ξ := by
      rw [fourier_mix (fun j => (hG j).1)]
      ext ξ
      simp only [mix,w,Finset.mul_sum,mul_left_comm]
    obtain ⟨hi',hb'⟩ := mix_U U (fun j => (g j).coeFn_toLp _ volume) hu z
    rw [hw,mul_assoc _ ‖U‖]
    exact (H.apply _ (good_schwartz f) (mix_nice hG z) hi').trans
      (mul_le_mul_of_nonneg_left hb' hc)
  apply (rotate_bound hp (mul_nonneg hc (norm_nonneg U)) (fun j => (g j).continuous.measurable)
    hm hi hb).trans
  exact le_of_eq (by ring)

def c₁ := ((2*Real.pi : ℝ) : ℂ) * Complex.I
def c₂ := -Complex.I / ((2*Real.pi : ℝ) : ℂ)

theorem first_eq (j : Fin d) (ξ : Euclid d) :
    firstRiesz j (toPt d ξ) = c₁ * ratio j ξ := by
  change ↑(2*Real.pi*ξ j) * Complex.I / ↑(len (toPt d ξ)) = _
  unfold c₁ ratio
  push_cast
  ring

theorem last_eq (j : Fin d) (ξ : Euclid d) :
    lastRiesz j (toPt d ξ) = c₂ * ratio j ξ := by
  change -(↑(ξ j) * Complex.I) / (↑(2*Real.pi) * ↑(len (toPt d ξ))) = _
  unfold c₂ ratio
  push_cast
  rw [← div_div]
  ring

theorem first_pair (hn : ∀ j ξ, n j ξ = firstRiesz j ξ * m ξ)
    {f : 𝓢(Euclid d, ℂ)} {g : Fin d → 𝓢(Euclid d, ℂ)}
    {F G : Fin d → Euclid d → ℂ}
    (hF : ∀ j, Good (F j))
    (hf : ∀ j, ⇑(T d q (n j) (test q f)) =ᵐ[volume] F j ∘ toEu d)
    (ht : ∀ j ξ, 𝓕 (F j) ξ = n j (toPt d ξ) * 𝓕 (f : Euclid d → ℂ) ξ)
    (hG : ∀ j, Nice (G j))
    (hg : ∀ j, ∀ᵐ ξ, 𝓕 (G j) ξ = m (toPt d ξ) * 𝓕 (g j : Euclid d → ℂ) ξ)
    (p : ℝ) :
    ∑ j, Dual.flipPair (T d q (n j) (test q f)) (test p (g j)) =
      c₁ * ∫ ξ, ∑ j, ratio j ξ * (𝓕 (f : Euclid d → ℂ) ξ * 𝓕 (G j) ξ) := by
  have hi (j : Fin d) : Integrable (fun ξ => ratio j ξ *
      (𝓕 (f : Euclid d → ℂ) ξ * 𝓕 (G j) ξ)) :=
    (rotate_term j _ (product_int (good_schwartz f) (hG j).1)).2.2
  rw [integral_finsetSum _ (fun j _ => hi j),Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [flip_model (hf j) (test_ae _ _) (hF j) (g j).integrable, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg j] with ξ hξ
  rw [ht,hn,first_eq,hξ]
  ring

theorem last_pair (hn : ∀ ξ, m ξ = ∑ j, lastRiesz j ξ * n j ξ)
    {f g : 𝓢(Euclid d, ℂ)} {F : Fin d → Euclid d → ℂ} {G : Euclid d → ℂ}
    (ht : ∀ j ξ, 𝓕 (F j) ξ = n j (toPt d ξ) * 𝓕 (f : Euclid d → ℂ) ξ)
    (hG : Nice G) (hu : ⇑(U (g.toLp _ volume)) =ᵐ[volume] G)
    (hg : ∀ᵐ ξ, 𝓕 G ξ = m (toPt d ξ) * 𝓕 (g : Euclid d → ℂ) ξ)
    (q : ℝ) :
    Dual.flipPair (test q f) (Lp.compMeasurePreserving _ (euMP d) (U (g.toLp _ volume))) =
      c₂ * ∫ ξ, ∑ j, ratio j ξ * (𝓕 (F j) ξ * 𝓕 (g : Euclid d → ℂ) ξ) := by
  have he := (Lp.coeFn_compMeasurePreserving (U (g.toLp _ volume)) (euMP d)).trans
    ((euMP d).quasiMeasurePreserving.ae_eq_comp hu)
  rw [flip_model (test_ae _ _) he (good_schwartz f) hG.1, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg] with ξ hξ
  rw [hξ,hn,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ht,last_eq]
  ring

theorem forward (ht : KernelAction T) (hp : 1 < p) (hq : 1 < q)
    (h : Real.HolderConjugate q p) (hC : 0 ≤ C) (H : Half q p C)
    (hu : HasSymbol U m) (hm : ∀ j, FiniteSymbol (n j))
    (hn : ∀ j ξ, n j ξ = firstRiesz j ξ * m ξ) :
    V T q univ n (‖c₁‖ * C * factor p * ‖U‖) := by
  apply V_test
  intro f
  have hp0 := factor_nonneg p
  apply vector_estimate h (by positivity)
  intro g
  choose F hF hf hFt using fun j => T_model ht hq (hm j) f
  choose G hG hg hGt using fun j => U_model hu (g j)
  rw [first_pair hn hF hf hFt hG hGt p,norm_mul]
  refine (mul_le_mul_of_nonneg_left (right_vector hp hC H f g hG hg) (norm_nonneg c₁)).trans ?_
  exact le_of_eq (by ring)

theorem backward (ht : KernelAction T) (hq : 1 < q)
    (h : Real.HolderConjugate q p) (hC : 0 ≤ C) (H : Half q p C)
    (hu : HasSymbol U m) (hm : ∀ j, FiniteSymbol (n j))
    (hn : ∀ ξ, m ξ = ∑ j, lastRiesz j ξ * n j ξ) {K : ℝ} (hK : V T q univ n K) :
    ‖U‖ ≤ ‖c₂‖ * C * factor q * K := by
  have hK0 := V_nonneg hK
  have hq0 := factor_nonneg q
  apply U_test h (by positivity)
  intro g f
  choose F hF hf hFt using fun j => T_model ht hq (hm j) f
  obtain ⟨G,hG,hg,hGt⟩ := U_model hu g
  rw [last_pair hn hFt hG hg hGt q,norm_mul]
  have hv : ‖vectorLp (fun j => T d q (n j) (test q f))‖ ≤ K * ‖test q f‖ := by
    rw [← vector_univ]
    exact hK _
  have hb := (left_vector hq hC H hF hf g).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg c₂)).trans ?_
  exact le_of_eq (by ring)

/-- Both directions of the dimension-free Riesz estimate, including d=0. -/
theorem stein : SteinRiesz := by
  intro T ht p q hp hq he
  have hq' : 1 < q := lt_of_lt_of_le (by norm_num) hq
  have h : Real.HolderConjugate q p :=
    (Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using he⟩).symm
  obtain ⟨C,hC,H⟩ := half_bound h hq
  let A := ‖c₁‖ * C * factor p
  let B := ‖c₂‖ * C * factor q
  let R := max 1 (max A B)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hA : A ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hB : B ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,hR,?_⟩
  intro d m n U hu hm
  constructor
  · intro hn x
    exact (forward ht hp hq' h hC.le H hu hm hn x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _))
  · intro hn K hK
    exact (backward ht hq' h hC.le H hu hm hn hK).trans
      (mul_le_mul_of_nonneg_right hB (V_nonneg hK))

end PilotLean.B.Stein
end
