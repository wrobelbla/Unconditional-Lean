module

public import Unconditional.Proofs.VectorInterpolation

@[expose] public section

/-! Transposition for diagonal convolution operators. -/

noncomputable section
namespace PilotLean.B.Dual
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc General
open scoped ENNReal ComplexConjugate InnerProductSpace
variable {d : ℕ} {p q : ℝ} {T : Rep} {m : Sym d}

theorem accum {E : Type} [NormedAddCommGroup E] (hp : 1 < p)
    {f : Point d → E} (hf : MemLp f (lpIndex p) volume) :
    (∫ x, ‖f x‖ ^ p) ^ (1 / p) = (eLpNorm f (lpIndex p) volume).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ p := integral_nonneg fun _ => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (nonzero_index p) (finite_index p),
    lpIndex_eq hp.le, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by positivity), one_div]

theorem holder_flip {E : Type} [NormedAddCommGroup E] (h : Real.HolderConjugate p q)
    {f g : Point d → E} (hf : MemLp f (lpIndex p) volume) (hg : MemLp g (lpIndex q) volume)
    (z : Point d) :
    (∫ x, ‖f (x-z)‖ * ‖g (-x)‖) ≤
      (eLpNorm f (lpIndex p) volume).toReal * (eLpNorm g (lpIndex q) volume).toReal := by
  have hp := (Real.holderConjugate_iff.mp h).1
  have hq := (Real.holderConjugate_iff.mp h.symm).1
  have ht : MeasurePreserving (fun x => x-z) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
  have hn := Measure.measurePreserving_neg (volume : Measure (Point d))
  rw [← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable ht, ← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hn,
    ← accum hp (hf.comp_measurePreserving ht), ← accum hq (hg.comp_measurePreserving hn)]
  rw [lpIndex_eq hp.le] at hf
  rw [lpIndex_eq hq.le] at hg
  exact integral_mul_norm_le_Lp_mul_Lq h (hf.comp_measurePreserving ht)
    (hg.comp_measurePreserving hn)

/-- Bilinear pairing invariant under transposing any convolution. -/
def flipPair (f : X d p) (g : X d q) : ℂ := ∫ x, f x * g (-x)

theorem flip_integrable (h : Real.HolderConjugate p q) (f : X d p) (g : X d q)
    (z : Point d) : Integrable (fun x => f (x-z) * g (-x)) := by
  have := index_holder h
  have ht : MeasurePreserving (fun x => x-z) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
  exact ((Lp.memLp f).comp_measurePreserving ht).integrable_mul
    ((Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_neg volume))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {z : Ω → Point d} {b : Ω → ℂ}

theorem flip_product (h : Real.HolderConjugate p q) (f : X d p) (g : X d q)
    (hz : Measurable z) (hb : Integrable b μ) :
    Integrable (Function.uncurry (fun x y => b y * f (x-z y) * g (-x)))
      (volume.prod μ) := by
  have hm : AEStronglyMeasurable (Function.uncurry (fun x y => b y * f (x-z y) * g (-x)))
      (volume.prod μ) :=
    (hb.1.comp_snd.mul ((Lp.stronglyMeasurable f).measurable.comp
      (measurable_fst.sub (hz.comp measurable_snd))).aestronglyMeasurable).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst.neg).aestronglyMeasurable
  refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ (fun y => ?_), ?_⟩
  · simpa only [mul_assoc, Function.uncurry] using (flip_integrable h f g (z y)).const_mul (b y)
  · refine (hb.norm.mul_const (‖f‖ * ‖g‖)).mono' hm.norm.prod_swap.integral_prod_right' ?_
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Function.uncurry, norm_mul, mul_assoc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (holder_flip h (Lp.memLp f) (Lp.memLp g) (z y)) (norm_nonneg _)

theorem flip_kernel (h : Real.HolderConjugate p q) (f : X d p) (g : X d q)
    (ht : KernelAction T) (hz : Measurable z) (hb : Integrable b μ)
    (hw : Weighted μ z b m) :
    flipPair (T d p m f) g = ∫ y, ∫ x, b y * f (x-z y) * g (-x) ∂volume ∂μ := by
  rw [← integral_integral_swap (flip_product h f g hz hb)]
  have he := ht d p (Real.holderConjugate_iff.mp h).1 _ μ z b m hz hb hw f f .rfl
  unfold flipPair
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, integral_mul_const]

theorem flip_sub (h : Real.HolderConjugate p q) (f f' : X d p) (g : X d q) :
    flipPair (f-f') g = flipPair f g - flipPair f' g := by
  have hi (a : X d p) : Integrable (fun x => a x * g (-x)) := by
    simpa using flip_integrable h a g 0
  unfold flipPair
  rw [← integral_sub (hi f) (hi f')]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f f'] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

theorem flip_smul (v : ℝ) (f : X d p) (g : X d q) :
    flipPair (v • f) g = v • flipPair f g := by
  unfold flipPair
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul v f] with x hx
  rw [hx, Pi.smul_apply, smul_mul_assoc]

theorem flip_symbol (h : Real.HolderConjugate p q) (f : X d p) (g : X d q)
    (ht : KernelAction T) (hm : FiniteSymbol m) :
    flipPair (T d p m f) g = flipPair (T d q m g) f := by
  have hs := finite_in_kernelSpan hm
  clear hm
  induction hs with
  | kernel μ z b m hz hb hw =>
    rw [flip_kernel h f g ht hz hb hw, flip_kernel h.symm g f ht hz hb hw]
    apply integral_congr_ae
    filter_upwards with y
    rw [← integral_sub_left_eq_self (fun x => b y * f (x-z y) * g (-x)) volume (z y)]
    apply integral_congr_ae
    filter_upwards with x
    rw [sub_right_comm, sub_self, zero_sub, neg_sub]
    ring
  | sub _ _ ih ih' =>
    rw [map_sub, map_sub, sub_apply, sub_apply, flip_sub h, flip_sub h.symm, ih, ih']
  | smul v _ ih =>
    rw [map_smul, map_smul, smul_apply, smul_apply, flip_smul, flip_smul, ih]

variable {ι : Type} [Fintype ι]

theorem flip_sum (h : Real.HolderConjugate p q) (f : ι → X d p) (g : ι → X d q) :
    ∑ i, flipPair (f i) (g i) = ∫ x, ∑ i, f i x * g i (-x) := by
  symm
  exact integral_finsetSum _ (fun i _ => by simpa using flip_integrable h (f i) (g i) 0)

theorem flip_bound (h : Real.HolderConjugate p q) (f : ι → X d p) (g : ι → X d q) :
    ‖∑ i, flipPair (f i) (g i)‖ ≤ ‖vectorLp f‖ * ‖vectorLp g‖ := by
  have := index_holder h
  have hh := holder_flip h (asVector_memLp f) (asVector_memLp g) 0
  simp only [sub_zero] at hh
  have he (r : ℝ) (u : ι → X d r) :
      ‖vectorLp u‖ = (eLpNorm (asVector u) (lpIndex r) volume).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (asVector_memLp u).coeFn_toLp)
  rw [flip_sum h, he p f, he q g]
  refine le_trans ?_ hh
  refine norm_integral_le_of_norm_le
    ((asVector_memLp f).norm.integrable_mul
      ((asVector_memLp g).comp_measurePreserving (Measure.measurePreserving_neg volume)).norm)
    (ae_of_all _ fun x => ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, EuclideanSpace.norm_eq]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖f i x‖) (fun i => ‖g i (-x)‖)

theorem direction_sum (z : H ι) :
    ∑ i, z i * conj (direction z i) = (‖z‖ : ℂ) := by
  have h : ∑ i, z i * conj (direction z i) = ⟪direction z,z⟫_ℂ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply',mul_comm]
  rw [h,direction,inner_smul_left,inner_self_eq_norm_sq_to_K]
  by_cases hz : z = 0
  · simp [hz]
  simp [sq,← mul_assoc]

theorem norm_axis (f : ι → X d p) :
    ∃ r : X d p, ‖vectorLp f‖ ≤ ‖r‖ ∧
      ⇑r =ᵐ[volume] (fun x => (‖asVector f x‖ : ℂ)) := by
  let G := fun x => (‖asVector f x‖ : ℂ)
  have hg : MemLp G (lpIndex p) volume := by
    refine (asVector_memLp f).mono
      (Complex.continuous_ofReal.measurable.comp (vf_meas f).norm).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simp [G]
  refine ⟨hg.toLp G, ?_, hg.coeFn_toLp⟩
  apply Lp.norm_le_norm_of_ae_le
  have he : ⇑(vectorLp f) =ᵐ[volume] asVector f := (asVector_memLp f).coeFn_toLp
  filter_upwards [he,hg.coeFn_toLp] with x hx hx'
  simp [hx,hx',G]

theorem flip_witness (h : Real.HolderConjugate p q) (f : ι → X d p) (r : X d p)
    (hr : ⇑r =ᵐ[volume] (fun x => (‖asVector f x‖ : ℂ))) (t : X d q) :
    ∃ g : ι → X d q, ‖vectorLp g‖ ≤ ‖t‖ ∧
      ∑ i, flipPair (f i) (g i) = pairing d h r t := by
  let G (i : ι) (x : Point d) := conj (direction (asVector f x) i) * t x
  have hn := Measure.measurePreserving_neg (volume : Measure (Point d))
  have hg (i : ι) : MemLp (G i) (lpIndex q) volume := by
    refine (Lp.memLp t).mono
      ((Complex.continuous_conj.measurable.comp (dir_meas (vf_meas f) i)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable t)) (ae_of_all _ fun x => ?_)
    dsimp only [G]
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans (dir_le _))
  let g (i : ι) := ((hg i).comp_measurePreserving hn).toLp _
  have he : ∀ᵐ x ∂volume, ∀ i, g i x = G i (-x) :=
    ae_all_iff.mpr fun i => ((hg i).comp_measurePreserving hn).coeFn_toLp
  refine ⟨g,?_,?_⟩
  · rw [Lp.norm_def, Lp.norm_def, ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable t) hn]
    refine ENNReal.toReal_mono ((Lp.memLp t).comp_measurePreserving hn).eLpNorm_lt_top.ne ?_
    apply eLpNorm_mono_ae (Lp.aestronglyMeasurable (vectorLp g))
    have hj : ⇑(vectorLp g) =ᵐ[volume] asVector g := (asVector_memLp g).coeFn_toLp
    filter_upwards [he,hj] with x hx hx'
    rw [hx']
    have hv : ‖asVector g x‖ = ‖t (-x) • direction (asVector f (-x))‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖g i x‖ ^ 2 = ‖t (-x) * direction (asVector f (-x)) i‖ ^ 2
      rw [hx]
      simp only [G,norm_mul,RCLike.norm_conj,mul_comm]
    rw [hv, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (dir_le _)
  · rw [flip_sum h, pairing_integral]
    apply integral_congr_ae
    filter_upwards [hn.quasiMeasurePreserving.ae he,hr] with x hx hx'
    simp only [hx, G, neg_neg, ← mul_assoc, ← Finset.sum_mul, hx']
    exact congrArg (· * t x) (direction_sum (asVector f x))

/-- The diagonal duality also holds without a condition on the real part. -/
theorem dual_diag (ht : KernelAction T) (h : Real.HolderConjugate p q)
    {s : Finset (Fin d)} {a : Arr d} (hm : ∀ i ∈ s, FiniteSymbol (a i))
    {A : ℝ} (ha : 0 ≤ A) (hb : Diag T q s a A) : Diag T p s a A := by
  intro f
  let F : s → X d p := fun i => T d p (a i.val) (f i)
  obtain ⟨r, hr, hr'⟩ := norm_axis F
  refine hr.trans (norm_of_pairing_bound h r (mul_nonneg ha (norm_nonneg _)) ?_)
  intro t
  obtain ⟨g, hg, he⟩ := flip_witness h F r hr' t
  let G : s → X d q := fun i => T d q (a i.val) (g i)
  have he' : ∑ i, flipPair (F i) (g i) = ∑ i, flipPair (G i) (f i) :=
    Finset.sum_congr rfl fun i _ => flip_symbol h (f i) (g i) ht (hm i.val i.property)
  rw [← he, he', mul_right_comm A]
  exact (flip_bound h.symm G f).trans (mul_le_mul_of_nonneg_right
    ((hb g).trans (mul_le_mul_of_nonneg_left hg ha)) (norm_nonneg _))

theorem imaginary : ∀ T : Rep, KernelAction T → ImaginaryDuality T := by
  intro T ht p q hp _ he d s m hm _ A ha hb
  have h : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using he⟩
  exact dual_diag ht h hm ha hb

end PilotLean.B.Dual

end
