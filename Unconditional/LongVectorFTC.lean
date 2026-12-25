module

public import Unconditional.DoubleSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Identification of the long sections by the fundamental theorem of calculus.
The Gaussian regularization theorem is stated for arbitrary Lᵖ functions,
independently of the body and of the section cutoff. -/
noncomputable section
namespace Unconditional.DoubleSum
open MeasureTheory Set Function Filter
open Unconditional.Body
open scoped ENNReal ComplexConjugate

variable {d n : ℕ}

def heatAverage (R : ℝ) (f : Point d → ℂ) (x : Point d) : ℂ :=
  ∫ z, f (x-z) ∂scoreMeasure d R

def heatDerivative (R : ℝ) (f : Point d → ℂ) (i : Fin d) (x : Point d) : ℂ :=
  ∫ z, conj (score R i z) * f (x-z) ∂scoreMeasure d R

/-- The standard scalar heat regularization facts. Boundedness of the
Gaussian density yields the local L² input, also after convolution
with any probability. The directional derivative uses the explicit
logarithmic derivative of the Gaussian of variance 1/(2π R²). -/
structure HeatRegularity : Prop where
  localSq : ∀ (d : ℕ) (R q : ℝ), 0 < R → 2 ≤ q → ∀ f : Point d → ℂ,
    MemLp f (ENNReal.ofReal q) volume → ∀ x : Point d,
      MemLp (fun z => f (x-z)) 2 (scoreMeasure d R)
  productSq : ∀ (d : ℕ) (R q : ℝ), 0 < R → 2 ≤ q → ∀ f : Point d → ℂ,
    MemLp f (ENNReal.ofReal q) volume → ∀ x : Point d, ∀ μ : Measure (Point d),
      IsProbabilityMeasure μ →
      MemLp (fun z => f (x-(z.1+z.2))) 2 (μ.prod (scoreMeasure d R))
  heat : ∀ (d : ℕ) (R q : ℝ), 0 < R → 2 ≤ q → ∀ f : Point d → ℂ,
    MemLp f (ENNReal.ofReal q) volume → regular (heatAverage R f)
  derivative : ∀ (n : ℕ) (R q : ℝ), 0 < R → 2 ≤ q → ∀ f : Point (n+1) → ℂ,
    MemLp f (ENNReal.ofReal q) volume → ∀ i : Fin (n+1), regular (heatDerivative R f i) ∧
      ∀ (x : Point (n+1)) (t : ℝ), HasDerivAt (fun y => heatAverage R f (x - axis i y))
        (-heatDerivative R f i (x - axis i t)) t

private theorem update_eq_axis (i : Fin (n+1)) (z : Point n) (y : ℝ) :
    update (basePoint i z) i y = basePoint i z + axis i y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [basePoint, axis]
  · simp [axis, update_of_ne hj]

private theorem insertEq (i : Fin (n+1)) (z : Point n) (y : ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i y z = update (basePoint i z) i y :=
  insert_eq_update i y z

private theorem endpoint_integrable (K : Body (n+1)) (i : Fin (n+1)) (h : ℝ)
    {g : Point (n+1) → ℂ} (hg : regular g) (x : Point (n+1))
    (a : Point n → ℝ) (ha : Measurable a) :
    IntegrableOn (fun z => lineInput i g x z (a z)) {z | h ≤ K.radius i z}
      (volume.restrict (K.base i)) := by
  let : IsFiniteMeasure (volume.restrict (K.base i)) :=
    isFiniteMeasure_restrict.mpr (K.base_compact i).measure_lt_top.ne
  obtain ⟨hc,B,hB⟩ := hg
  have hm := (lineInput_continuous i g x hc).measurable.comp (measurable_id.prodMk ha)
  exact (integrable_const B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun _ => hB _)

theorem primitive_long (K : Body (n+1)) (i : Fin (n+1)) {h : ℝ} (hh : 0 < h)
    {g D : Point (n+1) → ℂ} (hg : regular g) (hd : Continuous D)
    (hder : ∀ x : Point (n+1), ∀ t : ℝ, HasDerivAt (fun y => g (x - axis i y))
      (-D (x - axis i t)) t) (x : Point (n+1)) :
    (∫ y in K.carrier, if K.halfLength i y < h then 0 else D (x-y)) =
      K.longBoundary i h g x := by
  let a := fun y => if K.halfLength i y < h then 0 else D (x-y)
  let S := {y | K.halfLength i y < h}
  have hm : MeasurableSet S := measurableSet_lt (K.halfLength_measurable i) measurable_const
  have ha : IntegrableOn a K.carrier := by
    have hu : a = Sᶜ.indicator (fun y => D (x-y)) := by
      funext y
      by_cases hy : K.halfLength i y < h <;> simp only [a, S, Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, hy, not_true, not_false_eq_true, ite_true, ite_false]
    rw [hu]
    exact ((hd.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      K.compact).indicator hm.compl
  rw [(K.fubini_coordinate i ha).2, longBoundary,
    ← integral_sub (endpoint_integrable K i h hg x _ (K.radius_measurable i).fun_neg)
      (endpoint_integrable K i h hg x _ (K.radius_measurable i)),
    ← integral_indicator (measurableSet_le measurable_const (K.radius_measurable i))]
  have hs : ∀ z ∉ K.base i, K.sliceIntegral i a z = 0 := by
    intro z hz
    have hu : ∀ t : ℝ, K.halfLength i (update (basePoint i z) i t) = 0 :=
      fun t => by simpa [halfLength, radius] using K.radius_outside i hz
    simp [sliceIntegral, a, hu, hh]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply setIntegral_congr_fun (K.base_compact i).measurableSet
  intro z hz
  have hu : ∀ t : ℝ, K.halfLength i (update (basePoint i z) i t) = K.radius i z :=
    fun t => by simp [halfLength, radius]
  by_cases hlt : K.radius i z < h
  · simp [sliceIntegral, a, hu, hlt, Set.indicator, not_le.mpr hlt]
  simp only [Set.indicator_of_mem (show z ∈ {y | h ≤ K.radius i y} from le_of_not_gt hlt),
    sliceIntegral, a, hu, ite_eq_right hlt]
  rw [K.coordSection_eq_Icc i (K.coordSection_nonempty i hz), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self (K.halfLength_nonneg i (basePoint i z)))]
  have hc : Continuous (axis i) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp [axis, continuous_id']
    · simp [axis, update_of_ne hj, continuous_const]
  have hi := (hd.comp ((continuous_const (y := x - basePoint i z)).sub hc)).neg.intervalIntegrable
    (μ := volume) (-(K.radius i z)) (K.radius i z)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder (x - basePoint i z) t) hi
  rw [intervalIntegral.integral_neg] at he
  simp only [lineInput, insertEq, update_eq_axis, sub_add_eq_sub_sub]
  exact neg_eq_iff_eq_neg.mp he |>.trans (neg_sub _ _)


private theorem derivative_repr {q R : ℝ} (H : HeatRegularity)
    (hR : 0 < R) (hq : 2 ≤ q) {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume)
    (K : Body d) (i : Fin d) (b : Column d) (hb : MemLp (b i) 2 K.uniform)
    (x : Point d) :
    derivativeColumn K R b f i x =
      ∫ y, conj (b i y) * heatDerivative R f i (x-y) ∂K.uniform := by
  let c := coeffProd b (score R) i
  have hc : MemLp c 2 (K.uniform.prod (scoreMeasure d R)) := by
    obtain ⟨hl, _, _⟩ := coeffProd_orthogonal (μ := K.uniform) (ν := scoreMeasure d R)
      {i} b (score R) (fun j hj => by simpa only [Finset.mem_singleton.mp hj] using hb)
      (fun j _ => score_memLp R j) (fun _ _ _ _ hij => score_orthogonal R hij)
    exact hl i (Finset.mem_singleton_self _)
  have hc' : MemLp (fun z => conj (c z)) 2 (K.uniform.prod (scoreMeasure d R)) :=
    hc.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hc.aestronglyMeasurable)
      (Eventually.of_forall fun z => by simp)
  have hp := hc'.integrable_mul (H.productSq _ R q hR hq f hf x K.uniform inferInstance)
  rw [derivativeColumn, integral_prod (fun ω => conj (coeffProd b (score R) i ω) * f (x - (ω.1 + ω.2))) hp]
  apply integral_congr_ae
  filter_upwards with y
  rw [heatDerivative, ← integral_const_mul]
  simp only [coeffProd, map_mul, mul_assoc, sub_add_eq_sub_sub]

private theorem derivative_regular {q R : ℝ} (H : HeatRegularity)
    (hR : 0 < R) (hq : 2 ≤ q) {f : Point (n+1) → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) volume)
    (K : Body (n+1)) (i : Fin (n+1)) (b : Column (n+1))
    (hb : MemLp (b i) 2 K.uniform) :
    regular (derivativeColumn K R b f i) := by
  obtain ⟨hcont,B,hB⟩ := (H.derivative n R q hR hq f hf i).1
  let F (x y : Point (n+1)) := conj (b i y) * heatDerivative R f i (x-y)
  let bound (y : Point (n+1)) := ‖b i y‖ * B
  have hm (x) : AEStronglyMeasurable (F x) K.uniform :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hb.aestronglyMeasurable).mul
      (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hu (x) : ∀ᵐ y ∂K.uniform, ‖F x y‖ ≤ bound y := by
    filter_upwards with y
    simp only [F, bound, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hi : Integrable bound K.uniform :=
    (hb.integrable (by norm_num)).norm.mul_const _
  rw [show derivativeColumn K R b f i = fun x => ∫ y, F x y ∂K.uniform from
    funext (derivative_repr H hR hq hf K i b hb)]
  exact ⟨continuous_of_dominated hm hu hi
    (Eventually.of_forall fun _ => continuous_const.mul (hcont.comp (continuous_id.sub continuous_const))),
    ∫ y, bound y ∂K.uniform, fun x => norm_integral_le_of_norm_le hi (hu x)⟩

private theorem short_mem (K : Body d) (i : Fin d) (h : ℝ) :
    MemLp (shortCoeff K h i) 2 K.uniform :=
  (memLp_const (1 : ℂ)).indicator (measurableSet_lt (K.halfLength_measurable i) measurable_const).nullMeasurableSet

private theorem full_mem (K : Body d) (i : Fin d) :
    MemLp ((fun _ _ => (1 : ℂ)) i) 2 K.uniform := memLp_const _


private theorem integral_cut {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : X → ℂ} (hF : Integrable F μ) {r : X → ℝ} (hr : Measurable r) (h : ℝ) :
    (∫ y, conj (1 : ℂ) * F y ∂μ) -
      (∫ y, conj ({y | r y < h}.indicator (fun _ => (1 : ℂ)) y) * F y ∂μ) =
      ∫ y, if r y < h then 0 else F y ∂μ := by
  let S := {y | r y < h}
  have hm : MeasurableSet S := measurableSet_lt hr measurable_const
  have he : (fun y => conj (S.indicator (fun _ => (1 : ℂ)) y) * F y) =
      S.indicator F := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  change _ - (∫ y, conj (S.indicator (fun _ => (1 : ℂ)) y) * F y ∂μ) = _
  rw [he]
  simp only [map_one, one_mul]
  rw [← integral_sub hF (hF.indicator hm)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : r y < h <;> simp [S, Set.indicator, hy]

private theorem uniform_to_set (K : Body d) (hk : Isotropic K) (f : Point d → ℂ) :
    (∫ y, f y ∂K.uniform) = ∫ y in K.carrier, f y := by
  rw [Body.uniform, hk.1, inv_one, one_smul]

theorem derivative_difference {q R h : ℝ} (H : HeatRegularity)
    (hR : 0 < R) (hq : 2 ≤ q) (hh : 0 < h) {f : Point (n+1) → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) volume)
    (K : Body (n+1)) (hk : Isotropic K) (i : Fin (n+1)) (x : Point (n+1)) :
    derivativeColumn K R (fun _ _ => 1) f i x -
      derivativeColumn K R (shortCoeff K h) f i x =
      K.longBoundary i h (heatAverage R f) x := by
  obtain ⟨⟨hc,B,hB⟩,hd⟩ := H.derivative n R q hR hq f hf i
  have hi : Integrable (fun y => heatDerivative R f i (x-y)) K.uniform :=
    (integrable_const B).mono' (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hB _)
  have he := integral_cut K.uniform hi (K.halfLength_measurable i) h
  have hv := primitive_long K i hh (H.heat _ R q hR hq _ hf) hc hd x
  have hc' := uniform_to_set K hk
    (fun y => if K.halfLength i y < h then 0 else heatDerivative R f i (x-y))
  exact (congrArg₂ (· - ·)
    (derivative_repr H hR hq hf K i (fun _ _ => 1) (full_mem K i) x)
    (derivative_repr H hR hq hf K i (shortCoeff K h) (short_mem K i h) x)).trans
      (he.trans (hc'.trans hv))

private theorem smooth_sub (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t)
    {f g : Point d → ℂ} (hf : regular f) (hg : regular g) (x : Point d) :
    smoothOther s t f x - smoothOther s t g x = smoothOther s t (f-g) x := by
  let ρ (z : s → ℝ) := ∏ j, varphi t (z j)
  let u (z : s → ℝ) := x - (fun i => if h : i ∈ s then z ⟨i,h⟩ else 0)
  have hu : Continuous u := by
    apply continuous_const.fun_sub
    apply continuous_pi
    intro i
    change Continuous (fun z : s → ℝ => if h : i ∈ s then z ⟨i,h⟩ else 0)
    by_cases hi : i ∈ s
    · simp only [dite_eq_left hi]
      exact continuous_apply _
    · simp only [dite_eq_right hi]
      exact continuous_const
  have hi : Integrable ρ := by
    apply Integrable.of_integral_ne_zero
    rw [show (∫ z, ρ z) = ∏ _j : s, ∫ y : ℝ, varphi t y from
      integral_fintype_prod_volume_eq_prod (ι := s) (E := fun _ => ℝ) (fun _ => varphi t)]
    simp [integral_varphi ht]
  have hp (v : Point d → ℂ) (hv : regular v) : Integrable (fun z => ρ z • v (u z)) := by
    obtain ⟨hc,B,hB⟩ := hv
    exact hi.smul_of_top_left (memLp_top_of_bound (hc.comp hu).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _))
  simp only [smoothOther, Pi.sub_apply, smul_sub]
  exact (integral_sub (hp f hf) (hp g hg)).symm

private theorem integral_avg_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    ‖∫ z, g z ∂μ‖ ^ 2 ≤ ∫ z, ‖g z‖ ^ 2 ∂μ := by
  simpa using integral_bessel ({()} : Finset Unit) g (fun _ _ => 1) 1 hg
    (fun _ _ => memLp_const _) (fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ _ => by simp)

private theorem square_mem {q : ℝ} (s : Finset (Fin d)) {f : Column d}
    (hf : InputsAt s q f) :
    MemLp (fun x => Complex.ofReal (squareFn s f x)) (ENNReal.ofReal q) volume := by
  have hm : AEStronglyMeasurable (squareFn s f) volume := by
    apply Real.continuous_sqrt.comp_aestronglyMeasurable
    exact Finset.aestronglyMeasurable_fun_sum s (fun i hi => (hf i hi).aestronglyMeasurable.norm.pow 2)
  apply MemLp.ofReal
  apply (memLp_finsetSum s (fun i hi => (hf i hi).norm)).of_le hm
  filter_upwards with x
  have hs : 0 ≤ ∑ i ∈ s, ‖f i x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [squareFn, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hs]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hs, ?_⟩
  rw [sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => norm_nonneg (f j x)) hi) (norm_nonneg _)

theorem gaussian_contraction (H : HeatRegularity)
    (s : Finset (Fin d)) {R q : ℝ} (hR : 0 < R) (hq : 2 ≤ q)
    {f : Column d} (hf : InputsAt s q f) :
    size s q (gaussian d R f) ≤ size s q f := by
  have hgm : AEStronglyMeasurable (squareFn s (gaussian d R f)) volume := by
    apply Real.continuous_sqrt.comp_aestronglyMeasurable
    exact Finset.aestronglyMeasurable_fun_sum s fun i hi =>
      (H.heat _ R q hR hq _ (hf i hi)).1.aestronglyMeasurable.norm.pow 2
  have h := vector_transfer (μ := scoreMeasure d R) hq (show (0:ℝ) ≤ 1 by norm_num)
    (square_mem s hf) measurable_id (squareFn s (gaussian d R f)) hgm
  have he : eLpNorm (fun x => Complex.ofReal (squareFn s f x)) (ENNReal.ofReal q) volume =
      size s q f := by
    refine eLpNorm_congr_norm_ae (square_mem s hf).aestronglyMeasurable ?_
      (Eventually.of_forall fun x => Complex.norm_real _)
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s fun i hi => (hf i hi).aestronglyMeasurable.norm.pow 2)
  rw [he, ENNReal.ofReal_one, one_mul] at h
  apply h
  intro x _
  have hm (i) (hi : i ∈ s) := H.localSq d R q hR hq (f i) (hf i hi) x
  simp only [squareFn, Complex.norm_real, Real.norm_eq_abs, sq_abs, id_eq, one_pow, one_mul,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [integral_finsetSum s (f := fun i z => ‖f i (x-z)‖ ^ 2)
    (fun i hi => (memLp_two_iff_integrable_sq_norm (hm i hi).aestronglyMeasurable).mp (hm i hi))]
  exact Finset.sum_le_sum fun i hi => integral_avg_sq (hm i hi)

private theorem derivative_mem {R q : ℝ} (hR : 0 < R) (hq : 2 ≤ q)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume)
    (K : Body d) (i : Fin d) (b : Column d) (hb : MemLp (b i) 2 K.uniform)
    (hu : ∀ x, ‖b i x‖ ≤ 1) :
    MemLp (derivativeColumn K R b f i) (ENNReal.ofReal q) volume := by
  have hn : (∫ x, ‖b i x‖ ^ 2 ∂K.uniform) ≤ (1 : ℝ)^2 := by
    have := integral_mono ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb)
      (integrable_const ((1 : ℝ)^2)) (fun x => pow_le_pow_left₀ (norm_nonneg _) (hu x) 2)
    simpa using this
  have hm := gaussian_derivative_bound {i} K b zero_le_one hq hR
    (fun j hj => by obtain rfl := Finset.mem_singleton.mp hj; exact ⟨hb,hn⟩) hf
  have he : vectorConvolution {i} K.uniform (scoreMeasure d R) b (score R) f =
      (fun x => ‖derivativeColumn K R b f i x‖) := by
    funext x
    simp [vectorConvolution, derivativeColumn, Real.sqrt_sq (norm_nonneg _)]
  dsimp only at hm
  have hσ := (random_translation (μ := K.uniform.prod (scoreMeasure d R))
    (show 0 < q by linarith) hf (measurable_fst.add measurable_snd)).1.aestronglyMeasurable
  have hc : AEStronglyMeasurable (fun z : Point d × Point d × Point d =>
      conj (coeffProd b (score R) i z.2)) (volume.prod (K.uniform.prod (scoreMeasure d R))) :=
    Complex.continuous_conj.comp_aestronglyMeasurable
      (hb.aestronglyMeasurable.comp_fst.mul (score_memLp R i).aestronglyMeasurable.comp_snd).comp_snd
  have hd : AEStronglyMeasurable (derivativeColumn K R b f i) volume :=
    (hc.mul hσ).integral_prod_right'
  rw [he, eLpNorm_norm _ hd] at hm
  exact hm.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

private theorem gaussian_mem (H : HeatRegularity)
    (s : Finset (Fin d)) {R q : ℝ} (hR : 0 < R) (hq : 2 ≤ q)
    {f : Column d} (hf : InputsAt s q f) :
    InputsAt s q (gaussian d R f) := by
  intro i hi
  have hh : InputsAt {i} q f := fun j hj => by
    obtain rfl := Finset.mem_singleton.mp hj
    exact hf _ hi
  have hg := gaussian_contraction H {i} hR hq hh
  have he (v : Column d) (hv : AEStronglyMeasurable (v i) volume) : size {i} q v = eLpNorm (v i) (ENNReal.ofReal q) volume := by
    have hu : squareFn {i} v = (fun x => ‖v i x‖) := by
      funext x
      simp [squareFn, Real.sqrt_sq (norm_nonneg _)]
    rw [size, hu, eLpNorm_norm _ hv]
  rw [he _ (H.heat _ R q hR hq _ (hf i hi)).1.aestronglyMeasurable,
    he _ (hf i hi).aestronglyMeasurable] at hg
  exact hg.trans_lt (hf i hi).eLpNorm_lt_top

private theorem derivative_diff_fun (H : HeatRegularity)
    {R q h : ℝ} (hR : 0 < R) (hq : 2 ≤ q) (hh : 0 < h)
    {f : Point (n+1) → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume)
    (K : Body (n+1)) (hk : Isotropic K) (i : Fin (n+1)) :
    derivativeColumn K R (fun _ _ => 1) f i - derivativeColumn K R (shortCoeff K h) f i =
      K.longBoundary i h (heatAverage R f) :=
  funext (derivative_difference H hR hq hh hf K hk i)

/-- The Gaussian regularization step in Corollary 5.5, including the
identification of the endpoint operator in the form needed in §5. -/
theorem gaussianFTC_of_heat (H : HeatRegularity) : GaussianFTC := by
  intro n K hk s R t h hR ht _ hh _ q hq f hf
  have hr := zero_lt_one.trans_le hR
  refine ⟨fun i hi => H.heat _ _ _ hr hq _ (hf i hi), gaussian_mem H s hr hq hf, ?_,
    gaussian_contraction H s hr hq hf, ?_⟩
  · intro i hi
    have hf' := hf i hi
    have hu (x) : ‖shortCoeff K h i x‖ ≤ 1 := by
      unfold shortCoeff Set.indicator
      split <;> simp
    change MemLp (K.longBoundary i h (heatAverage R (f i))) _ _
    rw [← derivative_diff_fun H hr hq hh hf' K hk i]
    exact (derivative_mem hr hq hf' K i (fun _ _ => 1) (full_mem K i)
      (fun x => by simp)).sub
        (derivative_mem hr hq hf' K i (shortCoeff K h) (short_mem K i h) hu)
  · filter_upwards with x
    unfold squareFn
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hv := smooth_sub (s.erase i) ht
      (derivative_regular H hr hq (hf i hi) K i (fun _ _ => 1) (full_mem K i))
      (derivative_regular H hr hq (hf i hi) K i (shortCoeff K h) (short_mem K i h)) x
    rw [derivative_diff_fun H hr hq hh (hf i hi) K hk i] at hv
    exact congrArg (fun z : ℂ => ‖z‖^2) hv

end Unconditional.DoubleSum
