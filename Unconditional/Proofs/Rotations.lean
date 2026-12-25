module

public import Unconditional.Proofs.HalfSpace

@[expose] public section

/-! Gaussian rotations. -/

-- Gaussian rotations
noncomputable section
namespace PilotLean.B.Rotate
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc ProbabilityTheory Cone
open scoped ENNReal FourierTransform SchwartzMap Topology RealInnerProductSpace
variable {d : ℕ} {p q : ℝ}

abbrev γ (d : ℕ) := scoreMeasure d 1
abbrev γ₁ := gaussianReal 0 heatVariance
def len (ξ : Point d) := Real.sqrt (∑ j, ξ j ^ 2)
theorem len_nonneg (ξ : Point d) : 0 ≤ len ξ := Real.sqrt_nonneg _
theorem len_sq (ξ : Point d) : len ξ ^ 2 = ∑ j, ξ j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem characteristic (ξ : Point d) (t : ℝ) :
    (∫ z, Complex.exp (↑t * ↑(dot z ξ) * Complex.I) ∂γ d) =
      ↑(Real.exp (-(len ξ ^ 2 * t ^ 2) / (4 * Real.pi))) := by
  let a := t/(-2*Real.pi)
  have he (z : Point d) : (t:ℂ) * ↑(dot z ξ) = ↑(-2 * Real.pi * dot z (a • ξ)) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have hh : dot z (a • ξ) = a * dot z ξ := by
      unfold dot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hh]
    unfold a
    field_simp
  simp_rw [he]
  rw [γ,score_fourier zero_lt_one,len_sq]
  have hs : (∑ k, (a • ξ) k ^ 2) = a^2 * ∑ k, ξ k ^ 2 := by
    simp [Finset.mul_sum, mul_pow]
  rw [hs]
  congr 2
  unfold a
  field_simp
  ring

theorem dot_law (ξ : Point d) :
    (γ d).map (fun z => dot z ξ) = γ₁.map (fun x => len ξ * x) := by
  have hm : Measurable (fun z => dot z ξ) := by unfold dot; fun_prop
  have hm' : Measurable (fun x : ℝ => len ξ * x) := by fun_prop
  have : IsProbabilityMeasure ((γ d).map (fun z => dot z ξ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [γ₁,gaussianReal_map_const_mul,mul_zero]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianReal,charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    characteristic,Complex.ofReal_exp]
  simp only [NNReal.coe_mul,NNReal.coe_mk,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]
  congr 1
  change _ = -(↑(len ξ ^ 2 * (2 * Real.pi)⁻¹) * (t:ℂ) ^ 2 / 2)
  push_cast
  ring

theorem coord_int (j : Fin d) : Integrable (fun z => z j) (γ d) := by
  have h : MemLp id 1 (scoreLine 1) := memLp_id_gaussianReal' _ (by norm_num)
  exact (h.comp_measurePreserving (score_eval 1 j)).integrable le_rfl

theorem dot_int (ξ : Point d) : Integrable (fun z => dot z ξ) (γ d) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ => (coord_int i).mul_const _

def κ : ℝ := ∫ x, max x 0 ∂γ₁
theorem kpos : 0 < κ := by
  have hi : Integrable id γ₁ :=
    (memLp_id_gaussianReal' (μ := 0) (v := heatVariance) 1 (by norm_num)).integrable le_rfl
  have : γ₁.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 heatVariance_pos.ne').isOpenPosMeasure
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1) (continuous_id.max continuous_const)
    hi.pos_part (fun _ => le_max_right _ _) (by simp)

theorem dot_max (ξ : Point d) :
    (∫ z, max (dot z ξ) 0 ∂γ d) = κ * len ξ := by
  have hm : Measurable (fun z => dot z ξ) := by unfold dot; fun_prop
  have hf : AEStronglyMeasurable (fun x : ℝ => max x 0) ((γ d).map (fun z => dot z ξ)) :=
    (continuous_id.max continuous_const).aestronglyMeasurable
  rw [← integral_map hm.aemeasurable hf,dot_law,integral_map (by fun_prop) (by fun_prop)]
  have he (x : ℝ) : max (len ξ * x) 0 = len ξ * max x 0 := by
    rw [mul_max_of_nonneg _ _ (len_nonneg ξ),mul_zero]
  simp_rw [he]
  rw [integral_const_mul,κ,mul_comm (len ξ)]

def pos (ξ : Point d) := {z : Point d | 0 < dot z ξ}
theorem meas_pos (ξ : Point d) : MeasurableSet (pos ξ) :=
  measurableSet_lt measurable_const (by unfold dot; fun_prop)

def vec (ξ : Point d) : Point d := fun j =>
  ∫ z, (pos ξ).indicator (fun z => z j) z ∂γ d

theorem dot_vec (ξ η : Point d) :
    dot (vec ξ) η = ∫ z, (pos ξ).indicator (fun z => dot z η) z ∂γ d := by
  let f (j : Fin d) (z : Point d) := (pos ξ).indicator (fun z => z j) z * η j
  have hi (j : Fin d) : Integrable (f j) (γ d) :=
    ((coord_int j).indicator (meas_pos ξ)).mul_const _
  have hs : dot (vec ξ) η = ∫ z, ∑ j, f j z ∂γ d := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp_rw [dot, vec,f, integral_mul_const]
  rw [hs]
  exact integral_congr_ae (ae_of_all _ fun z => by
    by_cases hz : z ∈ pos ξ <;> simp [hz,f,dot])

theorem tangent (ξ : Point d) : dot (vec ξ) ξ = κ * len ξ := by
  rw [dot_vec,← dot_max]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  by_cases hz : z ∈ pos ξ
  · rw [Set.indicator_of_mem hz, max_eq_left (le_of_lt (show 0 < dot z ξ from hz))]
  · rw [Set.indicator_of_notMem hz, max_eq_right (not_lt.mp (show ¬0 < dot z ξ from hz))]

theorem dot_le (ξ η : Point d) : dot (vec ξ) η ≤ κ * len η := by
  rw [dot_vec,← dot_max]
  refine integral_mono ((dot_int η).indicator (meas_pos ξ)) (dot_int η).pos_part ?_
  intro z
  by_cases hz : z ∈ pos ξ
  · rw [Set.indicator_of_mem hz]
    exact le_max_left _ _
  · rw [Set.indicator_of_notMem hz]
    exact le_max_right _ _

theorem vec_le (ξ : Point d) : len (vec ξ) ≤ κ := by
  have he : len (vec ξ)^2 = dot (vec ξ) (vec ξ) := by rw [len_sq]; simp only [dot,sq]
  have h := (he.le.trans (dot_le ξ (vec ξ)))
  nlinarith [len_nonneg (vec ξ),kpos]

theorem vec_eq (ξ : Point d) (j : Fin d) :
    vec ξ j = κ * (ξ j / len ξ) := by
  by_cases h : len ξ = 0
  · have hh (i : Fin d) : ξ i = 0 := by
      have ha := Finset.single_le_sum (f := fun i => ξ i ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← len_sq,h] at ha
      nlinarith
    have hz : pos ξ = ∅ := by ext z; simp [pos,dot,hh]
    simp [vec,h,hz]
  have hl := len_nonneg ξ
  have hv := len_nonneg (vec ξ)
  have he : (∑ i, (vec ξ i * len ξ - κ * ξ i) ^ 2) ≤ 0 := by
    have ht (i : Fin d) : (vec ξ i * len ξ - κ * ξ i)^2 =
        vec ξ i ^ 2 * len ξ ^ 2 - (vec ξ i * ξ i) * (2 * len ξ * κ) + ξ i ^ 2 * κ ^ 2 := by ring
    simp_rw [ht,Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,← len_sq]
    rw [← dot,tangent]
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv (vec_le ξ) 2)
      (sq_nonneg (len ξ))
    nlinarith
  have hs := Finset.single_le_sum (f := fun i => (vec ξ i * len ξ - κ * ξ i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [← mul_div_assoc, eq_div_iff h]
  nlinarith
def moment (p : ℝ) := (eLpNorm id (lpIndex p) γ₁).toReal

theorem moment_nonneg (p : ℝ) : 0 ≤ moment p := ENNReal.toReal_nonneg

theorem moment_eq (p : ℝ) (ξ : Point d) :
    eLpNorm (fun z => dot z ξ) (lpIndex p) (γ d) = ENNReal.ofReal (moment p * len ξ) := by
  have hm : Measurable (fun z => dot z ξ) := by unfold dot; fun_prop
  have hi : MemLp id (lpIndex p) γ₁ := memLp_id_gaussianReal' _ (finite_index p)
  rw [← Function.id_comp (fun z => dot z ξ),← eLpNorm_map_measure
    measurable_id.aestronglyMeasurable hm.aemeasurable, dot_law,
    eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop)]
  change eLpNorm (len ξ • (id : ℝ → ℝ)) _ _ = _
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (len_nonneg ξ),
    ENNReal.ofReal_mul (moment_nonneg p),moment,ENNReal.ofReal_toReal hi.eLpNorm_ne_top,mul_comm]

abbrev H (d : ℕ) := EuclideanSpace ℂ (Fin d)

def gauss (a : H d) (z : Point d) := ∑ j, (z j : ℂ) * a j

theorem real_moment (p : ℝ) (ξ : Point d) :
    eLpNorm (fun z => (dot z ξ : ℂ)) (lpIndex p) (γ d) = ENNReal.ofReal (moment p * len ξ) := by
  rw [← moment_eq]
  exact eLpNorm_congr_norm_ae (by apply Continuous.aestronglyMeasurable; unfold dot; fun_prop) (dot_int ξ).aestronglyMeasurable
    (ae_of_all _ fun _ => Complex.norm_real _)

theorem gauss_moment (p : ℝ) (a : H d) :
    eLpNorm (gauss a) (lpIndex p) (γ d) ≤ ENNReal.ofReal (2*moment p * ‖a‖) := by
  let r : Point d := fun j => (a j).re
  let u : Point d := fun j => (a j).im
  have hr : len r ≤ ‖a‖ := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _)))
  have hu : len u ≤ ‖a‖ := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr ((Complex.abs_im_le_norm _).trans (le_abs_self _)))
  have hh : gauss a = (fun z => (dot z r : ℂ)) + Complex.I • (fun z => (dot z u : ℂ)) := by
    funext z
    simp only [gauss,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,
      Complex.ofReal_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [r,u]
    rw [mul_left_comm Complex.I, ← mul_add, mul_comm Complex.I,Complex.re_add_im]
  rw [hh]
  refine (eLpNorm_add_le (Fact.out : 1 ≤ lpIndex p)).trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one,one_mul,
    real_moment, real_moment, ← ENNReal.ofReal_add
      (mul_nonneg (moment_nonneg p) (len_nonneg r)) (mul_nonneg (moment_nonneg p) (len_nonneg u))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [moment_nonneg p]

def assemble (a : Fin d → Euclid d → ℂ) (x : Euclid d) : H d :=
  WithLp.toLp 2 (fun j => a j x)

def mix (a : Fin d → Euclid d → ℂ) (z : Point d) (x : Euclid d) :=
  ∑ j, (z j : ℂ) * a j x

theorem gauss_mean (hp : 1 < p) {a : Fin d → Euclid d → ℂ}
    (hm : ∀ j, Measurable (a j)) (ha : MemLp (assemble a) (lpIndex p) volume) :
    (∫⁻ z, eLpNorm (mix a z) (lpIndex p) volume ∂γ d) ≤
      ENNReal.ofReal (2*moment p * N p (assemble a)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnn := moment_nonneg p
  let B := ENNReal.ofReal (2*moment p)
  have hc : ENNReal.ofReal (2*moment p * N p (assemble a)) =
      B * eLpNorm (assemble a) (lpIndex p) volume := by
    rw [ENNReal.ofReal_mul (by positivity),N,ENNReal.ofReal_toReal ha.eLpNorm_ne_top]
  rw [hc,lpIndex_eq hp.le]
  have hm' : Measurable (Function.uncurry (mix a)) := by
    unfold Function.uncurry mix
    fun_prop
  have hpow : Measurable (Function.uncurry (fun z x => ‖mix a z x‖ₑ ^ p)) :=
    hm'.eNorm.pow_const _
  have hx (z : Point d) : Measurable (mix a z) :=
    hm'.comp (measurable_const.prodMk measurable_id)
  let u := fun z => eLpNorm (mix a z) (ENNReal.ofReal p) volume
  have hu : Measurable u := by
    unfold u
    simp_rw [fun z => eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top ((hx z).aestronglyMeasurable (μ := volume)),
      ENNReal.toReal_ofReal hp0.le]
    exact (hpow.lintegral_prod_right').pow_const _
  have hh := eLpNorm_le_eLpNorm_of_exponent_le (μ := γ d) (f := u)
    (ENNReal.one_le_ofReal.mpr hp.le)
  rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable] at hh
  simp only [eNorm_eq_self] at hh
  refine hh.trans ((ENNReal.rpow_le_rpow_iff hp0).mp ?_)
  rw [norm_pow_eq hp0 hu.aestronglyMeasurable, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    norm_pow_eq hp0 ha.aestronglyMeasurable, ← lintegral_const_mul' _ _ (by unfold B; finiteness)]
  simp_rw [eNorm_eq_self,u,fun z => norm_pow_eq hp0 ((hx z).aestronglyMeasurable (μ := volume))]
  rw [lintegral_lintegral_swap hpow.aemeasurable]
  apply lintegral_mono
  intro x
  have hz : Measurable (fun z => mix a z x) := hm'.comp (measurable_id.prodMk measurable_const)
  dsimp only
  unfold B
  rw [← norm_pow_eq hp0 (μ := γ d) hz.aestronglyMeasurable, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*moment p), ← lpIndex_eq hp.le]
  exact ENNReal.rpow_le_rpow (gauss_moment p (assemble a x)) hp0.le

def ratio (j : Fin d) (ξ : Euclid d) : ℂ := ↑(ξ j / len (toPt d ξ))

theorem cone_eq (ξ : Euclid d) (z : Point d) :
    ξ ∈ cone (toEu d z) ↔ z ∈ pos (toPt d ξ) := by
  have he : ⟪ξ, toEu d z⟫ = dot z (toPt d ξ) := by
    rw [PiLp.inner_apply,dot]
    exact Finset.sum_congr rfl fun _ _ => rfl
  change 0 < ⟪ξ, toEu d z⟫ ↔ 0 < dot z (toPt d ξ)
  rw [he]

theorem rotate_term (j : Fin d) (F : Euclid d → ℂ) (hi : Integrable F) :
    Integrable (fun z => ∫ ξ, (cone (toEu d z)).indicator
      (fun ξ => (z j : ℂ) * F ξ) ξ) (γ d) ∧
    (∫ z, (∫ ξ, (cone (toEu d z)).indicator
      (fun ξ => (z j : ℂ) * F ξ) ξ) ∂γ d) = (κ:ℂ) * ∫ ξ, ratio j ξ * F ξ ∧
    Integrable (fun ξ => ratio j ξ * F ξ) := by
  let k := fun (z : Point d) (ξ : Euclid d) =>
    (cone (toEu d z)).indicator (fun ξ => (z j : ℂ) * F ξ) ξ
  have hm : MeasurableSet {w : Point d × Euclid d | 0 < ⟪w.2, toEu d w.1⟫} :=
    measurableSet_lt measurable_const (continuous_snd.inner
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp continuous_fst)).measurable
  have hk : Integrable (Function.uncurry k) ((γ d).prod volume) :=
    (((coord_int j).ofReal).mul_prod hi).indicator hm
  have he (ξ : Euclid d) : (∫ z, k z ξ ∂γ d) = (κ:ℂ) * (ratio j ξ * F ξ) := by
    let ψ := (pos (toPt d ξ)).indicator (fun z => z j)
    have h (z : Point d) : k z ξ = (ψ z : ℂ) * F ξ := by
      unfold k ψ
      by_cases hz : ξ ∈ cone (toEu d z)
      · rw [Set.indicator_of_mem hz,Set.indicator_of_mem ((cone_eq ξ z).mp hz)]
      rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (mt (cone_eq ξ z).mpr hz),
        Complex.ofReal_zero,zero_mul]
    simp_rw [h]
    rw [integral_mul_const,integral_complex_ofReal, show (∫ z, ψ z ∂γ d) = vec (toPt d ξ) j from rfl,
      vec_eq,Complex.ofReal_mul,mul_assoc]
    rfl
  refine ⟨hk.integral_prod_left,?_,?_⟩
  · rw [integral_integral_swap (f := k) hk]
    simp_rw [he,integral_const_mul]
  · have hh := hk.integral_prod_right
    change Integrable (fun ξ => ∫ z, k z ξ ∂γ d) at hh
    simp_rw [he] at hh
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr kpos.ne')) _).mp hh

theorem integral_rotate (F : Fin d → Euclid d → ℂ) (hi : ∀ j, Integrable (F j)) :
    (∫ z, (∫ ξ, (cone (toEu d z)).indicator (mix F z) ξ) ∂γ d) =
      (κ:ℂ) * ∫ ξ, ∑ j, ratio j ξ * F j ξ := by
  let k := fun (z : Point d) (j : Fin d) (ξ : Euclid d) =>
    (cone (toEu d z)).indicator (fun ξ => (z j : ℂ) * F j ξ) ξ
  have hk (z : Point d) (j : Fin d) : Integrable (k z j) :=
    ((hi j).const_mul _).indicator (meas _)
  have he (z : Point d) : (∫ ξ, (cone (toEu d z)).indicator (mix F z) ξ) =
      ∑ j, ∫ ξ, k z j ξ := by
    rw [← integral_finsetSum _ (fun j _ => hk z j)]
    exact integral_congr_ae (ae_of_all _ fun ξ => by
      by_cases h : ξ ∈ cone (toEu d z)
      · simp only [k, Set.indicator_of_mem h]; rfl
      · simp only [k, Set.indicator_of_notMem h, Finset.sum_const_zero])
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (rotate_term j _ (hi j)).1),
    integral_finsetSum _ (fun j _ => (rotate_term j _ (hi j)).2.2),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (rotate_term j _ (hi j)).2.1

def factor (p : ℝ) := 2*moment p / κ
theorem factor_nonneg (p : ℝ) : 0 ≤ factor p :=
  div_nonneg (mul_nonneg (by norm_num) (moment_nonneg p)) kpos.le

theorem rotate_bound (hp : 1 < p) {a F : Fin d → Euclid d → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ j, Measurable (a j)) (ha : MemLp (assemble a) (lpIndex p) volume)
    (hi : ∀ j, Integrable (F j))
    (h : ∀ z, ‖∫ ξ, (cone (toEu d z)).indicator (mix F z) ξ‖ ≤ B * N p (mix a z)) :
    ‖∫ ξ, ∑ j, ratio j ξ * F j ξ‖ ≤ B * factor p * N p (assemble a) := by
  have hk := kpos
  have he := gauss_mean hp hm ha
  have hnn := moment_nonneg p
  let b := fun z => ∫ ξ, (cone (toEu d z)).indicator (mix F z) ξ
  have hw : ‖∫ z, b z ∂γ d‖ₑ ≤ ENNReal.ofReal (B * (2 * moment p * N p (assemble a))) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [ENNReal.ofReal_mul hB]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he bot_le)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    dsimp only
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (h z)).trans ?_
    rw [ENNReal.ofReal_mul hB]
    exact mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le bot_le
  unfold b at hw
  rw [integral_rotate _ hi, ← ofReal_norm, norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le] at hw
  have hn := N_nonneg p (assemble a)
  have hu := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ B * (2 * moment p * N p (assemble a)))).mp hw
  rw [factor, ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith

end PilotLean.B.Rotate
end
