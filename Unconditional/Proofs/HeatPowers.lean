module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Unconditional.Paper
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-! Bounds for powers of heat differences on the Fourier side. -/

noncomputable section
namespace PilotLean.B.Heat
open MeasureTheory Filter Unconditional
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace
variable {d n : ℕ} {a : ℝ≥0∞} [Fact (1 ≤ a)] {T : MultiplierOp d a}
    {m : Point d → ℂ} {s t : ℝ}

def gap (n : ℕ) (s x : ℝ) : ℝ :=
  Real.exp (-Real.pi / n * x) * (1 - Real.exp (-s * x))

theorem gap_le (hn : 0 < n) (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    |gap n s x| ≤ min 1 (n * s) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h₀ : Real.exp (-s*x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hxπ : x ≤ n * (Real.pi / n * x) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hn'.ne']
    exact le_mul_of_one_le_left hx hπ
  have hxexp : x ≤ n * Real.exp (Real.pi / n * x) := hxπ.trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (Real.pi / n * x)]) hn'.le)
  unfold gap
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h₀))]
  refine le_min ?_ ?_
  · refine (mul_le_of_le_one_left (sub_nonneg.mpr h₀) ?_).trans (by linarith [Real.exp_pos (-s*x)])
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hn'.le) hx)
  · rw [neg_div,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ s * x := by linarith [Real.add_one_le_exp (-s*x)]
      _ ≤ s * (n * Real.exp (Real.pi / n * x)) := mul_le_mul_of_nonneg_left hxexp hs.le
      _ = _ := by ring

theorem heat_mul (ha : 1 < a) (ha' : a < ⊤) (ht : HasSymbol T m) {u : ℝ} (hu : 0 < u) :
    ∃ U : MultiplierOp d a, ‖U‖ ≤ ‖T‖ ∧
      HasSymbol U (fun ξ => m ξ * ↑(Real.exp (-u * (∑ j, ξ j ^ 2)))) := by
  let R := Real.sqrt (Real.pi/u)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨U, hU, h⟩ := young_fourier d a ha ha' T m ht _ (scoreMeasure d R) id measurable_id
  refine ⟨U, hU, ?_⟩
  convert h using 1
  funext ξ
  simp only [id_eq, score_fourier hR]
  congr 3
  rw [show R^2 = Real.pi/u from Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero]

theorem difference (ha : 1 < a) (ha' : a < ⊤) (ht : HasSymbol T m)
    (hn : 0 < n) (hs : 0 < s) (htp : 0 < t) :
    ∃ U : MultiplierOp d a, ‖U‖ ≤ 2 * ‖T‖ ∧
      HasSymbol U (fun ξ => m ξ * ↑(gap n s (t * ∑ j, ξ j ^ 2))) := by
  obtain ⟨U, hU, hu⟩ := heat_mul ha ha' ht (show 0 < Real.pi/n*t by positivity)
  obtain ⟨V, hV, hv⟩ := heat_mul ha ha' hu (show 0 < s*t by positivity)
  refine ⟨U + (-1:ℝ) • V, ?_, ?_⟩
  · have hb := (norm_add_le U ((-1:ℝ) • V)).trans (add_le_add le_rfl (norm_smul_le (-1:ℝ) V))
    rw [norm_neg, norm_one, one_mul] at hb
    linarith
  · convert hu.add (hv.real_smul (-1)) using 1
    funext ξ
    simp only [gap,neg_div,neg_mul,mul_assoc]
    push_cast
    ring

theorem iterates (d : ℕ) (ha : 1 < a) (ha' : a < ⊤)
    (hn : 0 < n) (hs : 0 < s) (htp : 0 < t) (j : ℕ) :
    ∃ U : MultiplierOp d a, ‖U‖ ≤ 2 ^ j ∧
      HasSymbol U (fun ξ => ↑((gap n s (t * ∑ i, ξ i ^ 2)) ^ j)) := by
  induction j with
  | zero =>
    refine ⟨ContinuousLinearMap.id ℂ _, by simpa using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := ProbConv.E d a)), ?_⟩
    intro f
    refine ⟨f, f.continuous, f.integrable, f.coeFn_toLp a volume,
      ⟨_, fun x => f.norm_le_seminorm ℂ x⟩, ?_⟩
    filter_upwards with ξ
    simp only [pow_zero, Complex.ofReal_one, one_mul, SchwartzMap.fourier_coe]
  | succ j ih =>
    obtain ⟨U,hU,hu⟩ := ih
    obtain ⟨V,hV,hv⟩ := difference ha ha' hu hn hs htp
    refine ⟨V, hV.trans ?_, ?_⟩
    · rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hU (by positivity)
    · simpa only [pow_succ,Complex.ofReal_mul] using hv

theorem lp_two : lpIndex 2 = 2 := by rw [lpIndex_eq (by norm_num), ENNReal.ofReal_ofNat]

theorem norm_sq {v : Lp ℂ (lpIndex 2) (volume : Measure (Euclid d))}
    {g : Euclid d → ℂ} (he : ⇑v =ᵐ[volume] g) :
    ‖v‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have hg := (Lp.memLp v).ae_eq he
  rw [Lp.norm_def, eLpNorm_congr_ae he,
    hg.eLpNorm_eq_integral_rpow_norm (by rw [lp_two]; norm_num) (by rw [lp_two]; norm_num),
    show (lpIndex 2).toReal = 2 by rw [lp_two]; norm_num]
  simp only [Real.rpow_two, ← one_div (2:ℝ), ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem domination {K : ℝ} (hm : ∀ ξ, ‖m ξ‖ ≤ K)
    {f : 𝓢(Euclid d, ℂ)} {g : Euclid d → ℂ} (hi : Integrable g)
    (hF : ∀ᵐ ξ, 𝓕 g ξ = m (fun j => ξ j) * 𝓕 f ξ) :
    Integrable (𝓕 g) ∧ ∀ᵐ ξ, ‖𝓕 g ξ‖ ≤ K * ‖𝓕 f ξ‖ := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hb : ∀ᵐ ξ, ‖𝓕 g ξ‖ ≤ K * ‖𝓕 f ξ‖ := by
    filter_upwards [hF] with ξ hξ
    rw [hξ,norm_mul]
    exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  exact ⟨((𝓕 f).integrable.norm.const_mul K).mono' hc.aestronglyMeasurable hb,hb⟩

theorem two_bound {K : ℝ} (hK : 0 ≤ K) (hm : ∀ ξ, ‖m ξ‖ ≤ K)
    {U : MultiplierOp d (lpIndex 2)} (hu : HasSymbol U m) : ‖U‖ ≤ K := by
  apply U.opNorm_le_bound hK
  intro v
  refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure (Euclid d)))
    (p := lpIndex 2) (by rw [lp_two]; norm_num)).induction_on v
    (isClosed_le U.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro f
  obtain ⟨g,hg,hi,he,_,hF⟩ := hu f
  obtain ⟨hgi,hb⟩ := domination hm hi hF
  have hc : MemLp (𝓕 g) 2 volume :=
    ((𝓕 f).memLp 2 volume).of_le_mul hgi.aestronglyMeasurable hb
  rw [SchwartzMap.toLpCLM_apply, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    norm_sq he, mul_pow, norm_sq (f.coeFn_toLp _ volume),
    ← fourier_square_integral hg hi hgi,
    ← fourier_square_integral f.continuous f.integrable (𝓕 f).integrable, ← integral_const_mul]
  apply integral_mono_ae hc.norm.integrable_sq (((𝓕 f).memLp 2 volume).norm.integrable_sq.const_mul _)
  filter_upwards [hb] with ξ hξ
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hξ _

theorem op_test {K B p : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hm : ∀ ξ, ‖m ξ‖ ≤ B)
    {U : MultiplierOp d (lpIndex p)} (hu : HasSymbol U m) (hU : ‖U‖ ≤ K) :
    Unconditional.Reduction.testBound m p K := by
  intro f
  obtain ⟨g,hg,hi,he,_,hF⟩ := hu f
  obtain ⟨hgi,_⟩ := domination hm hi hF
  have hinv : 𝓕⁻ (fun ξ : Euclid d => m (fun j => ξ j) * 𝓕 (f : Euclid d → ℂ) ξ) = g := by
    refine Eq.trans ?_ (hg.fourierInv_fourier_eq hi hgi)
    exact funext (Real.fourierInv_congr_ae (Filter.EventuallyEq.symm hF))
  rw [hinv, ← lpIndex_eq hp.le, ← eLpNorm_congr_ae he]
  apply (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (f.eLpNorm_lt_top _ _).ne)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK]
  have hb := (U.le_opNorm (f.toLp (lpIndex p) volume)).trans
    (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
  rw [SchwartzMap.norm_toLp] at hb
  exact hb

theorem power {p q θ : ℝ} (hp : 1 < p) (hq : 1 < q) (ht : 0 < θ) (ht' : θ < 1)
    (_he : 1/p = (1-θ)/2 + θ/q)
    (hi : ∀ {d : ℕ} {m : Point d → ℂ} {U : MultiplierOp d (lpIndex 2)}
      {V : MultiplierOp d (lpIndex q)} {W : MultiplierOp d (lpIndex p)},
      HasSymbol U m → HasSymbol V m → HasSymbol W m → ‖W‖ ≤ ‖U‖ ^ (1-θ) * ‖V‖ ^ θ)
    (n : ℕ) (hn : 0 < n) (d : ℕ) (t s : ℝ) (htp : 0 < t) (hsp : 0 < s) :
    Unconditional.Reduction.testBound (fun ξ : Point d =>
      (↑((Real.exp (-Real.pi / n * (t * ∑ j, ξ j ^ 2)) *
        (1 - Real.exp (-s * (t * ∑ j, ξ j ^ 2)))) ^ n) : ℂ)) p
      (((min 1 (n * s)) ^ (1-θ) * (2:ℝ) ^ θ)^n) := by
  let m : Point d → ℂ := fun ξ => ↑((gap n s (t * ∑ j, ξ j ^ 2)) ^ n)
  have hm (ξ : Point d) : ‖m ξ‖ ≤ min 1 (n * s) ^ n := by
    unfold m
    rw [Complex.norm_real,Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (gap_le hn hsp (by positivity)) _
  have aux (r : ℝ) (hr : 1 < r) :
      ∃ U : MultiplierOp d (lpIndex r), ‖U‖ ≤ 2 ^ n ∧ HasSymbol U m :=
    iterates d (by rw [lpIndex_eq hr.le]; exact ENNReal.one_lt_ofReal.mpr hr)
      (by rw [lpIndex_eq hr.le]; exact ENNReal.ofReal_lt_top) hn hsp htp n
  obtain ⟨U, _, hu⟩ := aux 2 (by norm_num)
  obtain ⟨V, hV, hv⟩ := aux q hq
  obtain ⟨W, _, hw⟩ := aux p hp
  have hU := two_bound (by positivity) hm hu
  refine op_test hp (by positivity) hm hw ((hi hu hv hw).trans ?_)
  rw [mul_pow,Real.rpow_pow_comm (by positivity),Real.rpow_pow_comm (by positivity)]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hU (by linarith))
    (Real.rpow_le_rpow (norm_nonneg _) hV ht.le) (by positivity) (by positivity)
end PilotLean.B.Heat

end
