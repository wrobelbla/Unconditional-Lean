module

public import Unconditional.Proofs.FourierPhase
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! Fourier model for regularized averages and transfer to the maximal estimate. -/

noncomputable section
namespace PilotLean.C.Transfer
open MeasureTheory Filter Unconditional Unconditional.Reduction Unconditional.ColumnCalc
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace

variable {d : ℕ} {a : ℝ≥0∞} [Fact (1 ≤ a)]

open PilotLean.Phase

theorem reg_le (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j : ℕ) (t : ℝ) (ξ : Point d) :
    ‖reg ν j t ξ‖ ≤ 1 := by
  rw [reg,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (phase_le _ _ _)).trans (phase_le _ _ _)

abbrev Action (d : ℕ) := (Point d → ℂ) → Point d → ℂ

def Acts (T : MultiplierOp d a) (U : Action d) : Prop :=
  ∀ (v : ProbConv.E d a) (f : Point d → ℂ), ⇑v =ᵐ[volume] f ∘ toPt d →
    ⇑(T v) =ᵐ[volume] U f ∘ toPt d

variable {U V : Action d} {m n : Point d → ℂ} {T W : MultiplierOp d a}

theorem id_data (d : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)] :
    ∃ T : MultiplierOp d a, ‖T‖ ≤ 1 ∧ HasSymbol T (fun _ => 1) ∧ Acts T id := by
  refine ⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.norm_id_le, ?_, fun _ _ h => h⟩
  intro f
  refine ⟨f, f.continuous, f.integrable, f.coeFn_toLp a volume, ?_, ?_⟩
  · exact ⟨_,fun x => f.norm_le_seminorm ℂ x⟩
  · filter_upwards with ξ
    simp only [one_mul]; rfl

theorem average_data (ha : a < ⊤) (htn : ‖T‖ ≤ 1) (ht : HasSymbol T m) (ht' : Acts T U)
    (ν : Measure (Point d)) [IsProbabilityMeasure ν] (t : ℝ) :
    ∃ W : MultiplierOp d a, ‖W‖ ≤ 1 ∧ HasSymbol W (m * dilatedPhase ν t) ∧
      Acts W (fun f => avg ν (U f) t) := by
  let u := fun x : Point d => toEu d (t • x)
  have hu : Measurable u :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp (by fun_prop)
  obtain ⟨C,hC,hc⟩ := ProbConv.young (μ := ν) (a := a) Fact.out ha hu
  refine ⟨C.comp T,(ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hC).trans htn),?_,?_⟩
  case refine_2 =>
    intro v f hv
    refine ((hc (T v)).trans (ProbConv.smooth_congr (ht' v f hv) hu)).trans ?_
    exact Filter.Eventually.of_forall fun x => rfl
  intro f
  obtain ⟨g,hg,hi,he,⟨B,hB⟩,hf⟩ := ht f
  obtain ⟨h₁,h₂⟩ := ProbConv.fourier_smooth (μ := ν) hu hi
  refine ⟨ProbConv.smooth ν u g, ProbConv.smooth_continuous hu hg hB, h₁,
    (hc _).trans (ProbConv.smooth_congr he hu), ⟨B,ProbConv.smooth_bound hu hg hB⟩, ?_⟩
  filter_upwards [hf] with ξ hξ
  have heq (x : Point d) : ⟪u x,ξ⟫ = dot (t • x) (fun j => ξ j) := by
    rw [PiLp.inner_apply, dot]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm (ξ j) ((t • x) j)
  rw [h₂, hξ, Pi.mul_apply, dilatedPhase]
  simp_rw [heq]
  ring

theorem regularized_data (ha : a < ⊤) (ν : Measure (Point d)) [IsProbabilityMeasure ν]
    (j : ℕ) (t : ℝ) :
    ∃ W : MultiplierOp d a, ‖W‖ ≤ 1 ∧ HasSymbol W (reg ν j t) ∧
      Acts W (fun f => regularized ν j f t) := by
  obtain ⟨T,htn,ht,ht'⟩ := id_data d a
  obtain ⟨S,hsn,hs,hs'⟩ := average_data ha htn ht ht' ν t
  obtain ⟨W,hwn,hw,hw'⟩ := average_data ha hsn hs hs' (scoreMeasure d 1) (t / 2^j)
  refine ⟨W,hwn,?_,hw'⟩
  have he : ((fun _ => (1:ℂ)) * dilatedPhase ν t) * dilatedPhase (scoreMeasure d 1) (t / 2^j) = reg ν j t := by
    funext ξ
    simp only [Pi.mul_apply, one_mul, reg]
  rwa [he] at hw

theorem sub_data (ht : HasSymbol T m) (ht' : Acts T U) (hw : HasSymbol W n) (hw' : Acts W V) :
    HasSymbol (T-W) (m-n) ∧ Acts (T-W) (U-V) := by
  refine ⟨?_,fun v f hv => (Lp.coeFn_sub _ _).trans ((ht' v f hv).sub (hw' v f hv))⟩
  have hw1 := hw.real_smul (-1)
  have hw2 : (-1:ℝ) • W = -W := by
    apply ContinuousLinearMap.ext
    intro x
    change (-1:ℝ) • (W x) = -(W x)
    exact neg_one_smul ℝ (W x)
  rw [hw2] at hw1
  simpa [sub_eq_add_neg, Pi.neg_def, Pi.add_def] using ht.add hw1

theorem op_bound {q K : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    {S : MultiplierOp d (ENNReal.ofReal q)} (hk : 0 ≤ K) (hs : HasSymbol S m)
    (hm : ∀ ξ, ‖m ξ‖ ≤ 2) (hb : testBound m q K) :
    ‖S‖ ≤ K := by
  apply S.opNorm_le_bound hk
  intro v
  refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure (Euclid d)))
    (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top).induction_on v
    (isClosed_le S.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro f
  obtain ⟨g,hg,hi,he,_,hF⟩ := hs f
  have hfc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hfi : Integrable (𝓕 g) := by
    have H : Integrable (𝓕 (f : Euclid d → ℂ)) :=
      (SchwartzMap.fourierTransformCLM ℂ f).integrable
    refine (H.norm.const_mul 2).mono hfc.aestronglyMeasurable ?_
    filter_upwards [hF] with ξ hξ
    rw [hξ,norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  have hinv : 𝓕⁻ (fun ξ : Euclid d => m (fun j => ξ j) * 𝓕 (f : Euclid d → ℂ) ξ) = g := by
    refine Eq.trans ?_ (hg.fourierInv_fourier_eq hi hfi)
    exact funext (Real.fourierInv_congr_ae (Filter.EventuallyEq.symm hF))
  have HH := hb f
  rw [hinv] at HH
  rw [SchwartzMap.toLpCLM_apply, Lp.norm_def, eLpNorm_congr_ae he, SchwartzMap.norm_toLp]
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (f.eLpNorm_lt_top (ENNReal.ofReal q) volume).ne) HH
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk] at h'

theorem estimate (ht : Acts T U) {K : ℝ} (hk : 0 ≤ K) (hn : ‖T‖ ≤ K)
    {f : Point d → ℂ} (hf : MemLp f a volume) :
    AEStronglyMeasurable (U f) volume ∧
    eLpNorm (U f) a volume ≤ ENNReal.ofReal K * eLpNorm f a volume := by
  have hv := hf.comp_measurePreserving (ptMP d)
  let v := hv.toLp _
  have he : ⇑(T v) ∘ toEu d =ᵐ[volume] U f :=
    (euMP d).quasiMeasurePreserving.ae (ht v f hv.coeFn_toLp)
  refine ⟨((Lp.memLp (T v)).aestronglyMeasurable.comp_measurePreserving (euMP d)).congr he, ?_⟩
  rw [← eLpNorm_congr_ae he, eLpNorm_comp_measurePreserving (Lp.memLp _).aestronglyMeasurable (euMP d),
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (ptMP d),
    ← eLpNorm_congr_ae hv.coeFn_toLp]
  apply (ENNReal.toReal_le_toReal (Lp.memLp (T v)).eLpNorm_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).eLpNorm_lt_top.ne)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
  exact (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem transfer {d : ℕ} (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j : ℕ)
    {q : ℝ} (hq : 1 < q) {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    (∀ t, AEStronglyMeasurable (regularized ν j f t) volume) ∧
    eLpNorm (regularized ν j f 1) (ENNReal.ofReal q) volume ≤
      eLpNorm f (ENNReal.ofReal q) volume ∧
    ∀ (s t K : ℝ), 0 ≤ K → testBound (reg ν j s - reg ν j t) q K →
      eLpNorm (regularized ν j f t - regularized ν j f s) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal q) volume := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le⟩
  have H := regularized_data (a := ENNReal.ofReal q) ENNReal.ofReal_lt_top ν j
  refine ⟨fun t => ?_,?_,?_⟩
  · obtain ⟨T,ht,_,ha⟩ := H t
    exact (estimate ha zero_le_one ht hf).1
  · obtain ⟨T,ht,_,ha⟩ := H 1
    have h := (estimate ha zero_le_one ht hf).2
    rwa [ENNReal.ofReal_one,one_mul] at h
  · intro s t K hk hb
    obtain ⟨S,_,hs,hs'⟩ := H s
    obtain ⟨T,_,ht,ht'⟩ := H t
    obtain ⟨hu,hu'⟩ := sub_data hs hs' ht ht'
    have hm (ξ : Point d) : ‖(reg ν j s - reg ν j t) ξ‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (reg_le ν j s ξ) (reg_le ν j t ξ)).trans_eq
        (by norm_num))
    rw [eLpNorm_sub_comm]
    exact (estimate hu' hk (op_bound hk hu hm hb) hf).2

end PilotLean.C.Transfer

end
