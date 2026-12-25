module

public import Unconditional.Proofs.BrunnMinkowski

@[expose] public section

/-! From a scalar heat multiplier bound to CowlingHeat. -/

open MeasureTheory Set Unconditional
open scoped ENNReal
noncomputable section
namespace PilotLean.A.Heat
open MeasureTheory Unconditional Unconditional.Reduction
open scoped FourierTransform ENNReal SchwartzMap RealInnerProductSpace Real
variable {d : ℕ}

def weight (m : Point d → ℂ) (f : 𝓢(Euclid d, ℂ)) (ξ : Euclid d) :=
  m (fun j => ξ j) * 𝓕 (f : Euclid d → ℂ) ξ

def response (m : Point d → ℂ) (f : 𝓢(Euclid d, ℂ)) := 𝓕⁻ (weight m f)

theorem weight_add (m : Point d → ℂ) (f g : 𝓢(Euclid d, ℂ)) :
    weight m (f+g) = weight m f + weight m g := by
  have he : 𝓕 ((f+g : 𝓢(Euclid d, ℂ)) : Euclid d → ℂ) =
      𝓕 (f : Euclid d → ℂ) + 𝓕 (g : Euclid d → ℂ) :=
    VectorFourier.fourierIntegral_add (e := Real.fourierChar) (L := innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner f.integrable g.integrable
  funext ξ
  simp only [weight,he,Pi.add_apply,mul_add]

theorem response_add {m : Point d → ℂ} (hi : ∀ f, Integrable (weight m f))
    (f g : 𝓢(Euclid d, ℂ)) :
    response m (f+g) = response m f + response m g := by
  unfold response
  rw [weight_add]
  exact VectorFourier.fourierIntegral_add (e := Real.fourierChar) (L := -innerₗ (Euclid d))
    Real.continuous_fourierChar continuous_inner.neg (hi f) (hi g)

theorem response_smul (m : Point d → ℂ) (c : ℂ) (f : 𝓢(Euclid d, ℂ)) :
    response m (c • f) = c • response m f := by
  have he : 𝓕 ((c • f : 𝓢(Euclid d, ℂ)) : Euclid d → ℂ) =
      c • 𝓕 (f : Euclid d → ℂ) :=
    VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ (Euclid d)) _ c
  have hw : weight m (c • f) = c • weight m f := by
    funext ξ
    simp only [weight,he,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  unfold response
  rw [hw]
  exact VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (-innerₗ (Euclid d)) _ c

variable {a : ℝ≥0∞} [Fact (1 ≤ a)] {m : Point d → ℂ} {B : ℝ}

theorem extend_response (ha : a ≠ ⊤) (hB : 0 ≤ B)
    (hi : ∀ f, Integrable (weight m f))
    (h : ∀ f, eLpNorm (response m f) a volume ≤ ENNReal.ofReal B * eLpNorm f a volume) :
    ∃ T : MultiplierOp d a, ‖T‖ ≤ B ∧ ∀ f : 𝓢(Euclid d, ℂ),
      (T (f.toLp a volume) : Euclid d → ℂ) =ᵐ[volume] response m f := by
  have hm (f : 𝓢(Euclid d, ℂ)) : MemLp (response m f) a volume :=
    (h f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp a volume).eLpNorm_lt_top)
  let S : 𝓢(Euclid d, ℂ) →ₗ[ℂ] Lp ℂ a (volume : Measure (Euclid d)) := {
    toFun := fun f => (hm f).toLp (response m f)
    map_add' := by
      intro f g
      apply Lp.ext
      refine (hm (f+g)).coeFn_toLp.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
      rw [response_add hi]
      exact ((hm f).coeFn_toLp.add (hm g).coeFn_toLp).symm
    map_smul' := by
      intro c f
      apply Lp.ext
      refine (hm (c • f)).coeFn_toLp.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
      rw [response_smul]
      exact ((hm f).coeFn_toLp.const_smul c).symm }
  let e := (SchwartzMap.toLpCLM ℂ ℂ a (volume : Measure (Euclid d))).toLinearMap
  have hd : DenseRange e := SchwartzMap.denseRange_toLpCLM ha
  have hn (f : 𝓢(Euclid d, ℂ)) : ‖S f‖ ≤ B * ‖e f‖ := by
    change ‖(hm f).toLp _‖ ≤ B * ‖f.toLp a volume‖
    rw [Lp.norm_toLp, SchwartzMap.norm_toLp]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal (f.memLp a volume).eLpNorm_ne_top]
    exact h f
  refine ⟨S.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hd hB hn, ?_⟩
  intro f
  change (S.extendOfNorm e (e f) : Euclid d → ℂ) =ᵐ[volume] response m f
  rw [LinearMap.extendOfNorm_eq hd ⟨B,hn⟩]
  exact (hm f).coeFn_toLp

theorem realize (ha : a ≠ ⊤) (hB : 0 ≤ B)
    (hi : ∀ f, Continuous (weight m f) ∧ Integrable (weight m f))
    (hr : ∀ f, Integrable (response m f))
    (h : ∀ f, eLpNorm (response m f) a volume ≤ ENNReal.ofReal B * eLpNorm f a volume) :
    ∃ T : MultiplierOp d a, ‖T‖ ≤ B ∧ HasSymbol T m := by
  obtain ⟨T,htn,hT⟩ := extend_response ha hB (fun f => (hi f).2) h
  refine ⟨T,htn,?_⟩
  intro f
  obtain ⟨hc,hi'⟩ := hi f
  have ht : Continuous (response m f) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner.neg hi'
  refine ⟨response m f, ht, hr f, hT f, ?_, ?_⟩
  · exact ⟨∫ y, ‖weight m f y‖, fun x =>
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  · have hreg : Integrable (𝓕 (weight m f)) := by
      have hu := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hr f)).comp_measurePreserving
        (Measure.measurePreserving_neg (volume : Measure (Euclid d))))
      simpa only [response, Function.comp_def, Real.fourierInv_eq_fourier_neg, neg_neg] using hu
    exact ae_of_all _ fun ξ => congrFun (hc.fourier_fourierInv_eq hi' hreg) ξ

def radial (t : ℝ) (ξ : Point d) : ℂ :=
  ↑(Real.sqrt (t * ∑ j, ξ j ^ 2) * Real.exp (-Real.pi * (t * ∑ j, ξ j ^ 2)))

theorem radial_weight {t : ℝ} (ht : 0 < t) (f : 𝓢(Euclid d, ℂ)) :
    Continuous (weight (radial t) f) ∧ Integrable (weight (radial t) f) := by
  have hc : Continuous (𝓕 (f : Euclid d → ℂ) : Euclid d → ℂ) :=
    (SchwartzMap.fourierTransformCLM ℂ f).continuous
  have he : Continuous (heatEnergy (d := d) t) := by unfold heatEnergy; fun_prop
  have hh : Continuous (weight (radial t) f) :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp he).mul (Real.continuous_exp.comp (continuous_const.mul he)))).mul hc
  have hi : Integrable (𝓕 (f : Euclid d → ℂ) : Euclid d → ℂ) :=
    (SchwartzMap.fourierTransformCLM ℂ f).integrable
  refine ⟨hh, hi.mono hh.aestronglyMeasurable (ae_of_all _ ?_)⟩
  intro ξ
  rw [weight,radial,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hs := radial_gaussian_le (show 0 ≤ heatEnergy t ξ by unfold heatEnergy; positivity)
    (R := 1) zero_lt_one
  rw [one_pow, div_one] at hs
  exact mul_le_of_le_one_left (norm_nonneg _) hs

theorem radial_reg (hf : FractionalRegularity) {t : ℝ} (ht : 0 < t)
    (f : 𝓢(Euclid d, ℂ)) : Integrable (response (radial t) f) := by
  have he : weight (radial t) f = (fun ξ : Euclid d =>
      Complex.ofReal ((heatEnergy t ξ)^((1/2):ℝ) * Real.exp (-π * heatEnergy t ξ)) *
        𝓕 (f : Euclid d → ℂ) ξ) := by
    funext ξ
    unfold weight radial
    rw [Real.sqrt_eq_rpow]
    rfl
  rw [response, he]
  exact hf d t (1/2) π ht (by norm_num) Real.pi_pos f

theorem build (hf : FractionalRegularity)
    (h : ∀ p : ℝ, 1 < p → ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) (t : ℝ), 0 < t →
      Unconditional.Reduction.testBound (fun ξ : Point d =>
        ↑(Real.sqrt (t * ∑ j, ξ j ^ 2) * Real.exp (-Real.pi * (t * ∑ j, ξ j ^ 2)))) p B) :
    CowlingHeat := by
  intro p hp
  obtain ⟨B,hB,hpB⟩ := h p hp
  refine ⟨B,hB,?_⟩
  intro d a _ ha t ht
  have ha' : a ≠ ⊤ := by rw [ha]; exact ENNReal.ofReal_ne_top
  apply realize (m := radial t) ha' hB.le (radial_weight ht) (radial_reg hf ht)
  rw [ha]
  exact hpB d t ht

end PilotLean.A.Heat

end
