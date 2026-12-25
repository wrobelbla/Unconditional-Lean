module

public import Unconditional.Operators
public import Unconditional.SliceMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
namespace Unconditional
open Filter MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace ProbConv

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {a : ℝ≥0∞} [Fact (1 ≤ a)] {u : Ω → Euclid d}

/-- Translate the space variable by a random vector. -/
def shift (u : Ω → Euclid d) (z : Euclid d × Ω) := z.1 - u z.2

private theorem qmp (hu : Measurable u) :
    QuasiMeasurePreserving (shift u) (volume.prod μ) volume := by
  refine QuasiMeasurePreserving.prod_of_left (measurable_fst.sub (hu.comp measurable_snd)).aemeasurable ?_
  refine ae_of_all _ fun y => ?_
  simpa only [shift, sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure (Euclid d)) (-(u y))).quasiMeasurePreserving

def smooth (μ : Measure Ω) (u : Ω → Euclid d) (f : Euclid d → ℂ) (x : Euclid d) : ℂ :=
  ∫ ω, f (x - u ω) ∂μ

private theorem random_norm {p : ℝ} (hp : 0 < p) {f : Euclid d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hu : Measurable u) :
    let F := f ∘ shift u
    MemLp F (ENNReal.ofReal p) (volume.prod μ) ∧
      eLpNorm F (ENNReal.ofReal p) (volume.prod μ) = eLpNorm f (ENNReal.ofReal p) volume := by
  intro F
  have hm : AEStronglyMeasurable F (volume.prod μ) := hf.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp hu)
  have he : eLpNorm F (ENNReal.ofReal p) (volume.prod μ) =
      eLpNorm f (ENNReal.ofReal p) volume := by
    apply (ENNReal.orderIsoRpow p hp).injective
    change eLpNorm F (ENNReal.ofReal p) (volume.prod μ) ^ p = eLpNorm f (ENNReal.ofReal p) volume ^ p
    rw [norm_pow_eq hp hm, lintegral_prod_symm _ (hm.eNorm.pow_const p)]
    have hv (y : Ω) : (∫⁻ x, ‖F (x,y)‖ₑ ^ p) = eLpNorm f (ENNReal.ofReal p) volume ^ p := by
      have hh := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) hf.aestronglyMeasurable
        (measurePreserving_add_right (volume : Measure (Euclid d)) (-(u y)))
      rw [← hh, norm_pow_eq hp (hf.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_right (volume : Measure (Euclid d)) (-(u y))))]
      simp only [Function.comp_apply, F, shift, sub_eq_add_neg]
    simp_rw [hv]
    simp
  exact ⟨he.trans_lt hf.eLpNorm_lt_top, he⟩

omit [Fact (1 ≤ a)] in
private theorem estimate {f : Euclid d → ℂ} (ha : 1 ≤ a) (ha' : a < ⊤)
    (hf : MemLp f a volume) (hu : Measurable u) :
    MemLp (smooth μ u f) a volume ∧ eLpNorm (smooth μ u f) a volume ≤ eLpNorm f a volume ∧
      ∀ᵐ x ∂volume, Integrable (fun ω => f (x-u ω)) μ := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le ha).ne' ha'.ne
  rw [← ENNReal.ofReal_toReal ha'.ne] at hf ha ⊢
  obtain ⟨hF, hF'⟩ := random_norm (μ := μ) hp hf hu
  have hs := memLp_slices_ae hp hF
  have he : eLpNorm (smooth μ u f) (ENNReal.ofReal a.toReal) volume ≤
      eLpNorm f (ENNReal.ofReal a.toReal) volume := by
    apply (ENNReal.rpow_le_rpow_iff hp).mp
    have hsm : AEStronglyMeasurable (smooth μ u f) volume :=
      hF.aestronglyMeasurable.integral_prod_right'
    rw [norm_pow_eq hp hsm, ← hF',
      norm_pow_slices hp hF.aestronglyMeasurable]
    apply lintegral_mono_ae
    filter_upwards [hs] with x hx
    apply ENNReal.rpow_le_rpow _ hp.le
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le ha))
  exact ⟨he.trans_lt hf.eLpNorm_lt_top, he, hs.mono fun _ hx => hx.integrable ha⟩

theorem smooth_congr {f g : Euclid d → ℂ}
    (h : f =ᵐ[volume] g) (hu : Measurable u) : smooth μ u f =ᵐ[volume] smooth μ u g := by
  have h' := (qmp (μ := μ) hu).ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h'] with x hx
  exact integral_congr_ae hx

abbrev E (d : ℕ) (a : ℝ≥0∞) := Lp ℂ a (volume : Measure (Euclid d))

theorem young (ha : 1 ≤ a) (ha' : a < ⊤) (hu : Measurable u) :
    ∃ C : E d a →L[ℂ] E d a, ‖C‖ ≤ 1 ∧ ∀ f : E d a,
      (C f : Euclid d → ℂ) =ᵐ[volume] smooth μ u f := by
  have H (f : E d a) := estimate (μ := μ) ha ha' (Lp.memLp f) hu
  let T (f : E d a) : E d a := (H f).1.toLp _
  have ht (f : E d a) : (T f : Euclid d → ℂ) =ᵐ[volume] smooth μ u f := (H f).1.coeFn_toLp
  let L : E d a →ₗ[ℂ] E d a := {
    toFun := T
    map_add' := by
      intro f g
      apply Lp.ext
      refine ((ht _).trans (smooth_congr (Lp.coeFn_add f g) hu)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
      filter_upwards [ht f, ht g, (H f).2.2, (H g).2.2] with x hx hy hf hg
      simp only [smooth, Pi.add_apply, hx, hy, integral_add hf hg]
    map_smul' := by
      intro c f
      apply Lp.ext
      refine ((ht _).trans (smooth_congr (Lp.coeFn_smul c f) hu)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
      filter_upwards [ht f] with x hx
      simp only [smooth, Pi.smul_apply, hx, integral_smul, RingHom.id_apply] }
  have hn (f : E d a) : ‖L f‖ ≤ 1 * ‖f‖ := by
    change ‖T f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ht f)]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (H f).2.1
  exact ⟨L.mkContinuous 1 hn, LinearMap.mkContinuous_norm_le L zero_le_one hn, ht⟩

private theorem translated (g : Euclid d → ℂ) (y ξ : Euclid d) :
    (∫ x, Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) * g (x-y)) =
      Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * Complex.I) * 𝓕 g ξ := by
  rw [← integral_add_right_eq_self (fun x => Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) *
    Complex.I) * g (x-y)) y, Real.fourier_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right, inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
    smul_eq_mul]
  ring

theorem fourier_smooth (hu : Measurable u) {g : Euclid d → ℂ} (hg : Integrable g) :
    Integrable (smooth μ u g) ∧ ∀ ξ : Euclid d, 𝓕 (smooth μ u g) ξ =
      (∫ ω, Complex.exp (↑(-2 * Real.pi * ⟪u ω, ξ⟫) * Complex.I) ∂μ) * 𝓕 g ξ := by
  have hF : Integrable (g ∘ shift u) (volume.prod μ) := by
    have h := (random_norm (μ := μ) one_pos (f := g)
      (by simp only [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.mpr hg) hu).1
    rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at h
  refine ⟨hF.integral_prod_left, ?_⟩
  intro ξ
  let e (x : Euclid d) := Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hi : Integrable (fun z : Euclid d × Ω => e z.1 * g (z.1-u z.2)) (volume.prod μ) := by
    apply hF.mono (he.aestronglyMeasurable.comp_fst.mul hF.1)
    filter_upwards with z
    rw [Pi.mul_apply, norm_mul, show ‖e z.1‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  rw [Real.fourier_eq', ← integral_mul_const]
  simp only [smul_eq_mul, smooth, ← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => translated g (u ω) ξ

theorem smooth_continuous (hu : Measurable u) {g : Euclid d → ℂ} (hc : Continuous g)
    {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) : Continuous (smooth μ u g) := by
  unfold smooth
  refine continuous_of_dominated ?_ ?_ (integrable_const C) ?_
  · exact fun x => (hc.measurable.comp (measurable_const.sub hu)).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun ω => hb _
  · exact ae_of_all _ fun ω => hc.comp (continuous_id.sub continuous_const)

theorem smooth_bound (hu : Measurable u) {g : Euclid d → ℂ} (hc : Continuous g)
    {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) (x : Euclid d) : ‖smooth μ u g x‖ ≤ C := by
  apply (norm_integral_le_integral_norm _).trans
  have hm : AEStronglyMeasurable (fun ω => g (x - u ω)) μ := (hc.measurable.comp ((measurable_const (a := x)).sub hu)).aestronglyMeasurable
  have hi : Integrable (fun ω => g (x - u ω)) μ :=
    (integrable_const C).mono' hm (ae_of_all _ fun _ => hb _)
  exact (integral_mono hi.norm (integrable_const C) (fun _ => hb _)).trans_eq (by simp)

end ProbConv
end Unconditional
