module

public import Unconditional.ColumnProductSpan
public import Unconditional.TestBound
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! Fourier transforms of the bounded convolution operators on test functions. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap RealInnerProductSpace ENNReal

variable {d : ℕ} {T : Rep}

abbrev toEu (d : ℕ) := (WithLp.equiv 2 (Fin d → ℝ)).symm
abbrev toPt (d : ℕ) := WithLp.equiv 2 (Fin d → ℝ)

theorem euMP (d : ℕ) : MeasurePreserving (toEu d) volume volume :=
  PiLp.volume_preserving_toLp (Fin d)

theorem ptMP (d : ℕ) : MeasurePreserving (toPt d) volume volume :=
  PiLp.volume_preserving_ofLp (Fin d)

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

theorem weighted_transform {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z : Ω → Point d} {b : Ω → ℂ} {m : Sym d}
    (hz : Measurable z) (hb : Integrable b μ) (hw : Weighted μ z b m)
    (f : 𝓢(Euclid d, ℂ)) :
    let g (x : Euclid d) := ∫ y, b y * f (x - toEu d (z y)) ∂μ
    Continuous g ∧ Integrable g ∧ ∀ ξ : Euclid d, 𝓕 g ξ = m (toPt d ξ) * 𝓕 (f : Euclid d → ℂ) ξ := by
  intro g
  let u := toEu d ∘ z
  have hu : Measurable u := (euMP d).measurable.comp hz
  let F (a : Euclid d × Ω) := b a.2 * f (a.1 - u a.2)
  have hi : Integrable F (volume.prod μ) := by
    have hm : AEStronglyMeasurable F (volume.prod μ) :=
      hb.1.comp_snd.mul ((f.continuous.measurable.comp
        (measurable_fst.sub (hu.comp measurable_snd))).aestronglyMeasurable)
    refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ (fun y => ?_), ?_⟩
    · have h := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr
        (f.integrable (μ := volume))).comp_measurePreserving (measurePreserving_add_right volume (-(u y))))
      simpa only [Function.comp_def, sub_eq_add_neg, F] using h.const_mul (b y)
    · have h (y : Ω) : (∫ x, ‖F (x,y)‖) = ‖b y‖ * ∫ x, ‖f x‖ := by
        simp only [F, norm_mul, integral_const_mul, sub_eq_add_neg]
        rw [integral_add_right_eq_self (fun x => ‖f x‖)]
      simp_rw [h]
      exact hb.norm.mul_const _
  refine ⟨?_, hi.integral_prod_left, ?_⟩
  · have hm (x : Euclid d) : AEStronglyMeasurable (fun y => F (x,y)) μ :=
      hb.1.mul ((f.continuous.measurable.comp (measurable_const.sub hu)).aestronglyMeasurable)
    refine continuous_of_dominated hm ?_ (hb.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 f)) ?_
    · intro x
      exact ae_of_all _ fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (f.norm_le_seminorm ℝ _) (norm_nonneg _)
    · exact ae_of_all _ fun y => continuous_const.mul (f.continuous.comp
        (continuous_id.sub continuous_const))
  · intro ξ
    let e (x : Euclid d) := Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I)
    have he : Continuous e := by unfold e; fun_prop
    have hi' : Integrable (fun a : Euclid d × Ω => e a.1 * F a) (volume.prod μ) := by
      apply hi.mono (he.aestronglyMeasurable.comp_fst.mul hi.1)
      filter_upwards with a
      rw [Pi.mul_apply, norm_mul, show ‖e a.1‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
    rw [Real.fourier_eq', ← hw (toPt d ξ), ← integral_mul_const]
    change (∫ x, e x * ∫ y, F (x,y) ∂μ) = _
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap hi']
    apply integral_congr_ae
    filter_upwards with y
    have hdot : ⟪u y, ξ⟫ = dot (z y) (toPt d ξ) := by
      rw [PiLp.inner_apply, dot]
      exact sum_congr rfl fun j _ => mul_comm (ξ j) (z y j)
    simp only [F, mul_left_comm (e _) (b y), integral_const_mul]
    rw [show (∫ x, e x * f (x-u y)) = _ from translated f (u y) ξ, hdot]
    ring

set_option maxHeartbeats 560000 in
theorem symbol_on_test (h : KernelAction T) {m : Sym d} (hm : KernelSpan m)
    (f : 𝓢(Euclid d, ℂ)) (a : X d 2) (ha : ⇑a =ᵐ[volume] f ∘ toEu d) :
    ∃ g : Euclid d → ℂ, Continuous g ∧ Integrable g ∧
      ⇑(T d 2 m a) =ᵐ[volume] g ∘ toEu d ∧
      ∀ ξ : Euclid d, 𝓕 g ξ = m (toPt d ξ) * 𝓕 (f : Euclid d → ℂ) ξ := by
  induction hm with
  | kernel μ z b m hz hb hw =>
    obtain ⟨hc, hi, he⟩ := weighted_transform hz hb hw f
    refine ⟨_, hc, hi, ?_, he⟩
    refine (h d 2 (by norm_num) _ μ z b m hz hb hw a (f ∘ toEu d) ha).trans ?_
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

end Unconditional.ColumnCalc
