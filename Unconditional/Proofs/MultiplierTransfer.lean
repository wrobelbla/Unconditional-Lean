module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Unconditional.Paper
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section
/-! Transfer of multiplier estimates under dilation and integration. -/
namespace PilotLean.B.Transfer
open MeasureTheory Filter Unconditional Unconditional.Reduction
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace
variable {d : ℕ} {t q M : ℝ}

def op (m : Point d → ℂ) (f : Euclid d → ℂ) (x : Euclid d) : ℂ :=
  𝓕⁻ (fun ξ : Euclid d => m (fun j => ξ j) * 𝓕 f ξ) x

theorem ft_scale (f : Euclid d → ℂ) (ξ : Euclid d) (t : ℝ) :
    𝓕 (fun y => f (t • y)) (t • ξ) =
      |(t ^ Module.finrank ℝ (Euclid d))⁻¹| • 𝓕 f ξ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← Measure.integral_comp_smul]
  simp_rw [real_inner_smul_left, real_inner_smul_right]

theorem op_scale (m : Point d → ℂ) (f : Euclid d → ℂ) (ht : t ≠ 0) :
    op m (fun y => f (t • y)) = fun x => op (fun ξ => m (t • ξ)) f (t • x) := by
  funext x
  unfold op
  have hc : |(t ^ Module.finrank ℝ (Euclid d))⁻¹| ≠ 0 := by positivity
  apply smul_right_injective ℂ hc
  dsimp only
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← Measure.integral_comp_smul, ← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  dsimp only
  rw [ft_scale, real_inner_smul_left, real_inner_smul_right]
  rw [show t • (fun j => ξ j) = (fun j => t • ξ j) from rfl]
  simp only [Complex.real_smul, smul_eq_mul, PiLp.smul_apply]
  ring

theorem norm_scale (f : Euclid d → ℂ) (ht : t ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (fun y => f (t • y)) p volume =
      (ENNReal.ofReal |(t ^ Module.finrank ℝ (Euclid d))⁻¹|) ^ (1 / p).toReal *
        eLpNorm f p volume := by
  have hem : MeasurableEmbedding (fun y : Euclid d => t • y) :=
    (LinearEquiv.smulOfNeZero ℝ (Euclid d) t ht).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [← Function.comp_def f (fun y : Euclid d => t • y),
      ← hem.eLpNorm_map_measure, Measure.map_addHaar_smul _ ht,
      eLpNorm_smul_measure_of_ne_zero (by positivity)]
  rfl

theorem scale_bound {m : Point d → ℂ} (ht : t ≠ 0) (h : testBound m q M) :
    testBound (fun ξ => m (t • ξ)) q M := by
  intro f
  let e := (LinearEquiv.smulOfNeZero ℝ (Euclid d) t ht).toContinuousLinearEquiv
  have h' := h (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f)
  change eLpNorm (op m (fun y => f (t • y))) _ volume ≤
    ENNReal.ofReal M * eLpNorm (fun y => f (t • y)) _ volume at h'
  rw [op_scale _ _ ht, norm_scale _ ht, norm_scale _ ht, mul_left_comm (ENNReal.ofReal M),
    ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)] at h'
  exact h'
theorem weighted {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {ρ : Measure ℝ} [SFinite ρ] {F : X → ℝ → ℂ} {B : ℝ≥0∞}
    (hq : 1 ≤ q) {k : ℝ → ℝ} (hkm : Measurable k) (hk : Integrable k ρ)
    (hm : Measurable (Function.uncurry F))
    (h : ∀ᵐ u ∂ρ, eLpNorm (fun x => F x u) (ENNReal.ofReal q) μ ≤ B) :
    eLpNorm (fun x => ∫ u, k u • F x u ∂ρ) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (∫ u, |k u| ∂ρ) * B := by
  let w (u : ℝ) := ‖k u‖ₑ
  let K := ∫⁻ u, w u ∂ρ
  have hw : Measurable w := hkm.eNorm
  have hK : ENNReal.ofReal (∫ u, |k u| ∂ρ) = K :=
    ofReal_integral_norm_eq_lintegral_eNorm hk
  rw [hK]
  by_cases h₀ : K = 0
  · have hk₀ := (lintegral_eq_zero_iff hw).mp h₀
    have hz : (fun x => ∫ u, k u • F x u ∂ρ) = (0 : X → ℂ) := by
      funext x
      change _ = (0 : ℂ)
      rw [← integral_zero ℝ ℂ (μ := ρ)]
      apply integral_congr_ae
      filter_upwards [hk₀] with u hu
      simp [eNorm_eq_zero.mp (show ‖k u‖ₑ = 0 from hu)]
    rw [hz, eLpNorm_zero]
    exact bot_le
  have ht : K ≠ ⊤ := (hasFiniteIntegral_iff_eNorm.mp hk.2).ne
  let ν := K⁻¹ • ρ.withDensity w
  have hac : ν ≪ ρ := (withDensity_absolutelyContinuous ρ w).smul_left K⁻¹
  have : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h₀ ht
  have hme : Measurable (fun z : X × ℝ => k z.2 • F z.1 z.2) :=
    (hkm.comp measurable_snd).smul hm
  have hmi := (hme.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  rw [← eLpNorm_eNorm _ hmi.aestronglyMeasurable]
  refine mixture_bound (ν := ν) hq _ (fun x u => K * ‖F x u‖ₑ) _
    hmi.eNorm.aestronglyMeasurable (measurable_const.mul hm.eNorm) ?_ ?_
  · refine ae_of_all _ fun x => ?_
    have hf : Measurable (F x) := hm.comp (measurable_const.prodMk measurable_id)
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    rw [lintegral_const_mul _ hf.eNorm]
    unfold ν
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h₀ ht,
      one_mul, lintegral_withDensity_eq_lintegral_mul _ hw hf.eNorm]
    exact lintegral_mono fun u => le_of_eq (eNorm_smul _ _)
  · filter_upwards [hac.ae_le h] with u hu
    have hf : Measurable (fun x => F x u) := hm.comp (measurable_id.prodMk measurable_const)
    rw [eLpNorm_const_mul_ennreal hf.eNorm.aestronglyMeasurable,
      eLpNorm_eNorm _ hf.aestronglyMeasurable]
    exact mul_le_mul_right hu _

def ker (m : Point d → ℂ) (s : ℝ) (f : 𝓢(Euclid d, ℂ))
    (x : Euclid d) (u : ℝ) (ξ : Euclid d) : ℂ :=
  Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) •
    (m ((s+u) • (fun j => ξ j)) * 𝓕 f ξ)

theorem ker_meas {m : Point d → ℂ} (hm : Measurable m) (s : ℝ)
    (f : 𝓢(Euclid d, ℂ)) :
    Measurable (fun z : (Euclid d × ℝ) × Euclid d => ker m s f z.1.1 z.1.2 z.2) := by
  have hc : Continuous (fun z : (Euclid d × ℝ) × Euclid d =>
      (s + z.1.2) • (fun j => z.2 j)) :=
    (continuous_const.add (continuous_snd.comp continuous_fst)).smul
      ((PiLp.continuous_ofLp _ _).comp continuous_snd)
  have he : Continuous (fun z : (Euclid d × ℝ) × Euclid d =>
      Complex.exp (↑(2 * Real.pi * ⟪z.2, z.1.1⟫) * Complex.I)) := by fun_prop
  exact he.measurable.smul ((hm.comp hc.measurable).mul
    ((𝓕 f).continuous.measurable.comp measurable_snd))

theorem joint {m : Point d → ℂ} (hm : Measurable m) (s : ℝ) (f : 𝓢(Euclid d, ℂ)) :
    Measurable (Function.uncurry (fun x u => op (fun ξ => m ((s+u) • ξ)) f x)) := by
  simp only [op, Real.fourierInv_eq']
  exact ((ker_meas hm s f).stronglyMeasurable.integral_prod_right').measurable

theorem ker_int {m : Point d → ℂ} {s α D : ℝ} (hs : 1 ≤ s) (hm : Measurable m)
    (hg : ∀ (r : ℝ), 1 ≤ r → ∀ ξ : Euclid d,
      ‖m (r • (fun i => ξ i))‖ ≤ D * r^α * (1 + ‖ξ‖))
    {k : ℝ → ℝ} (hkm : Measurable k)
    (hk' : IntegrableOn (fun u => |k u| * (s+u)^α) (Set.Ioi 0))
    (f : 𝓢(Euclid d, ℂ)) (x : Euclid d) :
    Integrable (Function.uncurry (fun u ξ => k u • ker m s f x u ξ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hi : Integrable (fun ξ : Euclid d => (1 + ‖ξ‖) * ‖𝓕 f ξ‖) := by
    have hpow := (𝓕 f).integrable_pow_mul volume 1
    simp only [pow_one] at hpow
    simpa only [add_mul, one_mul] using (𝓕 f).integrable.norm.add hpow
  unfold IntegrableOn at hk'
  have ha := hk'.mul_prod (hi.const_mul D)
  refine ha.mono' ?_ ?_
  · exact ((hkm.comp measurable_fst).smul ((ker_meas hm s f).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
  · have hu := Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (ν := (volume : Measure (Euclid d)))
    filter_upwards [hu.ae (ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))))] with z hz
    have hz' : 0 < z.1 := hz
    simp only [Function.uncurry, ker, norm_smul, Real.norm_eq_abs, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hg (s+z.1) (by linarith) z.2) (norm_nonneg _)) (abs_nonneg (k z.1))).trans
    exact le_of_eq (by ring)

theorem op_avg {m : Point d → ℂ} {s α D : ℝ} (hs : 1 ≤ s) (hm : Measurable m)
    (hg : ∀ (r : ℝ), 1 ≤ r → ∀ ξ : Euclid d,
      ‖m (r • (fun i => ξ i))‖ ≤ D * r^α * (1 + ‖ξ‖))
    {k : ℝ → ℝ} (hkm : Measurable k)
    (hk' : IntegrableOn (fun u => |k u| * (s+u)^α) (Set.Ioi 0))
    (f : 𝓢(Euclid d, ℂ)) :
    op (fun ξ => ∫ u in Set.Ioi (0:ℝ), k u • m ((s+u) • ξ)) f =
      (fun x => ∫ u in Set.Ioi (0:ℝ), k u • op (fun ξ => m ((s+u) • ξ)) f x) := by
  funext x
  simp only [op, Real.fourierInv_eq']
  have he := integral_integral_swap (ker_int hs hm hg hkm hk' f x)
  simp only [integral_smul, ker, SchwartzMap.fourier_coe] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← integral_mul_const, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [Complex.real_smul, smul_eq_mul]
  ring

theorem transfer {d : ℕ} {m : Point d → ℂ} {q M s α : ℝ} (hq : 1 < q) (hM : 0 < M)
    (hs : 1 ≤ s) (_ha : 0 < α) (_ha' : α < 1) (hm : Measurable m)
    (hg : ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : ℝ), 1 ≤ r → ∀ ξ : Euclid d,
      ‖m (r • (fun i => ξ i))‖ ≤ D * r^α * (1 + ‖ξ‖))
    (h : Unconditional.Reduction.testBound m q M) (k : ℝ → ℝ) (hkm : Measurable k)
    (hk : IntegrableOn k (Set.Ioi 0))
    (hk' : IntegrableOn (fun u => |k u| * (s+u)^α) (Set.Ioi 0)) :
    Unconditional.Reduction.testBound
      (fun ξ => ∫ u in Set.Ioi (0:ℝ), k u • m ((s+u) • ξ)) q
      ((∫ u in Set.Ioi (0:ℝ), |k u|) * M) := by
  intro f
  obtain ⟨D, _, hg⟩ := hg
  change eLpNorm (op (fun ξ => ∫ u in Set.Ioi (0:ℝ), k u • m ((s+u) • ξ)) f)
    (ENNReal.ofReal q) volume ≤ _
  rw [op_avg hs hm hg hkm hk' f, ENNReal.ofReal_mul' hM.le, mul_assoc]
  refine weighted (ρ := volume.restrict (Set.Ioi (0 : ℝ)))
    (μ := (volume : Measure (Euclid d)))
    (F := fun x u => op (fun ξ => m ((s+u) • ξ)) f x)
    (B := ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal q) volume)
    hq.le hkm hk (joint hm s f) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  have hu' : 0 < u := hu
  exact scale_bound (t := s+u) (by linarith) h f
end PilotLean.B.Transfer

end
