module

public import Unconditional.DoubleSum
public import Unconditional.LambdaKernel

@[expose] public section

/-! Probability contractions for the two scalar sums in the double
summation argument. The kernels can be singular. We use almost-everywhere
statements throughout, so the input functions need not be Borel versions. -/

noncomputable section
namespace Unconditional.DoubleSum
open MeasureTheory Finset
open scoped ENNReal

variable {d : ℕ}

theorem full_probability (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t) :
    ∃ μ : Measure (Point d), IsProbabilityMeasure μ ∧ ∀ (f : Point d → ℝ) (x : Point d),
      full s t f x = ∫ y, f (x-y) ∂μ := by
  obtain ⟨μ, hμ, h, _⟩ := smoothOther_probability s ht
  refine ⟨μ,hμ,?_⟩
  intro f x
  apply Complex.ofReal_injective
  rw [full, ← integral_complex_ofReal, ← integral_complex_ofReal]
  simpa only [smoothOther, Complex.real_smul, Complex.ofReal_mul] using
    h (fun y => (f y : ℂ)) x

variable (μ : Measure (Point d)) [IsProbabilityMeasure μ]

private theorem trans_quasi :
    QuasiMeasurePreserving (fun z : Point d × Point d => z.1 - z.2)
      (volume.prod μ) volume := by
  refine QuasiMeasurePreserving.prod_of_left (measurable_fst.sub measurable_snd).aemeasurable ?_
  refine ae_of_all _ fun y => ?_
  simpa only [sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure (Point d)) (-y)).quasiMeasurePreserving

private theorem sum_eNorm (s : Finset (Fin d)) (f : Fin d → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) : ‖∑ i ∈ s, f i‖ₑ = ∑ i ∈ s, ‖f i‖ₑ := by
  rw [← ofReal_norm, Real.norm_of_nonneg (sum_nonneg h),
    ENNReal.ofReal_sum_of_nonneg h]
  exact sum_congr rfl fun i hi => by rw [← ofReal_norm, Real.norm_of_nonneg (h i hi)]

private theorem sum_contracted (s : Finset (Fin d)) (f : Fin d → Point d → ℝ)
    (hm : ∀ i ∈ s, AEStronglyMeasurable (f i) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    {p : ℝ} (hp : 1 ≤ ENNReal.ofReal p) :
    eLpNorm (fun x => ∑ i ∈ s, ∫ y, f i (x-y) ∂μ) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x => ∑ i ∈ s, f i x) (ENNReal.ofReal p) volume := by
  let g (x : Point d) := ∑ i ∈ s, f i x
  let F (z : Point d × Point d) := g (z.1 - z.2)
  have hg : AEStronglyMeasurable g volume := Finset.aestronglyMeasurable_fun_sum s hm
  have hF : AEStronglyMeasurable F (volume.prod μ) :=
    hg.comp_quasiMeasurePreserving (trans_quasi μ)
  have hp0 : 0 < p := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp hp)
  have he : eLpNorm F (ENNReal.ofReal p) (volume.prod μ) = eLpNorm g (ENNReal.ofReal p) volume := by
    apply (ENNReal.orderIsoRpow p hp0).injective
    change eLpNorm F (ENNReal.ofReal p) (volume.prod μ) ^ p =
      eLpNorm g (ENNReal.ofReal p) volume ^ p
    rw [norm_pow_eq hp0 hF, lintegral_prod_symm _ (hF.eNorm.pow_const p)]
    have hv (y : Point d) : (∫⁻ x, ‖F (x,y)‖ₑ ^ p) = eLpNorm g (ENNReal.ofReal p) volume ^ p := by
      have hh := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p) hg
        (measurePreserving_add_right (volume : Measure (Point d)) (-y))
      rw [← hh, norm_pow_eq hp0 (hg.comp_measurePreserving
        (measurePreserving_add_right (volume : Measure (Point d)) (-y)))]
      simp only [Function.comp_apply, F, sub_eq_add_neg]
    simp_rw [hv]
    simp
  have has : ∀ᵐ x ∂volume, ∀ i ∈ s, AEStronglyMeasurable (fun y => f i (x-y)) μ := by
    refine (ae_ball_iff s.countable_toSet).mpr ?_
    intro i hi
    exact ((hm i hi).comp_quasiMeasurePreserving (trans_quasi μ)).prodMk_left
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  have hsum : AEStronglyMeasurable (fun x => ∑ i ∈ s, ∫ y, f i (x-y) ∂μ) volume :=
    Finset.aestronglyMeasurable_fun_sum s fun i hi =>
      ((hm i hi).comp_quasiMeasurePreserving (trans_quasi μ)).integral_prod_right'
  rw [norm_pow_eq hp0 hsum, ← he, norm_pow_slices hp0 hF]
  refine lintegral_mono_ae ?_
  filter_upwards [has, hF.prodMk_left] with x hx hx'
  apply ENNReal.rpow_le_rpow _ hp0.le
  refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le hp)
  rw [eLpNorm_one_eq_lintegral_eNorm hx']
  change ‖∑ i ∈ s, ∫ y, f i (x-y) ∂μ‖ₑ ≤ ∫⁻ y, ‖∑ i ∈ s, f i (x-y)‖ₑ ∂μ
  rw [sum_eNorm _ _ (fun i hi => integral_nonneg (fun _ => hn i hi _))]
  have hh (y : Point d) : ‖∑ i ∈ s, f i (x-y)‖ₑ = ∑ i ∈ s, ‖f i (x-y)‖ₑ :=
    sum_eNorm _ _ fun i hi => hn i hi _
  simp_rw [hh]
  rw [lintegral_finsetSum' s (f := fun i y => ‖f i (x-y)‖ₑ) (fun i hi => (hx i hi).eNorm)]
  exact sum_le_sum fun _ _ => eNorm_integral_le_lintegral_eNorm _

theorem contract_product (d : ℕ) (s : Finset (Fin d)) (t : ℝ) (ht : 0 < t) (_ : t ≤ 1) :
    ContractMoments s (full s t) := by
  obtain ⟨ν,hν,h⟩ := full_probability s ht
  let : IsProbabilityMeasure ν := hν
  intro k m _ hp g hg
  unfold sumMom
  simp_rw [h]
  exact sum_contracted ν s (fun i => moment m (g i))
    (fun i hi => (hg i hi).aestronglyMeasurable.norm.pow (2*m))
    (fun _ _ _ => pow_nonneg (norm_nonneg _) _) hp

theorem contract_body (d : ℕ) (K : Body d) (hk : Isotropic K)
    (s : Finset (Fin d)) (t : ℝ) (ht : 0 < t) (_ : t ≤ 1) :
    ContractMoments s (full s t ∘ convolution K) := by
  obtain ⟨ν,hν,h⟩ := full_probability s ht
  let : IsProbabilityMeasure ν := hν
  let ρ := volume.restrict K.carrier
  have : IsProbabilityMeasure ρ := by
    constructor
    rw [show ρ = volume.restrict K.carrier from rfl, Measure.restrict_apply_univ, hk.1]
  intro k m _ hp g hg
  have hm (i : Fin d) (hi : i ∈ s) : AEStronglyMeasurable (moment m (g i)) volume :=
    (hg i hi).aestronglyMeasurable.norm.pow (2*m)
  have hm' (i : Fin d) (hi : i ∈ s) :
      AEStronglyMeasurable (convolution K (moment m (g i))) volume :=
    ((hm i hi).comp_quasiMeasurePreserving (trans_quasi ρ)).integral_prod_right'
  have hn (i : Fin d) (_ : i ∈ s) (x : Point d) : 0 ≤ moment m (g i) x :=
    pow_nonneg (norm_nonneg _) _
  unfold sumMom
  simp only [Function.comp_apply, h]
  exact (sum_contracted ν s (fun i => convolution K (moment m (g i))) hm'
    (fun i hi _ => integral_nonneg fun _ => hn i hi _) hp).trans
      (sum_contracted ρ s (fun i => moment m (g i)) hm hn hp)

end Unconditional.DoubleSum
