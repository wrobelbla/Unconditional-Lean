module

public import Unconditional.Proofs.MultiplierTransfer

@[expose] public section

/-! Transfer for a measurable family of symbols with uniform linear growth. -/

noncomputable section
namespace PilotLean.A.Transfer
open MeasureTheory Filter Unconditional Unconditional.Reduction
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace
variable {d : ℕ} {t q M : ℝ}
open PilotLean.B.Transfer (op weighted)
def ker (m : ℝ → Point d → ℂ) (f : 𝓢(Euclid d, ℂ))
    (x : Euclid d) (u : ℝ) (ξ : Euclid d) : ℂ :=
  Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) •
    (m u (fun j => ξ j) * 𝓕 f ξ)

theorem ker_meas {m : ℝ → Point d → ℂ} (hm : Measurable (Function.uncurry m))
    (f : 𝓢(Euclid d, ℂ)) :
    Measurable (fun z : (Euclid d × ℝ) × Euclid d => ker m f z.1.1 z.1.2 z.2) := by
  have hc : Continuous (fun z : (Euclid d × ℝ) × Euclid d =>
      (z.1.2,(fun j => z.2 j))) :=
    (continuous_snd.comp continuous_fst).prodMk ((PiLp.continuous_ofLp _ _).comp continuous_snd)
  have he : Continuous (fun z : (Euclid d × ℝ) × Euclid d =>
      Complex.exp (↑(2 * Real.pi * ⟪z.2, z.1.1⟫) * Complex.I)) := by fun_prop
  exact he.measurable.smul ((hm.comp hc.measurable).mul
    ((𝓕 f).continuous.measurable.comp measurable_snd))

theorem joint {m : ℝ → Point d → ℂ} (hm : Measurable (Function.uncurry m)) (f : 𝓢(Euclid d, ℂ)) :
    Measurable (Function.uncurry (fun x u => op (fun ξ => m u ξ) f x)) := by
  simp only [op, Real.fourierInv_eq']
  exact ((ker_meas hm f).stronglyMeasurable.integral_prod_right').measurable

theorem ker_int {m : ℝ → Point d → ℂ} {D : ℝ} (hm : Measurable (Function.uncurry m))
    (hg : ∀ (r : ℝ), 0 < r → ∀ ξ : Euclid d,
      ‖m r (fun i => ξ i)‖ ≤ D * (1 + ‖ξ‖))
    {k : ℝ → ℝ} (hkm : Measurable k)
    (hk' : IntegrableOn k (Set.Ioi 0))
    (f : 𝓢(Euclid d, ℂ)) (x : Euclid d) :
    Integrable (Function.uncurry (fun u ξ => k u • ker m f x u ξ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hi : Integrable (fun ξ : Euclid d => (1 + ‖ξ‖) * ‖𝓕 f ξ‖) := by
    have hpow := (𝓕 f).integrable_pow_mul volume 1
    simp only [pow_one] at hpow
    simpa only [add_mul, one_mul] using (𝓕 f).integrable.norm.add hpow
  unfold IntegrableOn at hk'
  have ha := hk'.abs.mul_prod (hi.const_mul D)
  refine ha.mono' ?_ ?_
  · exact ((hkm.comp measurable_fst).smul ((ker_meas hm f).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
  · have hu := Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (ν := (volume : Measure (Euclid d)))
    filter_upwards [hu.ae (ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))))] with z hz
    have hz' : 0 < z.1 := hz
    simp only [Function.uncurry, ker, norm_smul, Real.norm_eq_abs, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hg z.1 hz' z.2) (norm_nonneg _)) (abs_nonneg (k z.1))).trans
    exact le_of_eq (by ring)

theorem op_avg {m : ℝ → Point d → ℂ} {D : ℝ} (hm : Measurable (Function.uncurry m))
    (hg : ∀ (r : ℝ), 0 < r → ∀ ξ : Euclid d,
      ‖m r (fun i => ξ i)‖ ≤ D * (1 + ‖ξ‖))
    {k : ℝ → ℝ} (hkm : Measurable k)
    (hk' : IntegrableOn k (Set.Ioi 0))
    (f : 𝓢(Euclid d, ℂ)) :
    op (fun ξ => ∫ u in Set.Ioi (0:ℝ), k u • m u ξ) f =
      (fun x => ∫ u in Set.Ioi (0:ℝ), k u • op (fun ξ => m u ξ) f x) := by
  funext x
  simp only [op, Real.fourierInv_eq']
  have he := integral_integral_swap (ker_int hm hg hkm hk' f x)
  simp only [integral_smul, ker, SchwartzMap.fourier_coe] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← integral_mul_const, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [Complex.real_smul, smul_eq_mul]
  ring

theorem transfer {m : ℝ → Point d → ℂ} {D : ℝ} (hq : 1 < q)
    (hm : Measurable (Function.uncurry m))
    (hg : ∀ (r : ℝ), 0 < r → ∀ ξ : Euclid d,
      ‖m r (fun i => ξ i)‖ ≤ D * (1 + ‖ξ‖))
    {k : ℝ → ℝ} (hkm : Measurable k)
    (hk : IntegrableOn k (Set.Ioi 0))
    (h : ∀ s : ℝ, 0 < s → testBound (m s) q M) :
    testBound (fun ξ => ∫ s in Set.Ioi (0:ℝ), k s • m s ξ) q
      ((∫ s in Set.Ioi (0:ℝ), |k s|) * M) := by
  intro f
  change eLpNorm (op (fun ξ => ∫ s in Set.Ioi (0:ℝ), k s • m s ξ) f)
    (ENNReal.ofReal q) volume ≤ _
  rw [op_avg hm hg hkm hk f, ENNReal.ofReal_mul (integral_nonneg (fun _ => abs_nonneg _)), mul_assoc]
  refine weighted hq.le hkm hk (joint hm f) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using h s hs f

end PilotLean.A.Transfer

end
