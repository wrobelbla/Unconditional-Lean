module

public import Unconditional.Saving
public import Unconditional.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Fourier isometry and the first multiplier estimate

We use the real Euclidean inner product and its associated Lebesgue measure.
The Fourier transform has the phase `-2πi⟪x,ξ⟫`. Inversion and Fubini give
Plancherel on the Schwartz class.
-/

noncomputable section
namespace Unconditional
open Real MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem fourier_conjugate (f : V → ℂ) (x : V) :
    𝓕 (fun y => conj (f y)) x = conj (𝓕⁻ f x) := by
  rw [fourier_eq', fourierInv_eq', ← integral_conj]
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

/-- Parseval for functions to which pointwise Fourier inversion applies. -/
theorem fourier_square_integral {f : V → ℂ} (h : Continuous f) (hf : Integrable f)
    (hf' : Integrable (𝓕 f)) :
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have hg : Integrable (fun x => conj (𝓕 f x)) :=
    hf'.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf'.1)
      (ae_of_all _ fun x => by simp)
  have hpair : (∫ x, 𝓕 f x * conj (𝓕 f x)) =
      ∫ x, f x * 𝓕 (fun y => conj (𝓕 f y)) x := by
    simpa only [smul_eq_mul, flip_innerₗ] using!
      (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
        Real.continuous_fourierChar continuous_inner hf hg)
  simp_rw [fourier_conjugate, h.fourierInv_fourier_eq hf hf', Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at hpair
  rwa [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at hpair

/-- The `L²` norm equality in the notation used for the maximal theorem. -/
theorem fourier_isometry {f : V → ℂ} (h : Continuous f) (hf : Integrable f)
    (hf' : Integrable (𝓕 f)) (hf2 : MemLp f 2) (hf2' : MemLp (𝓕 f) 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [hf2'.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      hf2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, fourier_square_integral h hf hf']

theorem schwartz_plancherel (f : 𝓢(V, ℂ)) :
    eLpNorm (𝓕 (f : V → ℂ)) 2 volume = eLpNorm f 2 volume := by
  refine fourier_isometry f.continuous f.integrable ?_ (f.memLp 2 volume) ?_
  · simpa only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe] using
      (SchwartzMap.fourierTransformCLM ℂ f).integrable (μ := volume)
  · simpa only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe] using
      (SchwartzMap.fourierTransformCLM ℂ f).memLp 2 volume

private theorem memLp_two_of_inversion {g : V → ℂ} (h : Continuous g)
    (hg : Integrable g) (hg' : Integrable (𝓕 g)) : MemLp g 2 := by
  apply (memLp_two_iff_integrable_sq_norm hg.1).mpr
  apply (hg.norm.const_mul (∫ x, ‖𝓕 g x‖)).mono' (h.norm.pow 2).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  have hb : ‖g x‖ ≤ ∫ y, ‖𝓕 g y‖ := by
    calc
      _ = ‖𝓕⁻ (𝓕 g) x‖ := by rw [h.fourierInv_fourier_eq hg hg']
      _ ≤ _ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg ‖g x‖), sq]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- Bounded multipliers on test functions. Only the existence of a continuous
integrable output with the given Fourier transform is required. -/
theorem schwartz_multiplier_bound (f : 𝓢(V, ℂ)) (g : V → ℂ) {K : ℝ} (h : Continuous g)
    (hg : Integrable g) (hdom : ∀ᵐ ξ, ‖𝓕 g ξ‖ ≤ K * ‖𝓕 f ξ‖) :
    eLpNorm g 2 volume ≤ ENNReal.ofReal K * eLpNorm f 2 volume := by
  have hcg : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner hg
  have hf' : Integrable (𝓕 (f : V → ℂ)) := (SchwartzMap.fourierTransformCLM ℂ f).integrable
  have hf2' : MemLp (𝓕 (f : V → ℂ)) 2 volume := by
    simpa only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe] using
      (SchwartzMap.fourierTransformCLM ℂ f).memLp 2 volume
  have hg' := (hf'.norm.const_mul K).mono' hcg.aestronglyMeasurable hdom
  have hg2' := hf2'.of_le_mul hcg.aestronglyMeasurable hdom
  rw [← fourier_isometry h hg hg' (memLp_two_of_inversion h hg hg') hg2',
    ← schwartz_plancherel f]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcg.aestronglyMeasurable hdom 2

variable {d : ℕ}

/-- The multiplier of the first operator in the splitting, in coordinates. -/
def firstSymbol (G : Body d) (N : ℕ) (R u : ℝ) (ξ : Point d) : ℂ :=
  ((√(∑ i, ξ i ^ 2) * exp (-π * (∑ i, ξ i ^ 2) / R ^ 2) : ℝ) : ℂ) * multiplier G ξ *
    (dif u N (splitSymbol Finset.univ (heatGap ξ)) 0 : ℂ)

theorem firstSymbol_norm (G : Body d) (N : ℕ) {R u C c : ℝ} (hR : 0 < R)
    (hu : 0 ≤ u) (hNu : (N : ℝ) * u ≤ 1) (hC : 0 ≤ C) (hc : 0 < c)
    (hdec : ∀ ξ, ‖multiplier G ξ‖ ≤ C * exp (-c * ∑ i, min 1 (ξ i ^ 2))) (ξ : Point d) :
    ‖firstSymbol G N R u ξ‖ ≤ (C * (N.factorial : ℝ) * (π / c) ^ N) * R * u ^ N := by
  rw [firstSymbol, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos _).le), Real.norm_eq_abs]
  exact first_symbol_bound ξ N hR hu hNu hC hc (norm_nonneg _) (hdec ξ)

/-- Lemma 4.1 on Schwartz inputs, assuming Theorem 3.1 and the defining
Fourier identity of a continuous integrable output. -/
theorem first_operator_l2 (G : Body d) (N : ℕ) {R u C c : ℝ} (hR : 0 < R)
    (hu : 0 ≤ u) (hNu : (N : ℝ) * u ≤ 1) (hC : 0 ≤ C) (hc : 0 < c)
    (hdec : ∀ ξ, ‖multiplier G ξ‖ ≤ C * exp (-c * ∑ i, min 1 (ξ i ^ 2)))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (h : Continuous g) (hg : Integrable g)
    (hid : ∀ᵐ ξ, 𝓕 g ξ = firstSymbol G N R u (fun i => ξ i) * 𝓕 f ξ) :
    eLpNorm g 2 volume ≤ ENNReal.ofReal ((C * (N.factorial : ℝ) * (π / c) ^ N) * R * u ^ N)
      * eLpNorm f 2 volume := by
  apply schwartz_multiplier_bound f g h hg
  filter_upwards [hid] with ξ hξ
  rw [hξ, norm_mul]
  exact mul_le_mul_of_nonneg_right (firstSymbol_norm G N hR hu hNu hC hc hdec _)
    (norm_nonneg _)

/-- The same estimate for arbitrary inputs given the two norm identities
of an `L²` Fourier transform. We use `eLpNorm'` for the integral expression
at exponent 2, since this lemma does not assume measurability. This version does not use a pointwise integral
to define the transform of a general `L²` function. -/
theorem first_operator_l2_of_isometry (G : Body d) (N : ℕ) {R u C c : ℝ} (hR : 0 < R)
    (hu : 0 ≤ u) (hNu : (N : ℝ) * u ≤ 1) (hC : 0 ≤ C) (hc : 0 < c)
    (hdec : ∀ ξ, ‖multiplier G ξ‖ ≤ C * exp (-c * ∑ i, min 1 (ξ i ^ 2)))
    (f g fhat ghat : Point d → ℂ)
    (hf : eLpNorm' fhat 2 volume = eLpNorm' f 2 volume)
    (hg : eLpNorm' ghat 2 volume = eLpNorm' g 2 volume)
    (hid : ∀ᵐ ξ, ghat ξ = firstSymbol G N R u ξ * fhat ξ) :
    eLpNorm' g 2 volume ≤ ENNReal.ofReal ((C * (N.factorial : ℝ) * (π / c) ^ N) * R * u ^ N)
      * eLpNorm' f 2 volume := by
  rw [← hg, ← hf]
  refine eLpNorm'_le_nnreal_smul_eLpNorm'_of_ae_le_mul (c := Real.toNNReal
    ((C * (N.factorial : ℝ) * (π / c) ^ N) * R * u ^ N)) ?_ (by norm_num)

  filter_upwards [hid] with ξ hξ
  change ‖ghat ξ‖ ≤ (↑(Real.toNNReal ((C * (N.factorial : ℝ) * (π / c) ^ N) * R * u ^ N)) : ℝ) * ‖fhat ξ‖
  rw [hξ, norm_mul]
  exact mul_le_mul_of_nonneg_right ((firstSymbol_norm G N hR hu hNu hC hc hdec _).trans (Real.le_coe_toNNReal _))
    (norm_nonneg _)

end Unconditional
