module

public import Unconditional.Linear
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Lemma 4.2 via the holomorphic calculus

The calculus below is for arbitrary bounded holomorphic functions in a
sector selected for the exponent. The additional L¹ input, needed for our
choice of Schwartz-test realization, requires no norm estimate.
-/
noncomputable section
namespace Unconditional
open Finset MeasureTheory Real
open scoped ENNReal SchwartzMap FourierTransform RealInnerProductSpace

/-- Sectors with aperture strictly between zero and π. -/
def heatSector (β : ℝ) : Set ℂ := {z | β * ‖z‖ < z.re}

/-- Radius squared in the generator at scale t. -/
def heatEnergy {d : ℕ} (t : ℝ) (ξ : Euclid d) : ℝ := t * ∑ j, ξ j ^ 2

/-- Cowling's bounded holomorphic functional calculus, restricted to the
nonnegative generator with symbol t|ξ|², written in the Fourier model.
The sector and constant may depend on p, uniformly for all d and t. -/
def CowlingCalculus : Prop :=
  ∀ p : ℝ, 1 < p → ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 < C ∧
  ∀ (φ : ℂ → ℂ) (M : ℝ), φ 0 = 0 → DifferentiableOn ℂ φ (heatSector β) →
    0 < M → (∀ z ∈ heatSector β, ‖φ z‖ ≤ M) →
  ∀ (d : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)], a = ENNReal.ofReal p →
    ∀ t : ℝ, 0 < t → ∃ T : MultiplierOp d a, ‖T‖ ≤ C * M ∧
    ∀ f : 𝓢(Euclid d, ℂ), (T (f.toLp a volume) : Euclid d → ℂ) =ᵐ[volume]
      𝓕⁻ (fun ξ => φ (heatEnergy t ξ) * 𝓕 (f : Euclid d → ℂ) ξ)

/-- Only the L¹ regularity of positive fractional powers of the heat
generator on Gaussian-smoothed Schwartz functions. -/
def FractionalRegularity : Prop :=
  ∀ (d : ℕ) (t α b : ℝ), 0 < t → 0 < α → 0 < b → ∀ f : 𝓢(Euclid d, ℂ),
    Integrable (𝓕⁻ (fun ξ =>
      Complex.ofReal ((heatEnergy t ξ)^α * exp (-b * heatEnergy t ξ)) * 𝓕 (f : Euclid d → ℂ) ξ))

def heatProfile (z : ℂ) := z ^ ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(π:ℂ) * z)

theorem heatProfile_real {x : ℝ} (hx : 0 ≤ x) :
    heatProfile x = Complex.ofReal (√x * exp (-π * x)) := by
  rw [heatProfile, Real.sqrt_eq_rpow, Complex.ofReal_mul,
    Complex.ofReal_cpow hx, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]

theorem heatProfile_holomorphic {β : ℝ} (hβ : 0 < β) :
    DifferentiableOn ℂ heatProfile (heatSector β) := by
  have hh (z : ℂ) (hz : z ∈ heatSector β) : z ∈ Complex.slitPlane :=
    Or.inl (lt_of_le_of_lt (mul_nonneg hβ.le (norm_nonneg z)) hz)
  exact (differentiableOn_id.cpow_const hh).mul
    ((differentiableOn_const _).mul differentiableOn_id).cexp

/-- Explicit bound on each proper subsector of the right half-plane. -/
theorem heatProfile_bound {β : ℝ} (hβ : 0 < β) (z : ℂ) (hz : z ∈ heatSector β) :
    ‖heatProfile z‖ ≤ β⁻¹ + 1 := by
  have hz' : β * ‖z‖ < z.re := hz
  have h₀ := lt_of_le_of_lt (mul_nonneg hβ.le (norm_nonneg z)) hz'
  have he : 1 ≤ exp (π * z.re) := one_le_exp_iff.mpr (by positivity)
  have he' : ‖z‖ ≤ β⁻¹ * exp (π * z.re) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hβ, mul_comm]
    have h := le_mul_of_one_le_left h₀.le (show 1 ≤ π by linarith [two_le_pi])
    exact hz'.le.trans (h.trans (by linarith [add_one_le_exp (π * z.re)]))
  rw [heatProfile, norm_mul, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow,
    Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _), add_mul, one_mul]
  have hs : √‖z‖ ≤ ‖z‖ + 1 := by
    nlinarith [sq_sqrt (norm_nonneg z), sq_nonneg (√‖z‖ - 1)]
  exact hs.trans (add_le_add he' he)


private theorem energy_nonneg {d : ℕ} {t : ℝ} (ht : 0 < t) (ξ : Euclid d) :
    0 ≤ heatEnergy t ξ := by unfold heatEnergy; positivity

private theorem symbol_integrable {d : ℕ} {t : ℝ} (ht : 0 < t) (f : 𝓢(Euclid d, ℂ)) :
    let F (ξ : Euclid d) := Complex.ofReal (√(heatEnergy t ξ) * exp (-π * heatEnergy t ξ)) * 𝓕 (f : Euclid d → ℂ) ξ
    Continuous F ∧ Integrable F := by
  intro F
  have hc : Continuous (𝓕 (f : Euclid d → ℂ) : Euclid d → ℂ) := (SchwartzMap.fourierTransformCLM ℂ f).continuous
  have he : Continuous (heatEnergy (d := d) t) := by unfold heatEnergy; fun_prop
  have hh : Continuous F :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp he).mul (Real.continuous_exp.comp (continuous_const.mul he)))).mul hc
  have hi : Integrable (𝓕 (f : Euclid d → ℂ) : Euclid d → ℂ) := (SchwartzMap.fourierTransformCLM ℂ f).integrable
  refine ⟨hh, hi.mono hh.aestronglyMeasurable (ae_of_all _ ?_)⟩
  intro ξ
  dsimp only [F]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs := radial_gaussian_le (energy_nonneg ht ξ) (R := 1) zero_lt_one
  rw [one_pow, div_one] at hs
  exact mul_le_of_le_one_left (norm_nonneg _) hs

set_option maxHeartbeats 650000 in
/-- All symbol manipulations, sector bounds, regularity consequences
and the uniform dependence on the heat parameter in Lemma 4.2. -/
theorem cowling_heat (hc : CowlingCalculus) (hr : FractionalRegularity) : CowlingHeat := by
  intro p hp
  obtain ⟨β,C,hβ,_,hC,H⟩ := hc p hp
  have h₀ : heatProfile 0 = 0 := by
    simpa using heatProfile_real (x := 0) le_rfl
  have hM : 0 < β⁻¹ + 1 := by positivity
  refine ⟨C * (β⁻¹ + 1), mul_pos hC hM, ?_⟩
  intro d a _ ha t ht
  obtain ⟨T,htn,hT⟩ := H heatProfile _ h₀ (heatProfile_holomorphic hβ)
    hM (heatProfile_bound hβ) d a ha t ht
  refine ⟨T,htn,?_⟩
  intro f
  let F (ξ : Euclid d) := Complex.ofReal (√(heatEnergy t ξ) * exp (-π * heatEnergy t ξ)) * 𝓕 (f : Euclid d → ℂ) ξ
  obtain ⟨hcont,hi⟩ := symbol_integrable ht f
  have hreg : Integrable (𝓕⁻ F) := by
    simpa only [F, Real.sqrt_eq_rpow] using hr d t (1/2) π ht (by norm_num) pi_pos f
  have htc : Continuous (𝓕⁻ F) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner.neg hi
  refine ⟨𝓕⁻ F, htc, hreg, ?_, ?_, ?_⟩
  · have hh := hT f
    simp_rw [heatProfile_real (energy_nonneg ht _)] at hh
    exact hh
  · exact ⟨∫ y, ‖F y‖, fun x =>
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  · have hreg' : Integrable (𝓕 F) := by
      have hu := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hreg).comp_measurePreserving
        (Measure.measurePreserving_neg (volume : Measure (Euclid d))))
      simpa only [Function.comp_def, Real.fourierInv_eq_fourier_neg,
        neg_neg] using hu
    have hinv : 𝓕 (𝓕⁻ F) = F := hcont.fourier_fourierInv_eq hi hreg'
    exact ae_of_all _ fun ξ => congrFun hinv ξ

end Unconditional
