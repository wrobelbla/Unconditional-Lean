module

public import Unconditional.TestBound
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! Injectivity on L¹ follows from inversion on smooth, compactly supported
test functions and the Fourier pairing identity. No L² hypothesis is needed. -/

noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset Real
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private def test (φ : V → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    𝓢(V, ℂ) where
  toFun := fun x => (φ x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp hφ
  decay' := by
    intro k n
    let ψ := fun x => (φ x : ℂ)
    have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφ
    have hcψ : HasCompactSupport ψ := hc.comp_left Complex.ofReal_zero
    have hder : Continuous (iteratedFDeriv ℝ n ψ) :=
      hψ.continuous_iteratedFDeriv (mod_cast le_top)
    have hcomp : HasCompactSupport (iteratedFDeriv ℝ n ψ) := hcψ.iteratedFDeriv n
    have h : HasCompactSupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n ψ x‖) :=
      HasCompactSupport.mul_left (f := fun x => ‖x‖ ^ k) hcomp.norm
    obtain ⟨C, hC⟩ := ((continuous_norm.pow k).mul hder.norm).bounded_above_of_compact_support h
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

private theorem fourier_pair (f : V → ℂ) (hf : Integrable f) (ψ : 𝓢(V, ℂ)) :
    (∫ x, f x * ψ x) = ∫ ξ, 𝓕 f ξ * 𝓕⁻ (ψ : V → ℂ) ξ := by
  have hi : Integrable (𝓕 (ψ : V → ℂ)) := (SchwartzMap.fourierTransformCLM ℂ ψ).integrable
  have hj : Integrable (𝓕⁻ (ψ : V → ℂ)) := by
    have hh : 𝓕⁻ (ψ : V → ℂ) = fun x => 𝓕 (ψ : V → ℂ) (-x) := funext (Real.fourierInv_eq_fourier_neg ψ)
    rw [hh]
    exact hi.comp_neg
  have he : (∫ ξ, 𝓕 f ξ * 𝓕⁻ (ψ : V → ℂ) ξ) = ∫ x, f x * 𝓕 (𝓕⁻ (ψ : V → ℂ)) x := by
    simpa only [smul_eq_mul, flip_innerₗ] using!
      (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
        Real.continuous_fourierChar continuous_inner hf hj)
  rw [he, ψ.continuous.fourier_fourierInv_eq ψ.integrable hi]

theorem fourier_unique (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g)
    (he : 𝓕 f = 𝓕 g) : f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable ?_
  intro φ hφ hc
  let ψ := test φ hφ hc
  have hp := fourier_pair f hf ψ
  rw [he, ← fourier_pair g hg ψ] at hp
  simp only [Complex.real_smul, mul_comm (↑(φ _) : ℂ)]
  exact hp

theorem ft_unique {d : ℕ} (f g : Point d → ℂ) (hf : Integrable f) (hg : Integrable g)
    (he : ∀ ξ : Point d, (∫ x, Complex.exp (↑(-2 * Real.pi * dot x ξ) * Complex.I) * f x) =
      (∫ x, Complex.exp (↑(-2 * Real.pi * dot x ξ) * Complex.I) * g x)) :
    f =ᵐ[volume] g := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hp : MeasurePreserving e volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  have hf' := (hp.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hg' := (hp.integrable_comp_emb e.measurableEmbedding).mpr hg
  have he' : 𝓕 (f ∘ e) = 𝓕 (g ∘ e) := by
    funext ξ
    have hid (x : EuclideanSpace ℝ (Fin d)) : ⟪x, ξ⟫ = dot (e x) (e ξ) := by
      rw [PiLp.inner_apply, dot]
      exact sum_congr rfl fun j _ => mul_comm (ξ j) (x j)
    have h := he (e ξ)
    rw [← hp.integral_comp', ← hp.integral_comp' (fun y =>
      Complex.exp (↑(-2 * Real.pi * dot y (e ξ)) * Complex.I) * g y)] at h
    simpa only [Real.fourier_eq', hid, smul_eq_mul, Function.comp_apply] using h
  have h := fourier_unique _ _ hf' hg' he'
  have hu : ∀ᵐ x ∂volume, (f ∘ e) (e.symm x) = (g ∘ e) (e.symm x) :=
    (MeasurePreserving.symm e hp).quasiMeasurePreserving.ae (p := fun y => (f ∘ e) y = (g ∘ e) y) h
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using! hu

end Unconditional.ColumnCalc
