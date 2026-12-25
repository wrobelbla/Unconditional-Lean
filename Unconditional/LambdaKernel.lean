module

public import Unconditional.Lambda
public import Unconditional.Square
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
namespace Unconditional
open Finset MeasureTheory
open scoped ENNReal

/-! Each restricted product of smoothings is convolution with a probability
supported in its coordinate subspace. The injective parametrization of this
subspace allows arbitrary representatives in the convolution formula. -/

variable {d : ℕ}

private def fill (s : Finset (Fin d)) (z : s → ℝ) : Point d :=
  fun i => if h : i ∈ s then z ⟨i,h⟩ else 0

private theorem fill_emb (s : Finset (Fin d)) : MeasurableEmbedding (fill s) := by
  apply Continuous.measurableEmbedding
  · apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simp only [fill, dite_eq_left hi]
      exact continuous_apply _
    · simp only [fill, dite_eq_right hi]
      exact continuous_const
  · intro x y he
    funext j
    simpa only [fill, dite_eq_left j.property] using congrFun he j.val

private theorem dot_fill (s : Finset (Fin d)) (z : s → ℝ) (ξ : Point d) :
    dot (fill s z) ξ = ∑ j : s, ξ j.val * z j := by
  rw [dot, ← sum_subset (subset_univ s) (f := fun i => fill s z i * ξ i) (by
    intro i _ hi
    simp [fill, hi])]
  rw [← sum_attach s (fun i => fill s z i * ξ i), univ_eq_attach s]
  apply sum_congr rfl
  intro j _
  rw [fill, dite_eq_left j.property, mul_comm]

private theorem weighted_phase (s : Finset (Fin d)) (t : ℝ) (z : s → ℝ)
    (ξ : Point d) :
    (∏ j, varphi t (z j)) • Complex.exp (↑(-2 * Real.pi * dot (fill s z) ξ) * Complex.I)
      = ∏ j : s, (varphi t (z j) : ℂ) *
          Complex.exp (-↑(2 * Real.pi * ξ j.val * z j) * Complex.I) := by
  rw [Complex.real_smul, Complex.ofReal_prod, prod_mul_distrib, dot_fill, ← Complex.exp_sum]
  congr 2
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

private theorem product_integral (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t) (ξ : Point d) :
    (∫ z : s → ℝ, (∏ j, varphi t (z j)) •
      Complex.exp (↑(-2 * Real.pi * dot (fill s z) ξ) * Complex.I)) =
      ↑(∏ j ∈ s, φhat (t * ξ j)) := by
  simp_rw [weighted_phase]
  rw [integral_fintype_prod_volume_eq_prod (ι := s) (E := fun _ => ℝ)
    (fun j y => (varphi t y : ℂ) * Complex.exp (-↑(2 * Real.pi * ξ j.val * y) * Complex.I))]
  simp_rw [varphi_fourier ht]
  rw [Complex.ofReal_prod, univ_eq_attach s]
  exact prod_attach s (fun j => (φhat (t * ξ j) : ℂ))

/-- The probability representation and exact Fourier transform, valid
also when the set of smoothing coordinates is empty. -/
theorem smoothOther_probability (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t) :
    ∃ μ : Measure (Point d), IsProbabilityMeasure μ ∧
      (∀ (f : Point d → ℂ) (x : Point d), smoothOther s t f x = ∫ y, f (x-y) ∂μ) ∧
      (∀ ξ : Point d, (∫ y, Complex.exp (↑(-2 * Real.pi * dot y ξ) * Complex.I) ∂μ) =
        ↑(∏ j ∈ s, φhat (t * ξ j))) := by
  let ρ := fun z : s → ℝ => ∏ j, varphi t (z j)
  let ν := volume.withDensity (fun z => ENNReal.ofReal (ρ z))
  have hc : Continuous ρ := continuous_finsetProd _ fun j _ =>
    (continuous_varphi t).comp (continuous_apply j)
  have hn (z : s → ℝ) : 0 ≤ ρ z := prod_nonneg fun _ _ => varphi_nonneg ht _
  have hρ : (∫ z, ρ z) = 1 := by
    unfold ρ
    rw [integral_fintype_prod_volume_eq_pow (ι := s) (varphi t), integral_varphi ht, one_pow]
  have hi : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ]; exact one_ne_zero)
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn), hρ, ENNReal.ofReal_one]
  have hact (g : Point d → ℂ) :
      (∫ y, g y ∂ν.map (fill s)) = ∫ z, ρ z • g (fill s z) := by
    rw [(fill_emb s).integral_map]
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hn _)]
  refine ⟨ν.map (fill s), ⟨by rw [Measure.map_apply (fill_emb s).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩, ?_, ?_⟩
  · exact fun f x => (hact (fun y => f (x-y))).symm
  · intro ξ
    rw [hact]
    exact product_integral s ht ξ

end Unconditional
