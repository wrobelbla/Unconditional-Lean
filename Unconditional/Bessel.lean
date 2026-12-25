module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Unnormalized Bessel inequality for Lemma 5.6

The functions in the Gaussian argument can have different norms, including
zero. The proof uses a single finite synthesis sum, without normalizing its
terms or taking a maximum over a possibly empty index set.
-/

noncomputable section
namespace Unconditional
open MeasureTheory Finset
open scoped ComplexConjugate ComplexInnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem complex_self (x : H) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K x).symm

theorem orthogonal_sum_sq (s : Finset ι) (w : ι → H)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪w i, w j⟫ = 0) :
    ‖∑ i ∈ s, w i‖ ^ 2 = ∑ i ∈ s, ‖w i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [complex_self, sum_inner, Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [inner_sum, sum_eq_single_of_mem i hi (fun j hj hji => ho i hi j hj hji.symm),
    complex_self]

/-- Bessel's inequality for orthogonal vectors satisfying a common bound on
their squared norms. The vectors need not be nonzero. -/
theorem orthogonal_bessel (s : Finset ι) (g : H) (b : ι → H) (M : ℝ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪b i, b j⟫ = 0)
    (hn : ∀ i ∈ s, ‖b i‖ ^ 2 ≤ M ^ 2) :
    (∑ i ∈ s, ‖⟪b i, g⟫‖ ^ 2) ≤ M ^ 2 * ‖g‖ ^ 2 := by
  let w := fun i => ⟪b i, g⟫ • b i
  let S := ∑ i ∈ s, ‖⟪b i, g⟫‖ ^ 2
  have hw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪w i, w j⟫ = 0 := by
    intro i hi j hj hij
    unfold w
    rw [inner_smul_left, inner_smul_right, ho i hi j hj hij, mul_zero, mul_zero]
  have hnorm : ‖∑ i ∈ s, w i‖ ^ 2 ≤ S * M ^ 2 := by
    rw [orthogonal_sum_sq s w hw, show S = _ from rfl, sum_mul]
    refine sum_le_sum ?_
    intro i hi
    rw [show w i = _ from rfl, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_left (hn i hi) (sq_nonneg _)
  have hsum : ⟪∑ i ∈ s, w i, g⟫ = (S : ℂ) := by
    unfold S
    rw [sum_inner, Complex.ofReal_sum]
    refine sum_congr rfl ?_
    intro i _
    unfold w
    rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hS.eq_or_lt with he | hp
  · change S ≤ _
    rw [← he]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  calc
    S * S = ‖⟪∑ i ∈ s, w i, g⟫‖ ^ 2 := by
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg hS, sq]
    _ ≤ (‖∑ i ∈ s, w i‖ * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    _ ≤ S * (M ^ 2 * ‖g‖ ^ 2) := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem inner_of_representatives {x y : Lp ℂ 2 μ} {f g : Ω → ℂ}
    (hx : x =ᵐ[μ] f) (hy : y =ᵐ[μ] g) :
    ⟪x, y⟫ = ∫ ω, conj (f ω) * g ω ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hy] with ω h₁ h₂
  rw [RCLike.inner_apply', h₁, h₂]

private theorem norm_sq_of_representative {x : Lp ℂ 2 μ} {f : Ω → ℂ} (hx : x =ᵐ[μ] f) :
    ‖x‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [complex_self, inner_of_representatives hx hx, ← integral_complex_ofReal]
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Integral version. Orthogonality is required only on the indicated
finite set of indices, for an arbitrary measure on the underlying space. -/
theorem integral_bessel (s : Finset ι) (g : Ω → ℂ) (b : ι → Ω → ℂ) (M : ℝ)
    (hg : MemLp g 2 μ) (hb : ∀ i ∈ s, MemLp (b i) 2 μ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ ω, conj (b i ω) * b j ω ∂μ) = 0)
    (hn : ∀ i ∈ s, (∫ ω, ‖b i ω‖ ^ 2 ∂μ) ≤ M ^ 2) :
    (∑ i ∈ s, ‖∫ ω, conj (b i ω) * g ω ∂μ‖ ^ 2) ≤ M ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  classical
  let B : ι → Lp ℂ 2 μ := fun i => if hi : i ∈ s then (hb i hi).toLp (b i) else 0
  have hB (i) (hi : i ∈ s) : B i =ᵐ[μ] b i := by
    unfold B
    rw [dite_eq_left hi]
    exact (hb i hi).coeFn_toLp
  have horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪B i, B j⟫ = 0 := by
    intro i hi j hj hij
    rw [inner_of_representatives (hB i hi) (hB j hj), ho i hi j hj hij]
  have hbound : ∀ i ∈ s, ‖B i‖ ^ 2 ≤ M ^ 2 := by
    intro i hi
    rw [norm_sq_of_representative (hB i hi)]
    exact hn i hi
  rw [← norm_sq_of_representative hg.coeFn_toLp]
  refine le_trans (le_of_eq ?_) (orthogonal_bessel s (hg.toLp g) B M horth hbound)
  refine sum_congr rfl ?_
  intro i hi
  rw [inner_of_representatives (hB i hi) hg.coeFn_toLp]

end Unconditional
