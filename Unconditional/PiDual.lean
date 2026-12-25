module

public import Unconditional.ColumnKernel
public import Unconditional.ColumnProduct
public import Unconditional.LambdaGradient
public import Unconditional.Cosine

@[expose] public section

/-! The dual exponent range of Theorem 5.1. The input is ordinary
Lᵖ duality for a finite diagonal family with skew-adjoint entries.
The physical-space estimate is recovered for all Lᵖ representatives. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

variable {d : ℕ} {T : Rep} {p q A : ℝ} {s : Finset (Fin d)} {m : Arr d}

/-- Duality on a finite vector-valued Lᵖ space for diagonal multipliers
whose adjoints have symbols equal to the negatives of their symbols. -/
def ImaginaryDuality (T : Rep) : Prop :=
  ∀ p q : ℝ, 1 < p → 1 < q → 1/p + 1/q = 1 →
    ∀ d : ℕ, ∀ s : Finset (Fin d), ∀ m : Arr d,
    (∀ i ∈ s, FiniteSymbol (m i)) → (∀ i ∈ s, ∀ ξ, conj (m i ξ) = -m i ξ) →
    ∀ A : ℝ, 0 ≤ A → Diag T q s m A → Diag T p s m A

theorem multiplier_real (G : Body d) (ξ : Point d) :
    conj (multiplier G ξ) = multiplier G ξ := by
  let f (x : Point d) := Complex.exp (↑(-2 * Real.pi * dot x ξ) * Complex.I)
  change conj (∫ x in G.carrier, f x) = ∫ x in G.carrier, f x
  rw [← integral_conj]
  refine Eq.trans ?_ (G.integral_reflect (fun _ => true) f)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : dot (reflect (fun _ => true) x) ξ = -dot x ξ := by
    simp [dot, reflect, sum_neg_distrib]
  simp only [f, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, he]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg]

theorem boundary_imaginary (s : Finset (Fin d)) (G : Body d)
    (R t : ℝ) (i : Fin d) (ξ : Point d) :
    conj ((other s t * grad (core G R)) i ξ) = -(other s t * grad (core G R)) i ξ := by
  simp only [Pi.mul_apply, other, grad, core, map_mul, Complex.conj_ofReal, Complex.conj_I,
    multiplier_real, mul_neg, neg_mul]

theorem columns_from_diag (hp : 1 < p) (ha : 0 ≤ A)
    {U : Column d → Column d} (h : Diag T p s m A)
    (ht : ∀ f : Column d, ∀ g : s → X d p,
      (∀ j : s, (g j : Point d → ℂ) =ᵐ[volume] f j.val) →
        ∀ j : s, (T d p (m j.val) (g j) : Point d → ℂ) =ᵐ[volume] U f j.val) :
    colBound s p A U := by
  intro f hf
  have hf' (j : s) : MemLp (f j.val) (lpIndex p) volume := by
    rw [lpIndex_eq hp.le]
    exact hf _ j.property
  let g : s → X d p := fun j => (hf' j).toLp _
  have he (j : s) : (g j : Point d → ℂ) =ᵐ[volume] f j.val := (hf' j).coeFn_toLp
  let a := fun j : s => T d p (m j.val) (g j)
  have he' : ∀ j : s, (a j : Point d → ℂ) =ᵐ[volume] U f j.val := ht f g he
  refine ⟨?_, ?_⟩
  · apply Real.continuous_sqrt.comp_aestronglyMeasurable
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    exact ((Lp.memLp (a ⟨i,hi⟩)).ae_eq (he' ⟨i,hi⟩)).aestronglyMeasurable.norm.pow 2
  · have hb : ‖vectorLp a‖ ≤ A * ‖vectorLp g‖ := h g
    rw [vector_norm s hp.le a (U f) he', vector_norm s hp.le g f he] at hb
    apply (ENNReal.toReal_le_toReal (vector_finite s hp.le a (U f) he')
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (vector_finite s hp.le g f he))).mp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]

theorem boundary_square_all (h : KernelAction T) (hd : ImaginaryDuality T)
    (hb : BoundarySquare (fun q => 2 ≤ q)) : BoundarySquare (fun q => 1 < q) := by
  intro p hp
  change 1 < p at hp
  by_cases hp₂ : 2 ≤ p
  · exact hb p hp₂
  let q := p/(p-1)
  have h₀ : 0 < p-1 := by linarith
  have hq : 2 ≤ q := (le_div_iff₀ h₀).mpr (by linarith)
  have hq' : 1 < q := by linarith
  have he : 1/p + 1/q = 1 := by
    have hpos : 0 < p := by linarith
    dsimp [q]
    field_simp
    ring
  obtain ⟨C,hC,H⟩ := hb q hq
  refine ⟨C,hC,?_⟩
  intro d G hG s R t hR ht ht'
  have hg : GradientFormula G R := fun j =>
    ⟨(gradient_fourier G hG (zero_lt_one.trans_le hR) j).1,
      (gradient_fourier G hG (zero_lt_one.trans_le hR) j).2.1⟩
  let m := other s t * grad (core G R)
  have hb' (r : ℝ) (hr : 1 < r) (f : Column d) (g : s → X d r)
      (he : ∀ j : s, (g j : Point d → ℂ) =ᵐ[volume] f j.val) (j : s) :
      (T d r (m j.val) (g j) : Point d → ℂ) =ᵐ[volume] fullColumn s G R t f j.val := by
    dsimp only [m, Pi.mul_apply]
    rw [fourier_product h hr (finite_other s ht j.val) (finite_grad hg j.val)]
    apply other_action h hr s ht j.val _ (derivativeColumn G R (fun _ _ => 1) (f j.val) j.val)
    exact h d r hr _ _ _ _ _ base_meas (hg j.val).1 (hg j.val).2 _ _ (he j)
  have ha : 0 ≤ C * Real.sqrt (t⁻¹ * Real.log (2*R)) := by positivity
  have hdiag : Diag T q s m (C * Real.sqrt (t⁻¹ * Real.log (2*R))) :=
    diag_from_columns hq'.le ha (H d G hG s R t hR ht ht') (hb' q hq')
  exact columns_from_diag hp ha
    (hd p q hp hq' he d s m (fun i _ => (finite_other s ht i).mul (finite_grad hg i))
      (fun i _ => boundary_imaginary s G R t i) _ ha hdiag) (hb' p hp)

end Unconditional.ColumnCalc
