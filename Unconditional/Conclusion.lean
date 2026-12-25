module

public import Unconditional.SectionSix
public import Unconditional.Main
public import Unconditional.SupportMarginal

@[expose] public section

/-!
# An alternative end-to-end derivation

Neither of the major intermediate estimates `BoundaryInputs` and
`VectorInputs` is a hypothesis here. The proof uses a column estimate
directly, before applying Riesz transforms, and thereby does not need
to choose linear extensions of the post-processed coordinate maps D.
-/
noncomputable section
namespace Unconditional
open Finset MeasureTheory
namespace ColumnCalc

private theorem close_bound {X M C H A B U W v : ℝ} (hC : 0 < C) (hH : 0 < H)
    (hA : 0 < A) (hB : 0 < B) (hM : 0 ≤ M) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (h1 : 1 ≤ 2 * U) (hv : 0 < v)
    (h : X ≤ C * (v⁻¹ * (H + (1-v)*(A*U + B*W*(C*M))))) :
    X ≤ (C * (2*H + A + B*C)) * v⁻¹ * (U + W*M) := by
  refine h.trans ?_
  rw [mul_assoc (C * _) v⁻¹, mul_assoc C, mul_left_comm (2*H + A + B*C)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv.le)
  have he := mul_le_mul_of_nonneg_right (show 1-v ≤ 1 by linarith)
    (show 0 ≤ A*U + B*W*(C*M) by positivity)
  have hx := mul_le_mul_of_nonneg_left h1 hH.le
  linarith only [he,hx, show 0 ≤ B*C*U by positivity,
    show 0 ≤ (2*H+A)*W*M by positivity]

theorem symbol_base (i : Index) (R v : ℝ) :
    smoothedSymbol i R v = fun ξ =>
      ↑(Real.sqrt (∑ j, ξ j ^ 2)) * (core i.G R * lazyHeat i v) ξ := by
  funext ξ
  have he : lazyHeat i v ξ = ↑(splitSymbol univ (heatGap ξ) v) :=
    congrArg Complex.ofReal (heat_product_eq i v ξ)
  simp only [smoothedSymbol, core, Pi.mul_apply, he, Complex.ofReal_mul, mul_assoc]

theorem norm_gain {T : Rep} (h : FourierFacts T) (hr : RotaStarrInputs)
    (hB : DoubleSumInputs) (hb : BoundarySquare (fun q => 2 ≤ q))
    {F : Operators} (hsym : ∀ p : ℝ, 1 < p → p < 2 → ∀ (i : Index) (R v : ℝ),
      1 ≤ R → 0 ≤ v → v ≤ 1 → HasSymbol (F p i R v) (smoothedSymbol i R v)) :
    SecondEstimate F := by
  intro p hp hp₂
  let q := p/(p-1)
  have h₀ : 0 < p-1 := by linarith
  have hq : 2 ≤ q := (le_div_iff₀ h₀).mpr (by linarith)
  have hq' : 1 < q := by linarith
  have he : 1/p + 1/q = 1 := by
    dsimp [q]
    field_simp
    ring
  have hqexp : 2/(q-1) = 2*(p-1) := by
    apply (div_eq_iff (by linarith : q-1 ≠ 0)).mpr
    dsimp [q]
    field_simp
    ring
  obtain ⟨C,hC,riesz⟩ := h.riesz p q hp hq he
  obtain ⟨H₀,hH,hh⟩ := heat_composed h
  obtain ⟨A,B,hA,hB',hπ⟩ := pi_composed h (projection_estimate h.action hr)
    (smoothing_estimate h.action hB) hb hq
  refine ⟨C * (2*H₀ + A + B*C),by positivity,?_⟩
  intro i R v t hR hv hv' ht ht'
  have hR' := zero_lt_one.trans_le hR
  let a := core i.G R
  have hf := finite_grad (gradient_formula i hR')
  have hz : HasSymbol (F p i R 0)
      (fun ξ => ↑(Real.sqrt (∑ j, ξ j ^ 2)) * a ξ) := by
    have hz' := hsym p hp hp₂ i R 0 hR le_rfl zero_le_one
    have he' : smoothedSymbol i R 0 =
        fun ξ => ↑(Real.sqrt (∑ j, ξ j ^ 2)) * a ξ := by
      funext ξ
      rw [symbol_at_zero, Complex.ofReal_mul, mul_assoc]
      rfl
    rwa [he'] at hz'
  have hu := (riesz i.d a _ hz hf).1
  have hz' := hsym p hp hp₂ i R v hR hv.le hv'
  rw [symbol_base] at hz'
  have hvf (j : Fin i.d) : FiniteSymbol (grad (a * lazyHeat i v) j) := by
    rw [grad_mul]
    exact (hf j).mul (finite_lazy finite_H i v)
  have hh' := combine i (grad a) ⟨hv,hv'⟩ (hh q hq i R hR')
    (hπ i R t hR ht ht' _ hu)
  have hd := (riesz i.d (a * lazyHeat i v) _ hz' hvf).2 _
    (hh'.congr (fun j _ => (grad_mul a _ j).symm))
  rw [hqexp] at hd
  exact close_bound hC hH hA hB' (norm_nonneg _) (Real.sqrt_nonneg _)
    (Real.rpow_nonneg ht.le _) (one_le_two_boundary_factor hR ht ht') hv hd

end ColumnCalc

open ColumnCalc

/-- The results in the geometric part refer to the ambient laws
rather than the maximal operator. -/
structure GeometricTheorems : Prop where
  bm : BrunnMinkowski
  borell : BorellDensity
  peak : ∃ C : ℝ, 0 < C ∧ BobkovPeak C
  isotropic : ∃ c : ℝ, 0 < c ∧ IsotropicScaleLower c
  tail : JointUpperTail

theorem GeometricTheorems.distribution (h : GeometricTheorems) :
    ∃ D : ℝ, 0 < D ∧ DistributionBounds D := by
  obtain ⟨C,hC,hp⟩ := h.peak
  obtain ⟨c,hc,hl⟩ := h.isotropic
  exact ⟨C/c,div_pos hC hc,distribution_of_bobkov hC hc h.bm h.borell hp hl h.tail⟩

/-- The subpower estimate with the operator family constructed inside
the proof. The result retains its exact action on Schwartz functions. -/
theorem subpower_construction (hg : GeometricTheorems) (hl : LinearInputs)
    (hr : RotaStarrInputs) (hb : DoubleSumInputs) {T : Rep} (hf : FourierFacts T) :
    ∃ F : Operators, Realizes F ∧ ∀ p : ℝ, 1 < p → p < 2 → Subpower F p := by
  obtain ⟨D,hD,hBN⟩ := hg.distribution
  obtain ⟨F,hs,hh,hlin,hint⟩ := operators_with_symbol hl
  have h5 := boundary_square_upper hD hBN hg.bm hb
  have h6 := norm_gain hf hr hb h5 hs
  exact ⟨F,hh,fun _ hp hp₂ => subpower_of_estimates F hlin
    (firstL2_of_distribution D hD hBN) hint h6 _ hp hp₂⟩

/-- The theorems below require classical input from geometric analysis,
martingales, Fourier analysis and maximal multiplier theory. -/
theorem main_from_analysis (hg : GeometricTheorems) (hl : LinearInputs)
    (hr : RotaStarrInputs) (hb : DoubleSumInputs) {T : Rep} (hf : FourierFacts T)
    (hd : ∀ F : Operators, DyadicInput F) : BodyTheorem ∧ LawTheorem := by
  obtain ⟨F,hF,h⟩ := subpower_construction hg hl hr hb hf
  have hbdy := body_of_subpower hF (hd F) h
  exact ⟨hbdy,law_of_body_of_density hg.borell hbdy⟩

end Unconditional
