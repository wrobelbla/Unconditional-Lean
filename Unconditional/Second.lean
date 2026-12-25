module

public import Unconditional.Operators
public import Unconditional.Bernoulli
public import Unconditional.Boundary

@[expose] public section

/-! A norm-level version of the argument leading to Corollary 6.2. The
derivative, Riesz transform and duality steps are kept in the hypotheses.
Only the values of the coordinate maps on the finite span of heat products
are used. No assertion about boundedness of arbitrary Fourier symbols is made. -/

noncomputable section
namespace Unconditional
open Finset Bernoulli

def coordHeat (i : Index) (j : Fin i.d) (ξ : Point i.d) : ℝ :=
  Real.exp (-Real.pi * ξ j ^ 2)

theorem heat_product_eq (i : Index) (v : ℝ) (ξ : Point i.d) :
    P univ v (coordHeat i) ξ = splitSymbol univ (heatGap ξ) v := by
  simp only [P, lazyProd, Finset.prod_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply,
    Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self_apply, splitSymbol]
  apply prod_congr rfl
  intro j _
  unfold coordHeat heatGap
  ring

/-- Inputs before the choice of the section cutoff. The maps D have absorbed
the coordinate Riesz transforms, the normalization and dualization. In the
last three estimates the common constant A can be the maximum of the
individual constants. The output of the short-section estimate is R h. -/
def BoundaryInputs (F : Operators) : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∃ A : ℝ, 0 < A ∧ ∀ (i : Index) (R t : ℝ),
    1 ≤ R → 0 < t → t ≤ 1 →
    ∃ D : Fin i.d → (Point i.d → ℝ) →ₗ[ℝ] Op p i,
      (∀ v : ℝ, 0 < v → v ≤ 1 →
        F p i R v = ∑ j, D j (P univ v (coordHeat i))) ∧
      (∀ J : Finset (Fin i.d), ‖∑ j ∈ J, D j (heat (coordHeat i) J)‖ ≤ A) ∧
      ∀ J : Finset (Fin i.d), ∃ (L S : ℝ → Op p i) (Z Y : Op p i),
        (∑ j ∈ J, D j (piSplit (coordHeat i) j J)) = Z + Y ∧
        (∀ h : ℝ, 0 < h → h ≤ 1 → Z = L h + S h) ∧
        (∀ h : ℝ, 0 < h → h ≤ 1 → ‖L h‖ ≤ A * Real.sqrt (t⁻¹ * Real.log (2 / h))) ∧
        (∀ h : ℝ, 0 < h → h ≤ 1 → ‖S h‖ ≤ A * (R * h)) ∧
        ‖Y‖ ≤ A * (t ^ (2 * (p - 1)) * ‖F p i R 0‖)

theorem second_of_boundary (F : Operators) (hb : BoundaryInputs F) :
    SecondEstimate F := by
  intro p hp hp₂
  obtain ⟨A, hA, H⟩ := hb p hp hp₂
  refine ⟨5 * A, by positivity, ?_⟩
  intro i R v t hR hv hv' ht ht'
  obtain ⟨D, hD, hheat, hsplit⟩ := H i R t hR ht ht'
  let a := Real.sqrt (t⁻¹ * Real.log (2 * R))
  let b := t ^ (2 * (p - 1)) * ‖F p i R 0‖
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb' : 0 ≤ b := mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
  have hpi : ∀ J ⊆ (univ : Finset (Fin i.d)),
      ‖∑ j ∈ J, D j (piSplit (coordHeat i) j J)‖ ≤ 3 * A * a + A * b := by
    intro J _
    obtain ⟨L, S, Z, Y, he, hz, hl, hs, hy⟩ := hsplit J
    have hh := boundary_estimate Z L S (A := A) (B := A) (M := 1) hR ht ht' hA.le
      zero_le_one hz (by simpa only [mul_one] using hl) (by simpa only [mul_one] using hs)
    rw [he]
    apply (norm_add_le Z Y).trans
    apply add_le_add _ hy
    change ‖Z‖ ≤ (A + 2 * A) * a * 1 at hh
    linarith only [hh]
  rw [hD v hv hv']
  have hh := norm_vector_le univ (v := v) ⟨hv, hv'⟩ (coordHeat i) D
    (A := A) (fun J _ => hheat J) hpi
  apply hh.trans
  rw [mul_comm (5 * A), mul_assoc v⁻¹ (5 * A)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv.le)
  have hs : 1 ≤ 2 * a := one_le_two_boundary_factor hR ht ht'
  have hvb := mul_le_of_le_one_left
    (show 0 ≤ 3 * A * a + A * b by positivity) (show 1 - v ≤ 1 by linarith)
  change A + (1 - v) * (3 * A * a + A * b) ≤ 5 * A * (a + b)
  linarith only [hvb, mul_le_mul_of_nonneg_left hs hA.le, mul_nonneg hA.le hb']

end Unconditional
