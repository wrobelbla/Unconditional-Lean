module

public import Unconditional.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The sign-averaging step in §3. Only indices belonging to I are paired.
This proves the integral bound used in both frequency regimes. -/
noncomputable section
namespace Unconditional
open MeasureTheory Finset
variable {d : ℕ}

theorem reflect_preserves (ε : Fin d → Bool) :
    MeasurePreserving (reflect ε) volume volume := by
  apply volume_preserving_pi (α' := fun _ : Fin d => ℝ) (β' := fun _ => ℝ)
    (f := fun i x => if ε i then -x else x)
  intro i
  cases h : ε i
  · simp only [Bool.false_eq_true, ite_false]
    exact MeasurePreserving.id _
  · simpa [h] using Measure.measurePreserving_neg (volume : Measure ℝ)

def reflectEquiv (ε : Fin d → Bool) : Point d ≃ᵐ Point d where
  toFun := reflect ε
  invFun := reflect ε
  left_inv := reflect_twice ε
  right_inv := reflect_twice ε
  measurable_toFun := (reflect_preserves ε).measurable
  measurable_invFun := (reflect_preserves ε).measurable

theorem Body.reflect_preimage (G : Body d) (ε : Fin d → Bool) :
    reflect ε ⁻¹' G.carrier = G.carrier := by
  ext x
  exact ⟨fun h => by simpa using G.signs ε _ h, G.signs ε x⟩

theorem Body.integral_reflect (G : Body d) (ε : Fin d → Bool) (f : Point d → ℂ) :
    (∫ x in G.carrier, f (reflect ε x)) = ∫ x in G.carrier, f x := by
  have h := (reflect_preserves ε).setIntegral_preimage_emb
    (reflectEquiv ε).measurableEmbedding f G.carrier
  rwa [G.reflect_preimage] at h

private def flip (i : Fin d) : Fin d → Bool := fun j => decide (j = i)

private def term (ξ : Point d) (I : Finset (Fin d)) (x : Point d) (j : Fin d) : ℂ :=
  if j ∈ I then ↑(Real.cos (2 * Real.pi * ξ j * x j))
  else Complex.exp (-↑(2 * Real.pi * ξ j * x j) * Complex.I)

private def phase (ξ : Point d) (I : Finset (Fin d)) (x : Point d) : ℂ :=
  ∏ j, term ξ I x j

private theorem phase_continuous (ξ : Point d) (I : Finset (Fin d)) :
    Continuous (phase ξ I) := by
  apply continuous_finsetProd
  intro i _
  by_cases hi : i ∈ I <;> simp only [term, hi, ite_true, ite_false] <;> fun_prop

private theorem phase_insert (ξ : Point d) (I : Finset (Fin d)) (x : Point d)
    (i : Fin d) (hi : i ∉ I) :
    phase ξ (insert i I) x =
      (phase ξ I x + phase ξ I (reflect (flip i) x)) / 2 := by
  have e₁ : (∏ j ∈ univ.erase i, term ξ (insert i I) x j) =
      ∏ j ∈ univ.erase i, term ξ I x j := by
    refine prod_congr rfl fun j hj => ?_
    simp [term, (mem_erase.mp hj).1]
  have e₂ : (∏ j ∈ univ.erase i, term ξ I (reflect (flip i) x) j) =
      ∏ j ∈ univ.erase i, term ξ I x j := by
    refine prod_congr rfl fun j hj => ?_
    simp [term, reflect, flip, (mem_erase.mp hj).1]
  unfold phase
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (term ξ I x) (mem_univ i),
    ← prod_erase_mul _ (term ξ I (reflect (flip i) x)) (mem_univ i), e₁, e₂]
  simp only [term, mem_insert_self, ite_true, hi, ite_false,
    Complex.ofReal_cos, Complex.cos]
  have hi' : reflect (flip i) x i = -x i := by simp [reflect, flip]
  rw [hi', mul_neg, Complex.ofReal_neg, neg_neg]
  ring

private theorem phase_empty (ξ x : Point d) :
    phase ξ ∅ x = Complex.exp (↑(-2 * Real.pi * dot x ξ) * Complex.I) := by
  have he : (↑(-2 * Real.pi * dot x ξ) : ℂ) * Complex.I =
      ∑ i, -↑(2 * Real.pi * ξ i * x i) * Complex.I := by
    rw [dot, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [he, Complex.exp_sum]
  simp [phase, term]

private theorem integral_phase (G : Body d) (ξ : Point d) (I : Finset (Fin d)) :
    (∫ x in G.carrier, phase ξ I x) = multiplier G ξ := by
  induction I using Finset.induction_on with
  | empty => simp only [phase_empty, multiplier]
  | @insert i I hi ih =>
    simp_rw [phase_insert ξ I _ i hi]
    have h₁ : IntegrableOn (phase ξ I) G.carrier :=
      (phase_continuous ξ I).continuousOn.integrableOn_compact G.compact
    have hc : Continuous (reflect (flip i)) := by
      apply continuous_pi
      intro j
      cases h : flip i j <;> simp [reflect, h] <;> fun_prop
    have h₂ : IntegrableOn (fun x => phase ξ I (reflect (flip i) x)) G.carrier :=
      ((phase_continuous ξ I).comp hc).continuousOn.integrableOn_compact G.compact
    rw [integral_div, integral_add h₁ h₂, G.integral_reflect (flip i) (phase ξ I), ih]
    ring

theorem cosine_majorant (G : Body d) (ξ : Point d) (I : Finset (Fin d)) :
    ‖multiplier G ξ‖ ≤ ∫ x in G.carrier, ∏ i ∈ I, |Real.cos (2 * Real.pi * ξ i * x i)| := by
  rw [← integral_phase G ξ I]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  rw [phase, norm_prod]
  rw [← Finset.prod_subset (f := fun j => ‖term ξ I x j‖) (subset_univ I) (by
    intro j _ hj
    simp only [term, ite_eq_right hj, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])]
  refine prod_congr rfl fun j hj => ?_
  simp only [term, ite_eq_left hj, Complex.norm_real, Real.norm_eq_abs]


end Unconditional
