module

public import Unconditional.DoubleSum
public import Unconditional.LambdaKernel

@[expose] public section

/-! The comparison of full smoothings in Corollary 5.5.
Split off the selected coordinate as the last variable in a product.
The line estimate also proves integrability on the left by domination. -/
noncomputable section
namespace Unconditional
open Finset MeasureTheory DoubleSum
variable {n : ℕ}

private abbrev Rest {ι : Type} (k : ι) := {j : ι // j ≠ k}

section Split
variable {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι)
private def merge : ((Rest k → ℝ) × ℝ) ≃ᵐ (ι → ℝ) :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Rest k) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) (Equiv.optionSubtypeNe k))

private theorem merge_preserves : MeasurePreserving (merge k) volume volume := by
  have hp : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Rest k) => ℝ)).symm
      volume volume := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    exact Measure.pi_map_piOptionEquivProd (fun _ : Option (Rest k) => (volume : Measure ℝ))
  exact (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) (Equiv.optionSubtypeNe k)).comp hp

omit [Fintype ι] in
private theorem merge_at (z : Rest k → ℝ) (y : ℝ) : merge k (z,y) k = y := by
  change merge k (z,y) ((Equiv.optionSubtypeNe k) none) = _
  unfold merge
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

omit [Fintype ι] in
private theorem merge_away (z : Rest k → ℝ) (y : ℝ) (j : Rest k) :
    merge k (z,y) j.val = z j := by
  change merge k (z,y) ((Equiv.optionSubtypeNe k) (some j)) = _
  unfold merge
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem prod_merge (t : ℝ) (z : Rest k → ℝ) (y : ℝ) :
    (∏ j, varphi t (merge k (z,y) j)) = (∏ j, varphi t (z j)) * varphi t y := by
  rw [← (Equiv.optionSubtypeNe k).prod_comp (fun j => varphi t (merge k (z,y) j)),
    Fintype.prod_option]
  simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, merge_at, merge_away]
  rw [mul_comm]

end Split

private def extendLine (s : Finset (Fin (n+1))) (z : s → ℝ) : Point (n+1) :=
  fun i => if h : i ∈ s then z ⟨i,h⟩ else 0

private theorem extendLine_cont (s : Finset (Fin (n+1))) : Continuous (extendLine s) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ s
  · simp only [extendLine, dite_eq_left hi]
    exact continuous_apply _
  · simp only [extendLine, dite_eq_right hi]
    exact continuous_const

private theorem merge_axis (s : Finset (Fin (n+1))) (i : s) (z : Rest i → ℝ) (y : ℝ) :
    extendLine s (merge i (z,y)) = extendLine s (merge i (z,0)) + Body.axis i.val y := by
  funext j
  by_cases hj : j = i.val
  · subst j
    simp only [extendLine, dite_eq_left i.property, Pi.add_apply, Body.axis, Function.update_self]
    change merge i (z,y) i = merge i (z,0) i + y
    rw [merge_at, merge_at, zero_add]
  · simp only [extendLine, Pi.add_apply, Body.axis, Function.update_of_ne hj, Pi.zero_apply, add_zero]
    split
    · rename_i h
      have hh : (⟨j,h⟩ : s) ≠ i := fun e => hj (congrArg Subtype.val e)
      exact (merge_away i z y ⟨⟨j,h⟩,hh⟩).trans (merge_away i z 0 ⟨⟨j,h⟩,hh⟩).symm
    · rfl

private def integrand (s : Finset (Fin (n+1))) (t : ℝ) (f : Point (n+1) → ℝ)
    (x : Point (n+1)) (z : s → ℝ) : ℝ :=
  (∏ j, varphi t (z j)) * f (x - extendLine s z)

private theorem full_bounded (s : Finset (Fin (n+1))) {t : ℝ} (ht : 0 < t)
    {G : Point (n+1) → ℝ} (hg : ∀ x, 0 ≤ G x) (hb : ∃ B, ∀ x, G x ≤ B)
    (hm : Measurable G) (x : Point (n+1)) : Integrable (integrand s t G x) := by
  obtain ⟨B,hB⟩ := hb
  have hp : Integrable (fun z : s → ℝ => ∏ j, varphi t (z j)) :=
    Integrable.fintype_prod (f := fun _ : s => varphi t) fun _ => integrable_varphi ht
  have hc : Continuous (fun z : s → ℝ => ∏ j, varphi t (z j)) :=
    continuous_finsetProd _ fun j _ => (continuous_varphi t).comp (continuous_apply j)
  refine (hp.mul_const B).mono' (hc.measurable.mul
    (hm.comp (continuous_const.sub (extendLine_cont s)).measurable)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hz : 0 ≤ ∏ j, varphi t (z j) := prod_nonneg fun _ _ => varphi_nonneg ht _
  rw [integrand, Real.norm_of_nonneg (mul_nonneg hz (hg _))]
  exact mul_le_mul_of_nonneg_left (hB _) hz

private theorem along_line (s : Finset (Fin (n+1))) (k : s) (t : ℝ)
    (F : Point (n+1) → ℝ) (x : Point (n+1)) (z : Rest k → ℝ) (y : ℝ) :
    integrand s t F x (merge k (z,y)) =
      (∏ j, varphi t (z j)) *
        (varphi t y * F (x - extendLine s (merge k (z,0)) - Body.axis k.val y)) := by
  rw [integrand, merge_axis, sub_add_eq_sub_sub, prod_merge, mul_assoc]

theorem compare_lines : DoubleSum.CompareLines := by
  intro n s t ht _ i hi F G hf hg hmf hiF hb hmg C _ h x
  let k : s := ⟨i,hi⟩
  let A := integrand s t F x ∘ merge k
  let B := integrand s t G x ∘ merge k
  have hB : Integrable B (volume.prod volume) :=
    ((merge_preserves k).integrable_comp_emb (merge k).measurableEmbedding).mpr
      (full_bounded s ht hg hb hmg x)
  have hc : Continuous (fun z : s → ℝ => ∏ j, varphi t (z j)) :=
    continuous_finsetProd _ fun j _ => (continuous_varphi t).comp (continuous_apply j)
  have hA : Measurable A :=
    (hc.measurable.mul
      (hmf.comp ((continuous_const (y := x)).sub
        (extendLine_cont s)).measurable)).comp (merge k).measurable
  have hn (z : Rest k → ℝ) (y : ℝ) : 0 ≤ A (z,y) :=
    mul_nonneg (prod_nonneg fun _ _ => varphi_nonneg ht _) (hf _)
  have hline (z : Rest k → ℝ) : (∫ y : ℝ, A (z,y)) ≤ C * ∫ y : ℝ, B (z,y) := by
    dsimp only [A, B, Function.comp_apply]
    simp_rw [along_line, integral_const_mul]
    rw [mul_left_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => varphi_nonneg ht _)
    have hl := h (x - extendLine s (merge k (z,0)))
    simp_rw [mul_comm (F _) (varphi t _)] at hl
    exact hl
  have ha : Integrable A (volume.prod volume) := by
    refine (integrable_prod_iff hA.aestronglyMeasurable).mpr ⟨ae_of_all _ ?_, ?_⟩
    · intro z
      dsimp only [A, Function.comp_apply]
      simp_rw [along_line, mul_comm (varphi t _) (F _)]
      exact (hiF _).const_mul _
    · refine (hB.integral_prod_left.const_mul C).mono'
        (hA.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [Real.norm_of_nonneg (hn z _)]
      exact hline z
  change (∫ z, integrand s t F x z) ≤ C * ∫ z, integrand s t G x z
  rw [← (merge_preserves k).integral_comp', ← (merge_preserves k).integral_comp' (integrand s t G x)]
  change (∫ z, A z ∂(volume.prod volume)) ≤ C * ∫ z, B z ∂(volume.prod volume)
  rw [integral_prod A ha, integral_prod B hB, ← integral_const_mul]
  exact integral_mono ha.integral_prod_left (hB.integral_prod_left.const_mul C) hline

end Unconditional
