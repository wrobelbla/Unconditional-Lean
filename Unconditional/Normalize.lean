module

public import Unconditional.Cosine
public import Unconditional.ChangeVariables
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Isotropic normalization by diagonal transformations (§2). -/
open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section
namespace Unconditional.Body
variable {d : ℕ}


/-- The diagonal entries of the unnormalized second-moment matrix. -/
def variance (G : Body d) (i : Fin d) : ℝ := ∫ x in G.carrier, x i ^ 2

theorem variance_pos (G : Body d) (i : Fin d) : 0 < G.variance i := by
  let f (x : Point d) := x i ^ 2
  have hi : IntegrableOn f G.carrier :=
    ((continuous_apply i).pow 2).continuousOn.integrableOn_compact G.compact
  have hz : (volume : Measure (Point d)) {x | x i = 0} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i 0
  have hs : Function.support f =ᵐ[volume] (univ : Set (Point d)) := by
    filter_upwards [compl_mem_ae_iff.mpr hz] with x hx
    have hx' : x i ≠ 0 := hx
    exact ⟨fun _ => trivial, fun _ => pow_ne_zero 2 hx'⟩
  apply (integral_pos_iff_support_of_nonneg (f := f) (fun x => sq_nonneg _) hi).mpr
  rw [Measure.restrict_apply' G.compact.measurableSet,
    measure_congr (hs.inter (Filter.EventuallyEqSet.rfl)), Set.univ_inter]
  exact G.volume_pos

theorem mixed_integral_zero (G : Body d) {i j : Fin d} (hij : i ≠ j) :
    (∫ x in G.carrier, x i * x j) = 0 := by
  let ε := fun k : Fin d => decide (k = i)
  let f (x : Point d) := x i * x j
  have h := (reflect_preserves ε).setIntegral_preimage_emb
    (reflectEquiv ε).measurableEmbedding f G.carrier
  rw [G.reflect_preimage] at h
  have he (x : Point d) : f (reflect ε x) = -f x := by simp [ε, f, reflect, hij.symm]
  simp_rw [he, integral_neg] at h
  change (∫ x in G.carrier, f x) = 0
  linarith

/-- Only the diagonal of the second-moment matrix contributes. -/
theorem dot_square_integral (G : Body d) (ξ : Point d) :
    (∫ x in G.carrier, (dot x ξ)^2) = ∑ i, G.variance i * ξ i ^ 2 := by
  let f (i j : Fin d) (x : Point d) := x i * x j * (ξ i * ξ j)
  have he (x : Point d) : (dot x ξ)^2 = ∑ i, ∑ j, f i j x := by
    rw [sq, dot, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold f; ring
  have hi (i j : Fin d) (_ : j ∈ Finset.univ) : IntegrableOn (f i j) G.carrier :=
    (show Continuous (f i j) by unfold f; fun_prop).continuousOn.integrableOn_compact G.compact
  simp_rw [he]
  rw [integral_finsetSum _ (f := fun i x => ∑ j, f i j x)
    (fun i _ => integrable_finsetSum _ (hi i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hi i), Finset.sum_eq_single i]
  · simp only [f, integral_mul_const, variance, sq]
  · intro j _ hji
    simp only [f, integral_mul_const, G.mixed_integral_zero hji.symm, zero_mul]
  · simp

/-- Coordinatewise positive dilations. -/
def diagonal (w : Point d) (hw : ∀ i, 0 < w i) : Point d ≃L[ℝ] Point d :=
  ContinuousLinearEquiv.piCongrRight (M := fun _ => ℝ) (N := fun _ => ℝ)
    fun i => (LinearEquiv.smulOfUnit (Units.mk0 (w i) (hw i).ne')).toContinuousLinearEquiv

@[simp] theorem diagonal_apply (w : Point d) (hw : ∀ i, 0 < w i) (x : Point d) (i : Fin d) :
    diagonal w hw x i = w i * x i := rfl

def diagonalImage (G : Body d) (w : Point d) (hw : ∀ i, 0 < w i) : Body d where
  carrier := diagonal w hw '' G.carrier
  compact := G.compact.image (diagonal w hw).continuous
  convex := G.convex.linear_image (diagonal w hw).toLinearEquiv.toLinearMap
  interior_nonempty := by
    have h := (diagonal w hw).toHomeomorph.image_interior G.carrier
    exact h ▸ G.interior_nonempty.image (diagonal w hw).toHomeomorph
  signs := by
    rintro ε _ ⟨x, hx, rfl⟩
    refine ⟨reflect ε x, G.signs ε x hx, ?_⟩
    funext j
    cases h : ε j <;> simp [reflect, h]

/-- A common positive scalar enforces volume one. -/
theorem exists_unit_dilation (G : Body d) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ volume (r • G.carrier) = 1 := by
  have hv := ENNReal.toReal_pos G.volume_pos.ne' G.compact.measure_lt_top.ne
  let r := ((volume G.carrier).toReal⁻¹) ^ (d : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hv) _
  have he : r ^ d = (volume G.carrier).toReal⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_pos.mpr hv).le hd.ne'
  refine ⟨r, hr, ?_⟩
  rw [Measure.addHaar_smul_of_nonneg volume hr.le,
    show Module.finrank ℝ (Point d) = d by
      change Module.finrank ℝ (Fin d → ℝ) = d
      rw [Module.finrank_pi, Fintype.card_fin],
    he, ENNReal.ofReal_inv_of_pos hv, ENNReal.ofReal_toReal G.compact.measure_lt_top.ne,
    ENNReal.inv_mul_cancel G.volume_pos.ne' G.compact.measure_lt_top.ne]

private theorem weighted_second_moment (G : Body d) (r : ℝ)
    (w : Point d) (hw : ∀ i, 0 < w i) (hw' : ∀ i, w i = r / Real.sqrt (G.variance i))
    (ξ : Point d) :
    (∫ x in G.carrier, (dot (diagonal w hw x) ξ)^2) = r^2 * ∑ i, ξ i ^ 2 := by
  let η (i : Fin d) := w i * ξ i
  have he (x : Point d) : dot (diagonal w hw x) ξ = dot x η := by
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    rw [diagonal_apply]
    unfold η
    ring
  simp_rw [he]
  rw [G.dot_square_integral, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hv := G.variance_pos i
  unfold η
  rw [hw', mul_pow, div_pow, Real.sq_sqrt hv.le]
  field_simp

private theorem unit_image_carrier (G : Body d) (w : Point d) (hw : ∀ i, 0 < w i)
    (r : ℝ) (hr : 0 < r) :
    (G.diagonalImage (fun i => r * w i) (fun i => mul_pos hr (hw i))).carrier =
      r • (G.diagonalImage w hw).carrier := by
  change _ = (fun x : Point d => r • x) '' ((diagonal w hw) '' G.carrier)
  rw [Set.image_image]
  unfold diagonalImage
  simp only
  apply congrArg (fun f : Point d → Point d => f '' G.carrier)
  funext x i
  rw [diagonal_apply, Pi.smul_apply, smul_eq_mul, diagonal_apply, mul_assoc]

/-- Every unconditional body admits an isotropic normalization by positive
coordinate dilations, preserving all the coordinate sign symmetries. -/
theorem exists_isotropic (G : Body d) (hd : 0 < d) :
    ∃ (H : Body d) (e : Point d ≃L[ℝ] Point d),
      H.carrier = e '' G.carrier ∧ Isotropic H := by
  let w (i : Fin d) := (Real.sqrt (G.variance i))⁻¹
  have hw (i : Fin d) : 0 < w i := inv_pos.mpr (Real.sqrt_pos.mpr (G.variance_pos i))
  obtain ⟨r, hr, hvol⟩ := (G.diagonalImage w hw).exists_unit_dilation hd
  let v (i : Fin d) := r * w i
  have hv (i : Fin d) : 0 < v i := mul_pos hr (hw i)
  let e := diagonal v hv
  let H := G.diagonalImage v hv
  have he : H.carrier = e '' G.carrier := rfl
  have hu : volume H.carrier = 1 := by
    change volume (G.diagonalImage (fun i => r * w i) _).carrier = 1
    rw [unit_image_carrier G w hw r hr]
    exact hvol
  have hpos := ENNReal.toReal_pos G.volume_pos.ne' G.compact.measure_lt_top.ne
  let c := (volume G.carrier).toReal⁻¹ * r^2
  have hc : 0 < c := mul_pos (inv_pos.mpr hpos) (sq_pos_of_pos hr)
  refine ⟨H, e, he, hu, Real.sqrt c, Real.sqrt_pos.mpr hc, ?_⟩
  intro ξ
  rw [Real.sq_sqrt hc.le]
  let f (x : Point d) := (dot x ξ)^2
  have hcvar := (G.uniform_image H e he).integral_comp
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f
  simp only [uniform, integral_smul_measure, ENNReal.toReal_inv, hu, ENNReal.toReal_one, inv_one,
    smul_eq_mul, one_mul] at hcvar
  change (∫ x in H.carrier, f x) = _
  rw [← hcvar]
  have hw' (i : Fin d) : v i = r / Real.sqrt (G.variance i) := (div_eq_mul_inv _ _).symm
  rw [show (∫ x in G.carrier, f (e x)) = r^2 * ∑ i, ξ i ^ 2 from
    G.weighted_second_moment r v hv hw' ξ]
  exact (mul_assoc _ _ _).symm

end Unconditional.Body
