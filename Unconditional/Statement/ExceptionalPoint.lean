module

public import Unconditional.Statement.Compare
public import Unconditional.Proofs.BrunnMinkowski
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

/- A test of the literal wording immediately BEFORE Theorem 1.2.
   The uniform law on [-1,1] × {0} sees a nonintegrable restriction at x=0, t=1.
   The chosen representative is zero Lebesgue-a.e. in dimension two. -/
noncomputable section
namespace ExceptionalPoint
open Article Unconditional Unconditional.CoordReduction MeasureTheory Set
open scoped ENNReal

def unit : Body 1 where
  carrier := Metric.closedBall 0 1
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  interior_nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr
    (Metric.closedBall_mem_nhds _ zero_lt_one)⟩
  signs b x hx := by
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hx ⊢
    intro i
    unfold reflect
    split <;> simpa using hx i

def e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := (Equiv.sumComm _ _).trans finSumFinEquiv

def line : Measure (X 2) := unit.uniform.map (incl e)

theorem cut (S : Set (X 1)) : unit.uniform (S ∩ unit.carrier) = unit.uniform S := by
  rw [unit.uniform_apply,unit.uniform_apply]
  simp

theorem line_signs (b : Fin 2 → Bool) (A : Set (X 2)) :
    line (reflect b '' A) = line A := by
  let c := fun j : Fin 1 => b (e (.inr j))
  have h (x : X 1) : reflect b (incl e x) = incl e (reflect c x) := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i <;> simp [reflect, incl, join_left, join_right, c]
  have pre (d : ℕ) (u : Fin d → Bool) (S : Set (X d)) :
      reflect u '' S = reflect u ⁻¹' S :=
    congrFun (Set.image_eq_preimage_of_inverse (f := reflect u) (g := reflect u)
        (reflect_twice u) (reflect_twice u)) S
  unfold line
  rw [(emb e).map_apply, (emb e).map_apply, ← unit.uniform_signs c (incl e ⁻¹' A), pre, pre]
  congr 1
  ext x
  simp only [mem_preimage, h]

def lineLaw : Law 2 where
  μ := line
  probability := (Measure.isProbabilityMeasure_map_iff (emb e).measurable.aemeasurable).mpr
    unit.uniform_probability
  signs b A _ := line_signs b A
  logConcave A B hA _ hB _ θ hθ ht := by
    unfold line
    rw [(emb e).map_apply, (emb e).map_apply, (emb e).map_apply, ← cut (incl e ⁻¹' A),
      ← cut (incl e ⁻¹' B)]
    have hk (S : Set (X 2)) (hS : IsCompact S) :
        IsCompact (incl e ⁻¹' S ∩ unit.carrier) := by
      rw [inter_comm]
      exact unit.compact.inter_right (hS.isClosed.preimage (incl_continuous e))
    refine (unit.uniform_logConcave PilotLean.A.solved _ _ (hk A hA) (hk B hB)
      _ _ (sub_pos.mpr ht) hθ (sub_add_cancel _ _)).trans (measure_mono ?_)
    rintro z ⟨x,⟨hx,_⟩,y,⟨hy,_⟩,rfl⟩
    exact ⟨incl e x,hx,incl e y,hy,(incl_linear e _ _ x y).symm⟩

def f (x : X 2) : ℂ :=
  if x (e (.inl 0)) = 0 then ((|x (e (.inr 0))|⁻¹ : ℝ) : ℂ) else 0

theorem zero_ae : f =ᵐ[volume] 0 := by
  have hn : ∀ᵐ x : X 2 ∂volume, x (e (.inl 0)) ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) _ _
  filter_upwards [hn] with x hx
  simp [f,hx]

theorem divergence : ¬ Integrable (fun y => f (0 - (1:ℝ) • y)) line := by
  intro hi
  rw [line, (emb e).integrable_map_iff, Body.uniform, integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr unit.compact.measure_lt_top.ne)
    (ENNReal.inv_ne_top.mpr unit.volume_pos.ne')] at hi
  let v := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hv : MeasurePreserving v volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have sub : Ioo (0:ℝ) 1 ⊆ v ⁻¹' unit.carrier := by
    intro t ht
    change v t ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    change ‖t‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.le
  have hnorm := ((hv.integrableOn_comp_preimage v.measurableEmbedding).mpr hi.norm).mono_set sub
  have he : IntegrableOn (fun t : ℝ => t ^ (-1:ℝ)) (Ioo (0:ℝ) 1) volume := by
    refine hnorm.congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp only [Function.comp_apply, one_smul, zero_sub, f, Pi.neg_apply, incl, join_left,
      join_right, Pi.zero_apply, neg_zero, ite_true, abs_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_abs, Real.rpow_neg_one]
    change |t|⁻¹ = t⁻¹
    rw [abs_of_pos ht.1]
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp he)

theorem pointwise_warning :
    ∃ (μ : Measure (X 2)) (u : X 2 → ℂ), LM μ ∧ Measurable u ∧
      (∀ p : ℝ≥0∞, MemLp u p volume) ∧ u =ᵐ[volume] 0 ∧
        ¬ Integrable (fun y => u (0 - (1:ℝ) • y)) μ := by
  refine ⟨line, f, Compare.validLaw lineLaw, ?_, ?_, zero_ae, divergence⟩
  · unfold f
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
      (by fun_prop) measurable_const
  · intro p
    rw [memLp_congr_ae zero_ae]
    simp

end ExceptionalPoint
end
