module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Lemma 2.1, the diagonal estimate

On the finite sign cube, averaging sign conjugates of the column operator
selects exactly its diagonal. The only probabilistic estimate assumed below
is the upper Khintchine bound in its integrated first-moment form.
-/

noncomputable section
namespace Unconditional
open Finset MeasureTheory
open scoped ENNReal

variable {ι : Type*}

def radSign (ε : ι → Bool) (i : ι) : ℂ := if ε i then 1 else -1

@[simp] theorem norm_radSign (ε : ι → Bool) (i : ι) : ‖radSign ε i‖ = 1 := by
  cases h : ε i <;> simp [radSign, h]

variable [Fintype ι] [DecidableEq ι]

theorem radSign_cancel {i j : ι} (h : i ≠ j) :
    (∑ ε : ι → Bool, radSign ε i * radSign ε j) = 0 := by
  let flip := fun (ε : ι → Bool) (k : ι) => if k = i then !(ε k) else ε k
  have inv : Function.Involutive flip := by
    intro ε
    funext k
    by_cases hk : k = i <;> simp [flip, hk]
  let e : (ι → Bool) ≃ (ι → Bool) := ⟨flip, flip, inv, inv⟩
  let f := fun ε : ι → Bool => radSign ε i * radSign ε j
  have hh : (∑ ε, f ε) = ∑ ε, -f ε := by
    refine Fintype.sum_equiv e _ _ ?_
    intro ε
    change f ε = - f (flip ε)
    cases he : ε i <;> cases hj : ε j <;> simp [f, radSign, flip, he, hj, h.symm]
  rw [sum_neg_distrib] at hh
  change (∑ ε, f ε) = 0
  linear_combination hh / 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def radSum (f : ι → E) (ε : ι → Bool) : E := ∑ j, radSign ε j • f j

theorem radSum_diagonal (B : ι → E →L[ℂ] E) (f : ι → E) :
    (∑ ε : ι → Bool, fun i => radSign ε i • B i (radSum f ε)) =
      Fintype.card (ι → Bool) • (fun i => B i (f i)) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, radSum, map_sum, map_smul, smul_sum, smul_smul]
  rw [sum_comm, sum_eq_single i]
  · have hs (ε : ι → Bool) : radSign ε i * radSign ε i = 1 := by
      cases h : ε i <;> simp [radSign, h]
    simp [hs]
  · intro j _ hji
    rw [← sum_smul, radSign_cancel hji.symm, zero_smul]
  · simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ≥0∞} [Fact (1 ≤ q)]

def asVector (f : ι → Lp ℂ q μ) (x : X) : EuclideanSpace ℂ ι :=
  (WithLp.equiv 2 (ι → ℂ)).symm (fun i => f i x)

omit [DecidableEq ι] [Fact (1 ≤ q)] in
theorem asVector_memLp (f : ι → Lp ℂ q μ) : MemLp (asVector f) q μ := by
  have hm : AEMeasurable (fun x => fun i => f i x) μ :=
    AEMeasurable.of_eval (fun i => (Lp.memLp (f i)).aemeasurable)
  have hs : AEStronglyMeasurable (asVector f) μ :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp_aestronglyMeasurable
      hm.aestronglyMeasurable
  have hsum : MemLp (fun x => ∑ i, ‖f i x‖) q μ :=
    memLp_finsetSum univ (fun i _ => (Lp.memLp (f i)).norm)
  apply hsum.mono' hs
  refine ae_of_all _ fun x => ?_
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => norm_nonneg _,
    sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- Assemble the coordinates as a single vector-valued `L^q` function. -/
def vectorLp : (ι → Lp ℂ q μ) →ₗ[ℂ] Lp (EuclideanSpace ℂ ι) q μ where
  toFun f := (asVector_memLp f).toLp (asVector f)
  map_add' f g := by
    apply Lp.ext
    have h : ∀ᵐ x ∂μ, ∀ i, (f i + g i) x = f i x + g i x :=
      ae_all_iff.mpr fun i => Lp.coeFn_add _ _
    filter_upwards [(asVector_memLp (f + g)).coeFn_toLp, Lp.coeFn_add
      ((asVector_memLp f).toLp _) ((asVector_memLp g).toLp _),
      (asVector_memLp f).coeFn_toLp, (asVector_memLp g).coeFn_toLp, h] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄]
    exact PiLp.ext (h₅)
  map_smul' c f := by
    apply Lp.ext
    have h : ∀ᵐ x ∂μ, ∀ i, (c • f i) x = c • f i x :=
      ae_all_iff.mpr fun i => Lp.coeFn_smul _ _
    filter_upwards [(asVector_memLp (c • f)).coeFn_toLp, Lp.coeFn_smul c
      ((asVector_memLp f).toLp _), (asVector_memLp f).coeFn_toLp, h] with x h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃]
    exact PiLp.ext h₄

set_option maxHeartbeats 600000 in
omit [DecidableEq ι] [Fact (1 ≤ q)] in
theorem vectorLp_sign (f : ι → Lp ℂ q μ) (ε : ι → Bool) :
    ‖vectorLp (fun i => radSign ε i • f i)‖ = ‖vectorLp f‖ := by
  let g := fun i => radSign ε i • f i
  change ‖(asVector_memLp g).toLp (asVector g)‖ = ‖(asVector_memLp f).toLp (asVector f)‖
  rw [Lp.norm_toLp, Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  refine eLpNorm_congr_norm_ae (asVector_memLp g).aestronglyMeasurable
    (asVector_memLp f).aestronglyMeasurable ?_
  have h : ∀ᵐ x ∂μ, ∀ i, g i x = radSign ε i • f i x :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul _ _
  filter_upwards [h] with x hx
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change ‖g i x‖ ^ 2 = ‖f i x‖ ^ 2
  rw [hx, norm_smul, norm_radSign, one_mul]

/-- Lemma 2.1 for finite families. `hKh` is the upper Khintchine inequality
integrated in the sign variable and the space variable, after clearing
the cardinality of the sign cube. -/
theorem diagonal_estimate (B : ι → Lp ℂ q μ →L[ℂ] Lp ℂ q μ)
    {A K : ℝ} (hA : 0 ≤ A)
    (hB : ∀ f, ‖vectorLp (fun i => B i f)‖ ≤ A * ‖f‖)
    (hKh : ∀ f : ι → Lp ℂ q μ, (∑ ε, ‖radSum f ε‖) ≤
      (Fintype.card (ι → Bool) : ℝ) * K * ‖vectorLp f‖)
    (f : ι → Lp ℂ q μ) :
    ‖vectorLp (fun i => B i (f i))‖ ≤ K * A * ‖vectorLp f‖ := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := ι → Bool)) :
    (0 : ℝ) < Fintype.card (ι → Bool))
  calc
    _ = ‖vectorLp (∑ ε : ι → Bool, fun i => radSign ε i • B i (radSum f ε))‖ := by
      rw [radSum_diagonal, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ ε : ι → Bool, ‖vectorLp (fun i => radSign ε i • B i (radSum f ε))‖ := by
      rw [map_sum]
      exact norm_sum_le _ _
    _ ≤ ∑ ε, A * ‖radSum f ε‖ := by
      apply sum_le_sum
      intro ε _
      rw [vectorLp_sign (fun i => B i (radSum f ε))]
      exact hB _
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hKh f) hA).trans_eq (by ring)

end Unconditional
