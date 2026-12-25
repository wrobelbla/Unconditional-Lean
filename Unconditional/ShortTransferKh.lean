module

public import Unconditional.ShortTransfer
public import Unconditional.ColumnCalc
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! The single scalar upper Khintchine inequality suffices for both
applications of Lemma 2.1, in §5 on functions and in §6 on Lᵖ classes. -/
noncomputable section
namespace Unconditional
open Finset MeasureTheory
open scoped ENNReal

/-- Scalar upper Khintchine inequality. The sum over the sign cube has
been left unnormalized on both sides. -/
def ScalarKhintchine (q C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → ℂ),
    (∑ ε : ι → Bool, ‖∑ j ∈ s, radSign ε j * a j‖ₑ ^ q) ≤
      (Fintype.card (ι → Bool) : ℝ≥0∞) * ENNReal.ofReal C ^ q *
        ‖Real.sqrt (∑ j ∈ s, ‖a j‖ ^ 2)‖ₑ ^ q

variable {q C : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem integrated_khintchine (hq : 1 ≤ q) (hk : ScalarKhintchine q C)
    {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (f : ι → X → ℂ)
    (hf : ∀ j ∈ s, MemLp (f j) (ENNReal.ofReal q) μ) :
    (∑ ε : ι → Bool, eLpNorm (fun x => ∑ j ∈ s, radSign ε j * f j x)
      (ENNReal.ofReal q) μ) ≤
    (Fintype.card (ι → Bool) : ℝ≥0∞) * ENNReal.ofReal C *
      eLpNorm (fun x => Real.sqrt (∑ j ∈ s, ‖f j x‖ ^ 2)) (ENNReal.ofReal q) μ := by
  let g (ε : ι → Bool) (x : X) := ∑ j ∈ s, radSign ε j * f j x
  let r (x : X) := Real.sqrt (∑ j ∈ s, ‖f j x‖ ^ 2)
  let N := (Fintype.card (ι → Bool) : ℝ≥0∞)
  let A (ε : ι → Bool) := eLpNorm (g ε) (ENNReal.ofReal q) μ
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hg (ε : ι → Bool) : MemLp (g ε) (ENNReal.ofReal q) μ :=
    memLp_finsetSum s (f := fun j x => radSign ε j * f j x)
      (fun j hj => (hf j hj).const_mul _)
  have hr : AEStronglyMeasurable r μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s fun j hj => (hf j hj).aestronglyMeasurable.norm.pow 2)
  have hm (ε : ι → Bool) : AEMeasurable (fun x => ‖g ε x‖ₑ ^ q) μ :=
    (hg ε).aestronglyMeasurable.eNorm.pow_const q
  have hn : N ≠ 0 := by
    unfold N
    exact_mod_cast (Fintype.card_pos (α := ι → Bool)).ne'
  have hn' : N ≠ ⊤ := by simp [N]
  have hcp : ENNReal.ofReal C ^ q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hh : (∑ ε, A ε ^ q) ≤ N * ENNReal.ofReal C ^ q *
      eLpNorm r (ENNReal.ofReal q) μ ^ q := by
    unfold A
    rw [norm_pow_eq hp hr]
    simp_rw [fun ε => norm_pow_eq hp (hg ε).aestronglyMeasurable]
    rw [← lintegral_finsetSum' univ (f := fun ε x => ‖g ε x‖ₑ ^ q)
      (fun ε _ => hm ε), ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hn' hcp)]
    exact lintegral_mono fun x => hk ι s (fun j => f j x)
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  have hy : (∑ ε, A ε) ^ q ≤ N ^ (q - 1) * ∑ ε, A ε ^ q := by
    simpa only [card_univ, N] using ENNReal.rpow_sum_le_const_mul_sum_rpow univ A hq
  refine hy.trans ((mul_le_mul_of_nonneg_left hh bot_le).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have he : N ^ (q - 1) * N = N ^ q := by
    nth_rw 2 [← ENNReal.rpow_one N]
    rw [← ENNReal.rpow_add _ _ hn hn', sub_add_cancel]
  rw [← mul_assoc, ← mul_assoc, he]

theorem signBound_of_khintchine (hq : 1 ≤ q) (hk : ScalarKhintchine q C) :
    SignBound q C := by
  intro d s f hf
  have hs (ε : Fin d → Bool) : signCombination s f ε =
      fun x => ∑ j ∈ s, radSign ε j * f j x := by
    funext x
    simp only [signCombination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hs]
  exact integrated_khintchine hq hk s f hf

private theorem rad_sum_ae {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → Lp ℂ (lpIndex q) μ) (ε : ι → Bool) :
    ((radSum f ε : Lp ℂ (lpIndex q) μ) : X → ℂ) =ᵐ[μ] fun x => ∑ j, radSign ε j * f j x := by
  classical
  unfold radSum
  suffices ∀ s : Finset ι, ((∑ j ∈ s, radSign ε j • f j : Lp ℂ (lpIndex q) μ) : X → ℂ)
      =ᵐ[μ] fun x => ∑ j ∈ s, radSign ε j * f j x from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using! (Lp.coeFn_zero ℂ (lpIndex q) μ)
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    filter_upwards [Lp.coeFn_add (radSign ε i • f i) (∑ j ∈ s, radSign ε j • f j),
      Lp.coeFn_smul (radSign ε i) (f i), ih] with x hx hx' hsum
    rw [hx, Pi.add_apply, hx', hsum]
    rfl

/-- The integrated Khintchine estimate on any measure space. -/
theorem khintchine_lp (hq : 1 ≤ q) (hC : 0 ≤ C) (hk : ScalarKhintchine q C)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Lp ℂ (lpIndex q) μ) :
    (∑ ε, ‖radSum f ε‖) ≤ (Fintype.card (ι → Bool) : ℝ) * C * ‖vectorLp f‖ := by
  let g : ι → X → ℂ := fun i => f i
  have hf (i : ι) (_ : i ∈ (univ : Finset ι)) : MemLp (g i) (ENNReal.ofReal q) μ := by
    rw [← lpIndex_eq hq]
    exact Lp.memLp _
  have h := integrated_khintchine hq hk univ g hf
  let W := eLpNorm (asVector f) (lpIndex q) μ
  have hw : eLpNorm (fun x => Real.sqrt (∑ j, ‖g j x‖ ^ 2))
      (ENNReal.ofReal q) μ = W := by
    unfold W
    rw [← lpIndex_eq hq, ← eLpNorm_norm (asVector f) (asVector_memLp f).aestronglyMeasurable]
    simp_rw [EuclideanSpace.norm_eq]
    rfl
  have hm (ε : ι → Bool) :
      eLpNorm (fun x => ∑ j, radSign ε j * g j x) (ENNReal.ofReal q) μ =
      eLpNorm ((radSum f ε : Lp ℂ (lpIndex q) μ) : X → ℂ) (lpIndex q) μ := by
    rw [← lpIndex_eq hq]
    exact eLpNorm_congr_ae (rad_sum_ae f ε).symm
  simp_rw [hw, hm] at h
  have he : ‖vectorLp f‖ = W.toReal := Lp.norm_toLp _ (asVector_memLp f)
  have hfin : (Fintype.card (ι → Bool) : ℝ≥0∞) * ENNReal.ofReal C * W ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (asVector_memLp f).eLpNorm_lt_top.ne
  rw [he]
  have hh := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_sum (fun ε _ => (Lp.memLp (radSum f ε)).eLpNorm_lt_top.ne)] at hh
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hC] using hh

theorem columnKh_of_khintchine (hq : 1 ≤ q) (hC : 0 ≤ C) (hk : ScalarKhintchine q C) :
    ColumnCalc.Kh q C := by
  intro d s f
  exact khintchine_lp hq hC hk f

end Unconditional
