module

public import Unconditional.ShortTransferSigns

@[expose] public section

/-!
# Lemma 2.1 for countable index sets

We use the extended pointwise ℓ² norm, defined as a supremum over finite
coordinate sets. This also covers families whose square function is not
integrable. Monotone convergence identifies its Lᵖ norm with the supremum
of the Lᵖ norms of the finite columns. The Khintchine constant can thus be
chosen before the space, the measure and the index type.
-/

noncomputable section
namespace Unconditional.Diagonal
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type} {q : ℝ}

def partialSquare (f : ι → Lp ℂ (lpIndex q) μ) (s : Finset ι) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∑ i ∈ s, ‖f i x‖ ^ 2))

def square (f : ι → Lp ℂ (lpIndex q) μ) (x : X) : ℝ≥0∞ :=
  ⨆ s : Finset ι, partialSquare f s x

theorem partialSquare_measurable (f : ι → Lp ℂ (lpIndex q) μ) (s : Finset ι) :
    Measurable (partialSquare f s) :=
  (Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum s fun i _ => (Lp.stronglyMeasurable (f i)).measurable.norm.pow_const 2)
  ).ennreal_ofReal

theorem square_measurable [Countable ι] (f : ι → Lp ℂ (lpIndex q) μ) :
    Measurable (square f) :=
  Measurable.iSup (partialSquare_measurable f)

theorem partialSquare_mono (f : ι → Lp ℂ (lpIndex q) μ) :
    Monotone (partialSquare f) := by
  intro s t h x
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg ‖f i x‖)))

theorem partialSquare_norm (f : ι → Lp ℂ (lpIndex q) μ) (s : Finset ι) :
    eLpNorm (partialSquare f s) (lpIndex q) μ =
      ENNReal.ofReal ‖vectorLp (fun i : s => f i.val)‖ := by
  let g : s → Lp ℂ (lpIndex q) μ := fun i => f i.val
  have he : partialSquare f s = fun x => ‖asVector g x‖ₑ := by
    funext x
    rw [← ofReal_norm, EuclideanSpace.norm_eq, partialSquare,
      ← Finset.sum_coe_sort s (fun i => ‖f i x‖ ^ 2)]
    rfl
  rw [he, eLpNorm_eNorm _ (asVector_memLp g).aestronglyMeasurable]
  change _ = ENNReal.ofReal ‖(asVector_memLp g).toLp (asVector g)‖
  rw [Lp.norm_toLp, ENNReal.ofReal_toReal (asVector_memLp g).eLpNorm_lt_top.ne]

theorem square_norm [Countable ι] (hq : 1 ≤ q) (f : ι → Lp ℂ (lpIndex q) μ) :
    eLpNorm (square f) (lpIndex q) μ =
      ⨆ s : Finset ι, ENNReal.ofReal ‖vectorLp (fun i : s => f i.val)‖ := by
  classical
  have hp := zero_lt_one.trans_le hq
  let U := fun s : Finset ι => fun x => (partialSquare f s x) ^ q
  have hm : ∀ s, Measurable (U s) := fun s =>
    ENNReal.continuous_rpow_const.measurable.comp (partialSquare_measurable f s)
  have hmono : Monotone U := fun _ _ h x =>
    ENNReal.rpow_le_rpow (partialSquare_mono f h x) hp.le
  have aux (g : X → ℝ≥0∞) (hg : Measurable g) :
      eLpNorm g (lpIndex q) μ = (∫⁻ x, (g x) ^ q ∂μ) ^ (1 / q) := by
    rw [lpIndex_eq hq, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    rfl
  have he : (fun x => (square f x) ^ q) = fun x => ⨆ s, U s x := by
    funext x
    exact (ENNReal.orderIsoRpow q hp).map_iSup (fun s => partialSquare f s x)
  simp_rw [← partialSquare_norm f, fun s => aux _ (partialSquare_measurable f s)]
  rw [aux _ (square_measurable f), he, lintegral_iSup_directed_of_measurable hm hmono.directed_le]
  exact (ENNReal.orderIsoRpow (1/q) (one_div_pos.mpr hp)).map_iSup (fun s => ∫⁻ x, U s x ∂μ)

/-- Lemma 2.1. No σ-finiteness assumption is needed. -/
theorem lemma21 (q : ℝ) (hq : 1 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
      {I : Type} [Countable I] (B : I → Lp ℂ (lpIndex q) ν →L[ℂ] Lp ℂ (lpIndex q) ν)
      {A : ℝ}, 0 ≤ A →
      (∀ g, eLpNorm (square (fun i => B i g)) (lpIndex q) ν ≤ ENNReal.ofReal (A * ‖g‖)) →
      ∀ f : I → Lp ℂ (lpIndex q) ν,
        eLpNorm (square (fun i => B i (f i))) (lpIndex q) ν ≤
          ENNReal.ofReal (K * A) * eLpNorm (square f) (lpIndex q) ν := by
  obtain ⟨K,hK,hk⟩ := scalar_khintchine q hq.le
  refine ⟨K,hK,?_⟩
  intro Y _ ν I _ B A hA hB f
  classical
  rw [square_norm hq.le, square_norm hq.le]
  refine iSup_le fun s => ?_
  have hb (g : Lp ℂ (lpIndex q) ν) :
      ‖vectorLp (fun i : s => B i.val g)‖ ≤ A * ‖g‖ := by
    have H := hB g
    rw [square_norm hq.le] at H
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (norm_nonneg g))).mp
      ((le_iSup _ s).trans H)
  have h := diagonal_estimate (fun i : s => B i.val) hA hb
    (khintchine_lp hq.le hK.le hk) (fun i : s => f i.val)
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hK.le hA)]
  exact mul_le_mul_of_nonneg_left (le_iSup (fun t : Finset I => ENNReal.ofReal ‖vectorLp (fun i : t => f i.val)‖) s) bot_le

end Unconditional.Diagonal
