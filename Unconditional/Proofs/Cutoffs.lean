module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Unconditional.Paper
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-! A common cutoff on two Euclidean Lp spaces. -/

namespace PilotLean.D.Interpolation
open MeasureTheory Filter Unconditional
open scoped ENNReal SchwartzMap FourierTransform Topology ContDiff
noncomputable section
variable {d : ℕ}
theorem cutoff_op {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)] (hab : b ≤ a)
    (φ : ContDiffBump (0 : Euclid d)) :
    ∃ T : Lp ℂ a (volume : Measure (Euclid d)) →L[ℂ] Lp ℂ b (volume : Measure (Euclid d)),
      ∀ f, ⇑(T f) =ᵐ[volume] fun x => (φ x : ℂ) * f x := by
  let c := (b⁻¹ - a⁻¹)⁻¹
  have hc : ENNReal.HolderTriple c a b :=
    ⟨by rw [show c = _ from rfl,inv_inv,tsub_add_cancel_of_le (ENNReal.inv_le_inv.mpr hab)]⟩
  have hc1 : Fact (1 ≤ c) := ⟨(show 1 ≤ b from Fact.out).trans (ENNReal.HolderTriple.le c a b)⟩
  have hm : MemLp (fun x => (φ x : ℂ)) c volume :=
    (Complex.continuous_ofReal.comp φ.continuous).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
  let Z := ContinuousLinearMap.mul ℂ ℂ
  refine ⟨Z.holderL volume c a b (hm.toLp _),fun f => ?_⟩
  refine (Z.coeFn_holder (r := b) (hm.toLp _) f).trans ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  rfl

def bump (d i : ℕ) : ContDiffBump (0 : Euclid d) where
  rIn := i + 1
  rOut := i + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem cutoff_tendsto {a : ℝ≥0∞} [Fact (1 ≤ a)] (ha : a ≠ ⊤)
    (f : Lp ℂ a (volume : Measure (Euclid d)))
    (u : ℕ → Lp ℂ a (volume : Measure (Euclid d)))
    (h : ∀ i, ⇑(u i) =ᵐ[volume] fun x => (bump d i x : ℂ) * f x) :
    Tendsto u atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨v,⟨g,eg,hg,_⟩,hd⟩ :=
    (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure (Euclid d))) ha).exists_dist_lt f he
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euclid d)).mp hg.isBounded
  obtain ⟨N,hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with i hi
  refine lt_of_le_of_lt ?_ hd
  rw [Lp.dist_def,Lp.dist_def]
  apply ENNReal.toReal_mono ((Lp.memLp f).sub (Lp.memLp v)).eLpNorm_lt_top.ne
  apply eLpNorm_mono_ae ((Lp.memLp (u i)).sub (Lp.memLp f)).aestronglyMeasurable
  filter_upwards [h i,eg] with x hx ex
  simp only [Pi.sub_apply,hx,ex]
  by_cases hgx : g x = 0
  · rw [hgx, sub_zero,← sub_one_mul,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(bump d i).nonneg' x,(bump d i).le_one (x := x)]
  · have hh : x ∈ Metric.closedBall (0 : Euclid d) (bump d i).rIn := by
      have hh := Metric.mem_closedBall.mp (hR (subset_tsupport g hgx))
      apply Metric.mem_closedBall.mpr
      change dist x 0 ≤ (i : ℝ) + 1
      linarith [show (N : ℝ) ≤ i by exact_mod_cast hi]
    simp [(bump d i).one_of_mem_closedBall hh]

end
end PilotLean.D.Interpolation
