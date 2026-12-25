module

public import Unconditional.Supplement.Prekopa
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

/-!
# Prékopa–Leindler with a hypothesis almost everywhere in the product

For bounded inputs we repair the functions on null sets using differentiation
of the averages of g^b and h. Simultaneous truncation and monotone convergence
then give the result even when one or more integrals are infinite.
-/
noncomputable section
namespace PaperCheck.PL
open MeasureTheory Set Real Unconditional Filter Topology Metric
open scoped ENNReal Pointwise

variable {d : ℕ} {a b M : ℝ} {f g h : Point d → ℝ}

private theorem shift_average (h : Point d → ℝ) (x y : Point d) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r) :
    (⨍ z in closedBall y r, h (x + b • z)) =
      ⨍ z in closedBall (x + b • y) (b*r), h z := by
  have he : (∫ z in closedBall (b • y) (b*r), h (x + z)) =
      ∫ z in closedBall (x + b • y) (b*r), h z := by
    rw [← integral_indicator measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall,
      ← integral_add_left_eq_self ((closedBall (x + b • y) (b*r)).indicator h) x]
    apply integral_congr_ae
    filter_upwards with z
    simp [Set.indicator,mem_closedBall,dist_add_left]
  rw [setAverage_eq, setAverage_eq,
    Measure.setIntegral_comp_smul_of_pos volume (fun z => h (x + z)) _ hb,
    smul_closedBall b y hr.le,Real.norm_of_nonneg hb.le,he,
    Measure.addHaar_real_closedBall volume y hr.le,
    Measure.addHaar_real_closedBall volume _ (mul_pos hb hr).le, mul_pow]
  simp only [smul_eq_mul, mul_inv_rev]
  ring

private def good (f : Point d → ℝ) (y : Point d) : Prop :=
  Tendsto (fun r => ⨍ z in closedBall y r, f z) (𝓝[>] (0:ℝ)) (𝓝 (f y))

private theorem almost_good (hi : LocallyIntegrable f volume) :
    ∀ᵐ y ∂volume, good f y := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average hi] with y hy
  exact hy.comp (Besicovitch.tendsto_filterAt volume y)

private theorem local_of_bdd (hf : AEMeasurable f volume) (h : ∀ x, f x ∈ Icc 0 M) :
    LocallyIntegrable f volume := by
  refine (locallyIntegrable_const M).mono hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (h x).1]
  exact (h x).2.trans (le_abs_self M)

private theorem at_good {u : ℝ} {x y : Point d} (hb : 0 < b)
    (ig : LocallyIntegrable g volume) (hh : AEMeasurable h volume) (bh : ∀ z, h z ∈ Icc 0 M)
    (hx : ∀ᵐ z ∂volume, u * g z ≤ h (x + b • z))
    (hy : good g y) (hz : good h (x + b • y)) : u * g y ≤ h (x + b • y) := by
  have hs : Tendsto (fun r => b*r) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero,id_eq] using
        (tendsto_const_nhds (x := b)).mul (tendsto_id.mono_left nhdsWithin_le_nhds
          : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hb hr
  have ih : LocallyIntegrable (fun z => h (x + b • z)) volume :=
    local_of_bdd (hh.comp_quasiMeasurePreserving
      ((measurePreserving_add_left volume x).quasiMeasurePreserving.comp
        (volume.quasiMeasurePreserving_smul hb.ne'))) (fun z => bh _)
  unfold good at hy hz
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hy) (hz.comp hs) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change u * (⨍ z in closedBall y r, g z) ≤ ⨍ z in closedBall (x + b • y) (b*r), h z
  rw [← shift_average h x y hb hr, setAverage_eq, setAverage_eq,
    smul_eq_mul,smul_eq_mul,mul_left_comm,← integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_ae
    ((ig.integrableOn_isCompact (isCompact_closedBall _ _)).const_mul _)
    (ih.integrableOn_isCompact (isCompact_closedBall _ _)) hx)
    (inv_nonneg.mpr measureReal_nonneg)

private theorem mean_le (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {x y : ℝ} (hx : x ∈ Icc 0 M) (hy : y ∈ Icc 0 M) :
    x ^ a * y ^ b ≤ M := by
  refine (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx.1 hy.1 hab).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le)
    (mul_le_mul_of_nonneg_left hy.2 hb.le)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem essential_bounded (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hh : AEMeasurable h volume) (bf : ∀ x, f x ∈ Icc 0 M) (bg : ∀ y, g y ∈ Icc 0 M)
    (bh : ∀ z, h z ∈ Icc 0 M) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (H : ∀ᵐ w : Point d × Point d ∂volume.prod volume,
      f w.1 ^ a * g w.2 ^ b ≤ h (a • w.1 + b • w.2)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ a * (∫⁻ y, ENNReal.ofReal (g y)) ^ b ≤
      ∫⁻ z, ENNReal.ofReal (h z) := by
  classical
  let G := fun y => g y ^ b
  have ig : LocallyIntegrable G volume := local_of_bdd (hg.pow_const b)
    (fun y => ⟨Real.rpow_nonneg (bg y).1 b,Real.rpow_le_rpow (bg y).1 (bg y).2 hb.le⟩)
  let valid := fun x => ∀ᵐ y ∂volume, f x ^ a * g y ^ b ≤ h (a • x + b • y)
  let F' := fun x => if valid x then f x else 0
  let G' := fun y => if good G y then g y else 0
  let H' := fun z => if good h z then h z else M
  have ef : f =ᵐ[volume] F' := by
    filter_upwards [Measure.ae_ae_of_ae_prod H] with x hx
    exact (ite_eq_left (show valid x from hx)).symm
  have eg : g =ᵐ[volume] G' := by
    filter_upwards [almost_good ig] with y hy
    exact (ite_eq_left hy).symm
  have eh : h =ᵐ[volume] H' := by
    filter_upwards [almost_good (local_of_bdd hh bh)] with z hz
    exact (ite_eq_left hz).symm
  have eq {u v : Point d → ℝ} (e : u =ᵐ[volume] v) :
      (∫⁻ x, ENNReal.ofReal (u x)) = ∫⁻ x, ENNReal.ofReal (v x) :=
    lintegral_congr_ae (e.fun_comp ENNReal.ofReal)
  rw [eq ef,eq eg,eq eh]
  apply extended (hf.congr ef) (hg.congr eg) (hh.congr eh) ha hb hab
  intro x y
  let z := a • x + b • y
  have hpos : 0 ≤ H' z := by
    unfold H'
    split
    · exact (bh z).1
    · exact (bh z).1.trans (bh z).2
  by_cases hx : valid x
  · rw [show F' x = f x from ite_eq_left hx]
    by_cases hy : good G y
    · rw [show G' y = g y from ite_eq_left hy]
      by_cases hz : good h z
      · change _ ≤ H' z
        rw [show H' z = h z from ite_eq_left hz]
        exact at_good (x := a • x) (u := f x ^ a) hb ig hh bh hx hy hz
      · change _ ≤ H' z
        rw [show H' z = M from ite_eq_right hz]
        exact mean_le ha hb hab (bf x) (bg y)
    · rw [show G' y = 0 from ite_eq_right hy,Real.zero_rpow hb.ne',mul_zero]
      exact hpos
  · rw [show F' x = 0 from ite_eq_right hx,Real.zero_rpow ha.ne',zero_mul]
    exact hpos

private theorem trunc_limit (hf : AEMeasurable f volume) :
    Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (min (f x) (n:ℝ))) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x))) := by
  let F (n : ℕ) (x : Point d) := ENNReal.ofReal (min (f x) (n:ℝ))
  have hm (n : ℕ) : AEMeasurable (F n) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hf.min aemeasurable_const)
  have ht (x : Point d) : Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (f x))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn
    simp only [F,min_eq_left hn]
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine le_trans ?_ (lintegral_liminf_le' (u := atTop) hm)
    exact lintegral_mono fun x => (ht x).liminf_eq.symm.le
  · exact limsup_le_of_le (h := Eventually.of_forall fun n =>
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left (f x) (n:ℝ)))

/-- Essential Prékopa–Leindler. All functions are nonnegative and measurable
up to a null set. All three integrals are allowed to be infinite. -/
theorem essential (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hh : AEMeasurable h volume) (f₀ : ∀ x, 0 ≤ f x) (g₀ : ∀ x, 0 ≤ g x)
    (h₀ : ∀ x, 0 ≤ h x) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (H : ∀ᵐ w : Point d × Point d ∂volume.prod volume,
      f w.1 ^ a * g w.2 ^ b ≤ h (a • w.1 + b • w.2)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ a * (∫⁻ y, ENNReal.ofReal (g y)) ^ b ≤
      ∫⁻ z, ENNReal.ofReal (h z) := by
  by_cases hf₀ : (∫⁻ x, ENNReal.ofReal (f x)) ^ a = 0
  · rw [hf₀,zero_mul]; exact bot_le
  by_cases hg₀ : (∫⁻ x, ENNReal.ofReal (g x)) ^ b = 0
  · rw [hg₀,mul_zero]; exact bot_le
  have Hf := (ENNReal.continuous_rpow_const (y := a)).continuousAt.tendsto.comp (trunc_limit hf)
  have Hg := (ENNReal.continuous_rpow_const (y := b)).continuousAt.tendsto.comp (trunc_limit hg)
  refine le_of_tendsto_of_tendsto'
    (ENNReal.Tendsto.mul Hf (.inl hf₀) Hg (.inl hg₀)) (trunc_limit hh) ?_
  intro n
  have bound {u : Point d → ℝ} (h : ∀ x, 0 ≤ u x) (x : Point d) :
      min (u x) (n:ℝ) ∈ Icc 0 (n:ℝ) :=
    ⟨le_min (h x) (Nat.cast_nonneg _), min_le_right _ _⟩
  refine essential_bounded (hf.min aemeasurable_const) (hg.min aemeasurable_const)
    (hh.min aemeasurable_const) (bound f₀) (bound g₀) (bound h₀) ha hb hab ?_
  filter_upwards [H] with w hw
  refine le_min (le_trans ?_ hw) (mean_le ha hb hab (bound f₀ _) (bound g₀ _))
  exact mul_le_mul (Real.rpow_le_rpow (bound f₀ _).1 (min_le_left _ _) ha.le)
    (Real.rpow_le_rpow (bound g₀ _).1 (min_le_left _ _) hb.le)
    (Real.rpow_nonneg (bound g₀ _).1 _) (Real.rpow_nonneg (f₀ _) _)

end PaperCheck.PL

namespace PaperCheck
open MeasureTheory Unconditional
open scoped ENNReal

/-- The version with integrable functions and a hypothesis for almost
every pair of points. -/
theorem prekopaLeindler_ae {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    {f g h : Point d → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hh : Integrable h volume) (f₀ : ∀ x, 0 ≤ f x) (g₀ : ∀ x, 0 ≤ g x)
    (h₀ : ∀ x, 0 ≤ h x)
    (H : ∀ᵐ w : Point d × Point d ∂volume.prod volume,
      f w.1 ^ (1-θ) * g w.2 ^ θ ≤ h ((1-θ) • w.1 + θ • w.2)) :
    (∫ x, f x) ^ (1-θ) * (∫ y, g y) ^ θ ≤ ∫ z, h z := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h₀)).mp
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg f₀) _),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg f₀) (sub_nonneg.mpr hθ'.le),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg g₀) hθ.le,
    ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ f₀),
    ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ g₀),
    ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ h₀)]
  exact PL.essential hf.aemeasurable hg.aemeasurable hh.aemeasurable f₀ g₀ h₀
    (sub_pos.mpr hθ') hθ (sub_add_cancel _ _) H

end PaperCheck
end

