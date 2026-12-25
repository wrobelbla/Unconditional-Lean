module

public import Unconditional.ColumnProductSpan
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Composition in the multiplier algebra. We first work with bounded
indicator functions, which makes the use of Fubini valid at every point.
The result extends by density and the algebraic closure of kernel symbols. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory
open scoped ENNReal

variable {T : Rep} {d : ℕ} {q : ℝ} {a c : Sym d}
  {Ω Υ : Type} [MeasurableSpace Ω] [MeasurableSpace Υ]
  {μ : Measure Ω} {ν : Measure Υ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {z : Ω → Point d} {w : Υ → Point d} {b : Ω → ℂ} {e : Υ → ℂ}

private theorem kernel_composition (h : KernelAction T) (hq : 1 < q)
    (hz : Measurable z) (hb : Integrable b μ) (ha : Weighted μ z b a)
    (hw : Measurable w) (he : Integrable e ν) (hc : Weighted ν w e c)
    (f : X d q) (g : Point d → ℂ) (hfg : (f : Point d → ℂ) =ᵐ[volume] g)
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    T d q (a*c) f = T d q a (T d q c f) := by
  have hm : Measurable (fun u : Ω × Υ => z u.1 + w u.2) :=
    (hz.comp measurable_fst).add (hw.comp measurable_snd)
  have hc' := h d q hq _ ν w e c hw he hc f g hfg
  have ha' := h d q hq _ μ z b a hz hb ha (T d q c f) _ hc'
  have hmul := h d q hq _ (μ.prod ν) _ _ _ hm (hb.mul_prod he) (weighted_mul ha hc) f g hfg
  apply Lp.ext
  refine hmul.trans (Filter.EventuallyEq.trans ?_ ha'.symm)
  refine ae_of_all _ fun x => ?_
  let k := fun u : Ω × Υ => (b u.1 * e u.2) * g (x - (z u.1 + w u.2))
  have hk : Integrable k (μ.prod ν) := by
    refine ((hb.mul_prod he).norm.mul_const B).mono' ?_ (ae_of_all _ fun u => ?_)
    · exact (hb.mul_prod he).1.mul
        (hg.comp (measurable_const.sub hm)).aestronglyMeasurable
    · dsimp [k]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  dsimp only
  rw [integral_prod k hk]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun v => by simp only [k, sub_add_eq_sub_sub, mul_assoc]

private theorem kernel_composition_all (h : KernelAction T) (hq : 1 < q)
    (hz : Measurable z) (hb : Integrable b μ) (ha : Weighted μ z b a)
    (hw : Measurable w) (he : Integrable e ν) (hc : Weighted ν w e c) :
    ∀ f : X d q, T d q (a*c) f = T d q a (T d q c f) := by
  have hp : lpIndex q ≠ ⊤ := by rw [lpIndex_eq hq.le]; exact ENNReal.ofReal_ne_top
  refine Lp.induction hp (fun f => T d q (a*c) f = T d q a (T d q c f)) ?_ ?_ ?_
  · intro l s hs hμ
    refine kernel_composition h hq hz hb ha hw he hc _ (s.indicator fun _ => l)
      ?_ (measurable_const.indicator hs) (B := ‖l‖) ?_
    · rw [Lp.simpleFunc.coe_indicatorConst]
      exact indicatorConstLp_coeFn
    · intro x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx]
  · intro f g hf hg _ hf' hg'
    rw [map_add, map_add, map_add, hf', hg']
  · exact isClosed_eq (T d q (a*c)).continuous
      ((T d q a).continuous.comp (T d q c).continuous)

theorem fourier_product (h : KernelAction T) : FourierProduct T := by
  intro d q hq m n hm hn f
  have ha := finite_in_kernelSpan hm
  have hc := finite_in_kernelSpan hn
  clear hm hn
  induction ha with
  | kernel μ z b m hz hb hw =>
    induction hc with
    | kernel ν w e n hw' he hn => exact kernel_composition_all h hq hz hb hw hw' he hn f
    | sub _ _ ih ih' =>
      rw [mul_sub, map_sub, map_sub, sub_apply,
        sub_apply, map_sub, ih, ih']
    | smul v _ ih =>
      rw [mul_smul_comm, map_smul, map_smul, smul_apply,
        smul_apply, ContinuousLinearMap.map_smul_of_tower, ih]
  | sub _ _ ih ih' =>
    rw [sub_mul, map_sub, map_sub, sub_apply,
      sub_apply, ih, ih']
  | smul v _ ih =>
    rw [smul_mul_assoc, map_smul, map_smul, smul_apply,
      smul_apply, ih]

end Unconditional.ColumnCalc
