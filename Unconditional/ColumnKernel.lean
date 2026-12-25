module

public import Unconditional.ColumnFacts
public import Unconditional.LambdaKernel

@[expose] public section

/-! Transporting physical-space bounds to Fourier columns. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

variable {T : Rep} {d : ℕ} {q A : ℝ}

theorem finite_other (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t) (j : Fin d) :
    FiniteSymbol (other s t j) := by
  obtain ⟨μ,hμ,_,h⟩ := smoothOther_probability (s.erase j) ht
  exact .kernel μ id (fun _ => 1) _ measurable_id (integrable_const _) (fun ξ => by
    simpa only [one_mul, id_eq, other] using h ξ)

theorem other_action (h : KernelAction T) (hq : 1 < q) (s : Finset (Fin d))
    {t : ℝ} (ht : 0 < t) (j : Fin d) (f : X d q) (g : Point d → ℂ)
    (hg : (f : Point d → ℂ) =ᵐ[volume] g) :
    (T d q (other s t j) f : Point d → ℂ) =ᵐ[volume] smoothOther (s.erase j) t g := by
  obtain ⟨μ,hμ,he,h'⟩ := smoothOther_probability (s.erase j) ht
  have hh : Weighted μ id (fun _ => 1) (other s t j) := by
    intro ξ
    simpa only [id_eq, one_mul, other] using h' ξ
  refine (h d q hq _ μ id _ _ measurable_id (integrable_const _) hh f g hg).trans ?_
  exact Filter.Eventually.of_forall fun x => by simp only [one_mul,id_eq,he g x]

theorem other_diag (h : KernelAction T) (hq : 1 < q) (s : Finset (Fin d))
    {t : ℝ} (ht : 0 < t) (ha : 0 ≤ A)
    (hl : colBound s q A (fun f j => smoothOther (s.erase j) t (f j))) :
    Diag T q s (other s t) A :=
  diag_from_columns hq.le ha hl fun _ _ he j => other_action h hq s ht j.val _ _ (he j)

def core (G : Body d) (R : ℝ) : Sym d := fun ξ =>
  (Real.exp (-Real.pi * (∑ k, ξ k ^ 2) / R^2) : ℂ) * multiplier G ξ

def baseShift (ω : Point d × Point d) := ω.1 + ω.2
def baseWeight (R : ℝ) (j : Fin d) (ω : Point d × Point d) :=
  conj (coeffProd (fun _ _ => 1) (score R) j ω)

theorem base_meas : Measurable (baseShift (d := d)) := measurable_fst.add measurable_snd

def GradientFormula (G : Body d) (R : ℝ) : Prop :=
  ∀ j : Fin d, Integrable (baseWeight R j) (G.uniform.prod (scoreMeasure d R)) ∧
    Weighted (G.uniform.prod (scoreMeasure d R)) baseShift (baseWeight R j) (grad (core G R) j)

theorem finite_grad {G : Body d} {R : ℝ} (hg : GradientFormula G R) (j : Fin d) :
    FiniteSymbol (grad (core G R) j) :=
  .kernel _ _ _ _ base_meas (hg j).1 (hg j).2

theorem boundary_diag (h : FourierFacts T) (hq : 1 < q) (s : Finset (Fin d))
    {G : Body d} {R t : ℝ} (ht : 0 < t) (ha : 0 ≤ A) (hg : GradientFormula G R)
    (hb : colBound s q A (fullColumn s G R t)) :
    Diag T q s (other s t * grad (core G R)) A := by
  apply diag_from_columns hq.le ha hb
  intro f g he j
  rw [Pi.mul_apply, h.product hq (finite_other s ht j.val) (finite_grad hg j.val)]
  apply other_action h.action hq s ht j.val _ (derivativeColumn G R (fun _ _ => 1) (f j.val) j.val)
  exact h.action d q hq _ _ _ _ _ base_meas (hg j.val).1 (hg j.val).2 _ _ (he j)

theorem convolution_contraction (h : KernelAction T) (hq : 1 < q)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : Ω → Point d} (hz : Measurable z) {m : Sym d} (hm : Weighted μ z (fun _ => 1) m)
    (f : X d q) : ‖T d q m f‖ ≤ ‖f‖ := by
  have e := h d q hq _ μ z _ _ hz (integrable_const _) hm f f Filter.EventuallyEq.rfl
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
  conv_lhs => arg 2; rw [lpIndex_eq hq.le]
  conv_rhs => arg 2; rw [lpIndex_eq hq.le]
  let g (x : Point d) := ‖T d q m f x‖ₑ
  let F (x : Point d) (y : Ω) := ‖f (x - z y)‖ₑ
  have hF : Measurable (Function.uncurry F) :=
    ((Lp.stronglyMeasurable f).measurable.comp (measurable_fst.sub (hz.comp measurable_snd))).eNorm
  have hg : ∀ᵐ x ∂volume, g x ≤ ∫⁻ y, F x y ∂μ := by
    filter_upwards [e] with x hx
    unfold g
    simp only [hx, one_mul]
    exact eNorm_integral_le_lintegral_eNorm _
  have hb (y : Ω) : eLpNorm (fun x => F x y) (ENNReal.ofReal q) volume ≤
      eLpNorm f (ENNReal.ofReal q) volume := by
    rw [← eLpNorm_comp_measurePreserving (p := ENNReal.ofReal q) (Lp.memLp f).aestronglyMeasurable
      (measurePreserving_add_right (volume : Measure (Point d)) (-(z y)))]
    refine eLpNorm_mono_eNorm ?_ (fun x => by simp [F,sub_eq_add_neg])
    exact (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine le_trans ?_ (mixture_bound hq.le g F _
    (Lp.stronglyMeasurable (T d q m f)).measurable.eNorm.aestronglyMeasurable hF hg (ae_of_all _ hb))
  exact eLpNorm_mono_eNorm (Lp.memLp (T d q m f)).aestronglyMeasurable fun x => by simp [g]

end Unconditional.ColumnCalc
