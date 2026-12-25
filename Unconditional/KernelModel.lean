module

public import Unconditional.ColumnFacts
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section

/-! Construction of a symbol map. The graph of multiplier action is a
linear relation. Fourier uniqueness on L¹ and density of simple functions
make it single-valued, so it admits a linear extension to all symbols. -/

noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {q : ℝ}

def phase (x ξ : Point d) := Complex.exp (↑(-2 * Real.pi * dot x ξ) * Complex.I)
def plainFT (f : Point d → ℂ) (ξ : Point d) := ∫ x, phase x ξ * f x

def InjectiveFT : Prop := ∀ {d : ℕ} (f g : Point d → ℂ), Integrable f → Integrable g →
    (∀ ξ, plainFT f ξ = plainFT g ξ) → f =ᵐ[volume] g

private theorem phase_cont (ξ : Point d) : Continuous (fun x => phase x ξ) := by
  unfold phase dot
  fun_prop

private theorem phase_norm (x ξ : Point d) : ‖phase x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_int (ξ : Point d) {f : Point d → ℂ} (hf : Integrable f) :
    Integrable (fun x => phase x ξ * f x) :=
  hf.bdd_mul (c := 1) (phase_cont ξ).aestronglyMeasurable (ae_of_all _ fun x => (phase_norm x ξ).le)

private theorem ft_congr {f g : Point d → ℂ} (h : f =ᵐ[volume] g) (ξ : Point d) :
    plainFT f ξ = plainFT g ξ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

def Graph (m : Sym d) (U : End d q) : Prop :=
  ∀ f : X d q, Integrable (f : Point d → ℂ) →
    Integrable (U f : Point d → ℂ) ∧ ∀ ξ, plainFT (U f) ξ = m ξ * plainFT f ξ

variable {m n : Sym d} {U W : End d q}

theorem Graph.add (h : Graph m U) (h' : Graph n W) : Graph (m+n) (U+W) := by
  intro f hf
  obtain ⟨hi,he⟩ := h f hf
  obtain ⟨hi',he'⟩ := h' f hf
  rw [add_apply]
  refine ⟨(hi.add hi').congr (Lp.coeFn_add _ _).symm,?_⟩
  intro ξ
  rw [ft_congr (Lp.coeFn_add _ _) ξ, Pi.add_apply, add_mul, ← he, ← he']
  simp only [plainFT,Pi.add_apply,mul_add,integral_add (phase_int ξ hi) (phase_int ξ hi')]

theorem Graph.smul (c : ℝ) (h : Graph m U) : Graph (c • m) (c • U) := by
  intro f hf
  obtain ⟨hi,he⟩ := h f hf
  rw [smul_apply]
  refine ⟨(hi.smul c).congr (Lp.coeFn_smul _ _).symm,?_⟩
  intro ξ
  rw [ft_congr (Lp.coeFn_smul _ _) ξ, Pi.smul_apply, smul_mul_assoc, ← he]
  simp only [plainFT,Pi.smul_apply,mul_smul_comm,integral_smul]

theorem Graph.unique (hi : InjectiveFT) (hq : 1 < q) (h : Graph m U) (h' : Graph m W) :
    U = W := by
  have ht : lpIndex q ≠ ⊤ := by rw [lpIndex_eq hq.le]; exact ENNReal.ofReal_ne_top
  ext1 f
  refine Lp.induction ht (fun f => U f = W f) ?_ ?_ (isClosed_eq U.continuous W.continuous) f
  · intro l s hs hμ
    let a : X d q := Lp.simpleFunc.indicatorConst (lpIndex q) hs hμ.ne l
    have ha : Integrable (a : Point d → ℂ) := by
      have e : (a : Point d → ℂ) =ᵐ[volume] s.indicator (fun _ => l) := by
        unfold a
        rw [Lp.simpleFunc.coe_indicatorConst]
        exact indicatorConstLp_coeFn
      exact ((integrable_indicator_iff hs).mpr ((integrableOn_const_iff (by finiteness)).mpr (Or.inr hμ))).congr e.symm
    exact Lp.ext (hi (U a) (W a) (h a ha).1 (h' a ha).1
      fun ξ => (h a ha).2 ξ |>.trans ((h' a ha).2 ξ).symm)
  · intro f g hf hg _ h₁ h₂
    rw [map_add,map_add,h₁,h₂]

private def domain (d : ℕ) (q : ℝ) : Submodule ℝ (Sym d) where
  carrier := {m | ∃ U : End d q, Graph m U}
  zero_mem' := by
    refine ⟨0,?_⟩
    intro f _
    rw [zero_apply]
    have h := Lp.coeFn_zero ℂ (lpIndex q) (volume : Measure (Point d))
    refine ⟨(integrable_zero _ _ _).congr h.symm,fun ξ => ?_⟩
    rw [ft_congr h ξ]
    simp [plainFT]
  add_mem' := by
    rintro a b ⟨U,hU⟩ ⟨V,hV⟩
    exact ⟨_,hU.add hV⟩
  smul_mem' := by
    rintro c a ⟨U,hU⟩
    exact ⟨_,hU.smul c⟩

theorem graph_rep (hi : InjectiveFT) :
    ∃ T : Rep, ∀ {d : ℕ} {q : ℝ}, 1 < q → ∀ {m : Sym d} {U : End d q}, Graph m U → T d q m = U := by
  have ex (d : ℕ) (q : ℝ) : ∃ T : Sym d →ₗ[ℝ] End d q,
      1 < q → ∀ {m : Sym d} {U : End d q}, Graph m U → T m = U := by
    by_cases hq : 1 < q
    · have h (m : domain d q) : ∃ U : End d q, Graph m.val U := m.property
      choose t ht using h
      let L : domain d q →ₗ[ℝ] End d q :=
        { toFun := t
          map_add' := fun a b => (ht _).unique hi hq ((ht a).add (ht b))
          map_smul' := fun c a => (ht _).unique hi hq ((ht a).smul c) }
      obtain ⟨T,hT⟩ := L.exists_extend
      refine ⟨T,fun _ m U hU => ?_⟩
      let a : domain d q := ⟨m,U,hU⟩
      have he : T m = t a := DFunLike.congr_fun hT a
      exact he.trans ((ht a).unique hi hq hU)
    · exact ⟨0,fun h => (hq h).elim⟩
  choose T hT using ex
  exact ⟨T,fun {_ _} hq => hT _ _ hq⟩



/-- Identification of a weighted convolution on L¹ by Fubini. -/
theorem graph_of_kernel {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z : Ω → Point d} {b : Ω → ℂ}
    (hz : Measurable z) (hb : Integrable b μ) (hw : Weighted μ z b m)
    (hu : ∀ (f : X d q) (g : Point d → ℂ), (f : Point d → ℂ) =ᵐ[volume] g →
      (U f : Point d → ℂ) =ᵐ[volume] fun x => ∫ y, b y * g (x - z y) ∂μ) :
    Graph m U := by
  intro f hf
  let F (a : Point d × Ω) := b a.2 * f (a.1 - z a.2)
  have hi : Integrable F (volume.prod μ) := by
    have hm : AEStronglyMeasurable F (volume.prod μ) :=
      hb.1.comp_snd.mul (((Lp.stronglyMeasurable f).measurable.comp
        (measurable_fst.sub (hz.comp measurable_snd))).aestronglyMeasurable)
    refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ (fun y => ?_), ?_⟩
    · have h := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf
        ).comp_measurePreserving (measurePreserving_add_right volume (-(z y))))
      simpa only [Function.comp_def, sub_eq_add_neg, F] using h.const_mul (b y)
    · have h (y : Ω) : (∫ x, ‖F (x,y)‖) = ‖b y‖ * ∫ x, ‖f x‖ := by
        simp only [F, norm_mul, integral_const_mul, sub_eq_add_neg]
        rw [integral_add_right_eq_self (fun x => ‖f x‖)]
      simp_rw [h]
      exact hb.norm.mul_const _
  have hfg := hu f f EventuallyEq.rfl
  refine ⟨hi.integral_prod_left.congr hfg.symm, ?_⟩
  intro ξ
  have hj : Integrable (fun a : Point d × Ω => phase a.1 ξ * F a) (volume.prod μ) :=
    hi.bdd_mul (c := 1) (phase_cont ξ).aestronglyMeasurable.comp_fst
      (ae_of_all _ fun x => (phase_norm x.1 ξ).le)
  rw [ft_congr hfg, plainFT, ← hw ξ, ← integral_mul_const]
  change (∫ x, phase x ξ * ∫ y, F (x,y) ∂μ) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hj]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_add_right_eq_self (fun x => phase x ξ * F (x,y)) (z y), plainFT,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have ha : dot (x + z y) ξ = dot x ξ + dot (z y) ξ := by
    simp [dot, add_mul, Finset.sum_add_distrib]
  simp only [F, add_sub_cancel_right, phase, ha, mul_add, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  ring

end Unconditional.ColumnCalc
