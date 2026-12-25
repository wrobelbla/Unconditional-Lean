module

public import Unconditional.Plancherel
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-!
# Density and the operator norm bound in Lemma 4.1

An `L²` function orthogonal to the Schwartz class is zero as a distribution,
hence zero almost everywhere. This proves the density needed to pass from
test functions to the operator norm.
-/

noncomputable section
namespace Unconditional
open Real MeasureTheory
open scoped FourierTransform ComplexConjugate ComplexInnerProductSpace SchwartzMap ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private def asSchwartz (g : V → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    𝓢(V, ℂ) where
  toFun := g
  smooth' := hg
  decay' := by
    intro k n
    have hder : Continuous (iteratedFDeriv ℝ n g) :=
      hg.continuous_iteratedFDeriv (mod_cast le_top)
    have hcomp : HasCompactSupport (iteratedFDeriv ℝ n g) := hc.iteratedFDeriv n
    have h : HasCompactSupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      HasCompactSupport.mul_left (f := fun x => ‖x‖ ^ k) hcomp.norm
    obtain ⟨C, hC⟩ := ((continuous_norm.pow k).mul hder.norm).bounded_above_of_compact_support h
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

/-- Density of Schwartz functions in complex `L²` for Lebesgue measure. -/
theorem schwartz_dense_two :
    DenseRange (fun f : 𝓢(V, ℂ) => f.toLp 2 volume) := by
  let U := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure V)
  let K := LinearMap.range U.toLinearMap
  have ho : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 volume).symm
    have hfi : LocallyIntegrable f volume := (Lp.memLp f).locallyIntegrable (by norm_num)
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hfi ?_
    intro φ hφ hc
    have hs : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    have hs' : HasCompactSupport (fun x => (φ x : ℂ)) := hc.comp_left Complex.ofReal_zero
    let g := asSchwartz _ hs hs'
    have hgK : g.toLp 2 volume ∈ K := ⟨g, rfl⟩
    have hzero := (K.mem_orthogonal f).mp hf _ hgK
    rw [L2.inner_def] at hzero
    refine Eq.trans (integral_congr_ae ?_) hzero
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    rw [hx, RCLike.inner_apply']
    change φ x • f x = conj (φ x : ℂ) * f x
    rw [Complex.conj_ofReal, Complex.real_smul]
  have htop : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ho, Submodule.bot_orthogonal_eq_top]
  intro f
  change f ∈ K.topologicalClosure
  rw [htop]
  exact Submodule.mem_top

/-- A bound on a dense class suffices for a bounded operator on `L²`. -/
theorem opNorm_le_of_schwartz
    (T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ f : 𝓢(V, ℂ), ‖T (f.toLp 2 volume)‖ ≤ K * ‖f.toLp 2 volume‖) :
    ‖T‖ ≤ K := by
  apply T.opNorm_le_bound hK
  intro f
  exact (schwartz_dense_two (V := V)).induction_on f
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) hT

abbrev Space2 (d : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The `L²` operator norm of the first part of the splitting. The hypotheses
give the exponential estimate of Section 3 and identify the bounded operator
on Schwartz functions by its Fourier action. -/
theorem first_operator_norm {d : ℕ} (G : Body d) (N : ℕ) {R u C c : ℝ}
    (hR : 0 < R) (hu : 0 ≤ u) (hNu : (N : ℝ) * u ≤ 1) (hC : 0 ≤ C) (hc : 0 < c)
    (hdec : ∀ ξ, ‖multiplier G ξ‖ ≤ C * exp (-c * ∑ i, min 1 (ξ i ^ 2)))
    (T : Space2 d →L[ℂ] Space2 d)
    (hT : ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
      Continuous g ∧ Integrable g ∧ (T (f.toLp 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ)
        =ᵐ[volume] g ∧ (∀ᵐ ξ, 𝓕 g ξ = firstSymbol G N R u (fun i => ξ i) * 𝓕 f ξ)) :
    ‖T‖ ≤ (C * (N.factorial : ℝ) * (π / c) ^ N) * R * u ^ N := by
  apply opNorm_le_of_schwartz T (by positivity)
  intro f
  obtain ⟨g, h, hg, heq, hid⟩ := hT f
  have hbound := first_operator_l2 G N hR hu hNu hC hc hdec f g h hg hid
  rw [Lp.norm_def, eLpNorm_congr_ae heq, SchwartzMap.norm_toLp]
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (f.eLpNorm_lt_top 2 volume).ne) hbound
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'

end Unconditional
