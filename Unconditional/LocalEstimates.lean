module

public import Unconditional.Conclusion
public import Unconditional.ScaleWindow
public import Unconditional.SupportUpper

@[expose] public section

/-!
# Local maximal estimates for symmetric bodies

The four classical statements below have no hypothesis of invariance
under coordinate reflections. They are specialized to normalized symmetric
convex bodies and the Gaussian from the paper. We follow the local argument
of Deleaval–Guédon–Maurey, §8.1. All four statements are hypotheses.
-/
noncomputable section
namespace Unconditional.Reduction
open MeasureTheory Filter
open scoped ENNReal FourierTransform SchwartzMap Topology

variable {d : ℕ}

def Symmetric (a b : ℝ) (μ : Measure (Point d)) : Prop :=
  ∃ K : Set (Point d), IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    (∀ x ∈ K, -x ∈ K) ∧ volume K = 1 ∧ μ = volume.restrict K ∧
    ∃ σ : ℝ, a ≤ σ ∧ σ ≤ b ∧ ScalarCovariance μ σ

abbrev Family (d : ℕ) := (Point d → ℂ) → ℝ → Point d → ℂ

def cut (T : Family d) : Family d :=
  fun f t x => if 1 ≤ t ∧ t ≤ 2 then T f t x else 0

def regularized (μ : Measure (Point d)) (j : ℕ) : Family d :=
  fun f t x => ∫ y, avg μ f t (x - (t / (2:ℝ)^j) • y) ∂(scoreMeasure d 1)

def bound (T : Family d) (p K : ℝ) : Prop :=
  ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume → ∀ S : Finset ℚ,
    ∃ g : Point d → ℝ, AEStronglyMeasurable g volume ∧
      eLpNorm g (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume ∧
      ∀ᵐ x ∂volume, ∀ r : Radii S, ‖T f (r.val : ℝ) x‖ ≤ g x

def onWindow (μ : Measure (Point d)) (p K : ℝ) : Prop :=
  ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume → ∀ S : Finset ℚ,
    eLpNorm (fun x => ⨆ r : Radii S, ‖cut (avg μ) f (r.val : ℝ) x‖ₑ)
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume

def firstOrder (μ : Measure (Point d)) (j : ℕ) (ξ : Point d) : ℂ :=
  ((Real.sqrt (∑ k, ξ k ^ 2) *
    Real.exp (-Real.pi * (∑ k, ξ k ^ 2) / ((2:ℝ)^j)^2) : ℝ) : ℂ) *
    ∫ x, Complex.exp (↑(-2 * Real.pi * dot x ξ) * Complex.I) ∂μ

/-- DGM (6.18) for the law of x + 2⁻ʲ y, with the principal complex power. -/
def fractional (μ : Measure (Point d)) (j : ℕ) (α : ℝ) (ξ : Point d) : ℂ :=
  ∫ x, ∫ y : Point d, (let w := ↑(2 * Real.pi * dot (x + ((2:ℝ)^j)⁻¹ • y) ξ) * Complex.I; w ^ (α : ℂ) * Complex.exp (-w)) ∂(scoreMeasure d 1) ∂μ

def testBound (m : Point d → ℂ) (p K : ℝ) : Prop :=
  ∀ f : 𝓢(Euclid d, ℂ), eLpNorm (𝓕⁻ (fun ξ : Euclid d =>
    m (fun j => ξ j) * 𝓕 (f : Euclid d → ℂ) ξ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume

/-- A weakened uniform consequence of DGM 5.13 and 7.12. We allow a
linear dependence in place of the sublinear interpolation power. -/
def Muller : Prop :=
  ∀ a b r q α : ℝ, 0 < a → 0 < b → 1 < r → r < q → q < 2 → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ μ : Measure (Point d), Symmetric a b μ →
      ∀ (j : ℕ) (U : MultiplierOp d (lpIndex r)), HasSymbol U (firstOrder μ j) →
        testBound (fractional μ j α) q (C * (1 + ‖U‖))

/-- Carbery, DGM Proposition 6.14(2), with the probability-kernel term
absorbed in the constant. Only finite radii from [1,2] occur here. -/
def CarberyLocal : Prop :=
  ∀ a b q α : ℝ, 0 < a → 0 < b → 1 < q → q < 2 → 1/q < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ μ : Measure (Point d), Symmetric a b μ →
      ∀ (j : ℕ) (M : ℝ), 0 < M → testBound (fractional μ j α) q M →
        bound (cut (regularized μ j)) q (C * (1 + M))

/-- Bourgain's L² estimate, with the unit scale included. -/
def AlmostOrthogonality : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ C : ℝ, 0 < C ∧
    ∀ d : ℕ, 0 < d → ∀ μ : Measure (Point d), Symmetric a b μ →
      ∀ j : ℕ, bound (cut (fun f t x => increment (fun n => regularized μ n f t x) j))
        2 (C * ((2:ℝ) ^ (-(1:ℝ)/2)) ^ j)

/-- Local-to-global consequence of DGM Proposition 6.6 and the standard
Poisson estimates, for symmetric bodies with controlled isotropic scale. -/
def LocalToGlobal : Prop :=
  ∀ a b u p A : ℝ, 0 < a → 0 < b → 1 < u → u < p → p < 2 → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ μ : Measure (Point d), Symmetric a b μ →
      onWindow μ u A → StrongBound p C μ

structure ClassicalEstimates : Prop where
  muller : Muller
  carbery : CarberyLocal
  almost : AlmostOrthogonality
  globalize : LocalToGlobal

theorem normalized (hg : GeometricTheorems) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i : Index, Symmetric a b i.G.uniform := by
  obtain ⟨a,ha,hl⟩ := hg.isotropic
  obtain ⟨b,hb,hu⟩ := upper_of_tails hg.tail
  refine ⟨a,b,ha,hb,?_⟩
  intro i
  obtain ⟨hv,σ,hσ,hc⟩ := i.iso
  have he : i.G.uniform = volume.restrict i.G.carrier := by
    rw [Body.uniform, hv, inv_one, one_smul]
  refine ⟨i.G.carrier,i.G.compact,i.G.convex,i.G.interior_nonempty,fun _ => i.G.neg_mem,
    hv,he,σ,hl i.d i.hd i.G hv σ hσ hc,hu i.d i.hd i.G hv σ hσ hc,?_⟩
  rw [he]
  exact hc

def Symbols (F : Operators) : Prop :=
  ∀ r : ℝ, 1 < r → r < 2 → ∀ (i : Index) (R v : ℝ), 1 ≤ R → 0 ≤ v → v ≤ 1 →
    HasSymbol (F r i R v) (smoothedSymbol i R v)

def Growth (F : Operators) : Prop := ∀ p : ℝ, 1 < p → p < 2 → Subpower F p

theorem smoothed {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Index, Symmetric a b i.G.uniform)
    (h : ClassicalEstimates) {F : Operators} (hs : Symbols F) (hg : Growth F)
    (q : ℝ) (hq : 1 < q) (hq' : q < 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Index) (j : ℕ),
      ScaleBound i (cut (heatScale i j)) q (B * ((2:ℝ)^ε)^j) := by
  obtain ⟨r,_,hr,hrq,_⟩ := interpolation_parameters hq hq'
  have hr' := hrq.trans hq'
  have hq₀ := zero_lt_one.trans hq
  obtain ⟨α,hα,hα'⟩ := exists_between ((div_lt_one hq₀).mpr hq)
  obtain ⟨C,hC,hM⟩ := h.muller a b r q α ha hb hr hrq hq'
    (lt_trans (by positivity) hα) hα'
  obtain ⟨K,hK,hL⟩ := h.carbery a b q α ha hb hq hq' hα hα'
  obtain ⟨D,hD,hU⟩ := hg r hr hr' ε hε
  refine ⟨K * (1+C*(1+D)), by positivity, ?_⟩
  intro i j
  have hR : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  let U := F r i (2^j) 0
  have hsym : HasSymbol U (firstOrder i.G.uniform j) := by
    have e : firstOrder i.G.uniform j = smoothedSymbol i (2^j) 0 := by
      funext ξ
      rw [symbol_at_zero, firstOrder, Body.uniform, i.iso.1, inv_one, one_smul]
      rfl
    rw [e]
    exact hs r hr hr' i _ 0 hR le_rfl zero_le_one
  have hm := hM i.d i.hd _ (hn i) j U hsym
  have hl := hL i.d i.hd _ (hn i) j _ (by positivity) hm
  have hd : ‖U‖ ≤ D * ((2:ℝ)^ε)^j := by
    have h₁ := hU i _ hR
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h₁
    exact h₁
  have ht : 1 ≤ ((2:ℝ)^ε)^j := one_le_pow₀ (Real.one_le_rpow (by norm_num) hε.le)
  have he : K * (1+C*(1+‖U‖)) ≤ K * (1+C*(1+D)) * ((2:ℝ)^ε)^j := by
    rw [mul_assoc K]
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add ht hd) hC.le]
  intro f hf S
  obtain ⟨g,hm',ng,dg⟩ := hl f hf S
  exact ⟨g,hm',ng.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal he) bot_le),dg⟩

end Unconditional.Reduction
