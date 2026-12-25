module

public import Unconditional.DensityContinuity
public import Unconditional.LayerMeasurable
public import Unconditional.SliceMeasurable
public import Unconditional.UniformLaw

@[expose] public section

/-! Equivalence of the two main assertions, conditional on geometric
classification theorems. Neither condition mentions a maximal operator. -/
noncomputable section
namespace Unconditional
open MeasureTheory

/-- The part of Borell's theorem and unconditional support classification
needed for the reduction. Taking k=d and a zero-dimensional complementary
factor covers the full-dimensional case. -/
def BorellRepresentation : Prop :=
  ∀ d : ℕ, 0 < d → ∀ L : Law d, L.μ = Measure.dirac 0 ∨
    ∃ (k : ℕ) (_ : 0 < k) (_ : k ≤ d) (ρ : Point k → ℝ) (M : ℝ) (G : ℝ → Body k),
      IsProbabilityMeasure (densityLaw ρ) ∧ Measurable ρ ∧
      (∀ y, ρ y ∈ Set.Icc (0 : ℝ) M) ∧
      (∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y}) ∧
      ∃ D : Slice d k L.μ (densityLaw ρ), MeasurableEmbedding D.join

theorem law_of_body (hrep : BorellRepresentation) (h : BodyTheorem) : LawTheorem := by
  intro p hp
  obtain ⟨C, hC, hbody⟩ := h p hp
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro d hd L
  rcases hrep d hd L with he | ⟨k, hk, _, ρ, M, G, hprob, hm, hr, hG, D, hj⟩
  · rw [he]
    exact strongBound_dirac d p _ (le_max_right _ _)
  let : IsProbabilityMeasure (densityLaw ρ) := hprob
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hν := strongBound_densityLaw hm hr G hG hp (hbody k hk)
  have hc : ∀ f : Point k → ℂ, MemLp f (ENNReal.ofReal p) volume →
      ∀ x t, 0 < t → ContinuousAt (fun r => avg (densityLaw ρ) f r x) t :=
    fun _ hf x _ ht => density_continuousAt hm hr G hG hp hf x ht
  have hl := strongBound_of_slice D hp0 hC hν (D.measurable_maximal hj hp0 hc)
  intro f hf
  obtain ⟨h₁, h₂⟩ := hl f hf
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_max_left C 1)) bot_le)⟩

theorem main_equivalence (hBM : BrunnMinkowski) (hrep : BorellRepresentation) :
    BodyTheorem ↔ LawTheorem :=
  ⟨law_of_body hrep, body_of_law hBM⟩

end Unconditional
