module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/- A transcription of §1 using only Mathlib. The index of the second supremum
   in (1.2) is μ, as indicated by the operator and the preceding definition. -/
noncomputable section
namespace Article
open MeasureTheory Set
open scoped ENNReal Pointwise

abbrev X (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def Sign (ε : X d) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

def CB (G : Set (X d)) : Prop :=
  G.Nonempty ∧ IsCompact G ∧ Convex ℝ G ∧ (interior G).Nonempty ∧
  G = -G ∧ ∀ ε : X d, Sign ε → ∀ x ∈ G, (fun i => ε i * x i) ∈ G

def LM (μ : Measure (X d)) : Prop :=
  μ Set.univ = 1 ∧
  (∀ ε : X d, Sign ε → ∀ A : Set (X d), MeasurableSet A →
     μ ((fun (x : X d) i => ε i * x i) '' A) = μ A) ∧
  (∀ A B : Set (X d), A.Nonempty → IsCompact A → B.Nonempty → IsCompact B →
     ∀ θ ∈ Ioo (0:ℝ) 1, μ ((1 - θ) • A + θ • B) ≥ μ A ^ (1 - θ) * μ B ^ θ)

def maximalG (G : Set (X d)) (f : X d → ℂ) (x : X d) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : 0 < t),
    ‖(∫ y in G, f (x - t • y)) / ((volume G).toReal : ℂ)‖ₑ

def maximalμ (μ : Measure (X d)) (f : X d → ℂ) (x : X d) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : 0 < t), ‖∫ y, f (x - t • y) ∂μ‖ₑ

/-- Operator norm for a positively homogeneous map, tested on the unit ball
    of the Lp quotient. No linearity assumption. An output that is not
    a.e. strongly measurable has infinite eLpNorm in this Mathlib. -/
def opNorm (p : ℝ) (M : (X d → ℂ) → X d → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d)), ⨆ (_ : ‖f‖ ≤ 1),
    eLpNorm (M f) (ENNReal.ofReal p) volume

def bodies (p : ℝ) : ℝ≥0∞ :=
  ⨆ d : ℕ, ⨆ (_ : 0 < d), ⨆ G : Set (X d), ⨆ (_ : CB G), opNorm p (maximalG G)

def laws (p : ℝ) : ℝ≥0∞ :=
  ⨆ d : ℕ, ⨆ (_ : 0 < d), ⨆ μ : Measure (X d), ⨆ (_ : LM μ), opNorm p (maximalμ μ)

def Theorem11 : Prop := ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ bodies p ≤ ENNReal.ofReal C
def Theorem12 : Prop := ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ laws p ≤ ENNReal.ofReal C

end Article
end
