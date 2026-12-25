module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The two statements of §1. Coordinates are functions on Fin d. The standard
volume on this space is product Lebesgue measure. No norm on the coordinate
space is used to stand for Euclidean length. All suprema take values in ℝ≥0∞. -/

noncomputable section
namespace Unconditional
open MeasureTheory
open scoped ENNReal

abbrev Point (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def reflect (ε : Fin d → Bool) (x : Point d) : Point d :=
  fun i => if ε i then -x i else x i

@[simp] theorem reflect_twice (ε : Fin d → Bool) (x : Point d) :
    reflect ε (reflect ε x) = x := by
  funext i
  cases h : ε i <;> simp [reflect, h]

structure Body (d : ℕ) where
  carrier : Set (Point d)
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  interior_nonempty : (interior carrier).Nonempty
  signs : ∀ ε x, x ∈ carrier → reflect ε x ∈ carrier

theorem Body.neg_mem (G : Body d) {x : Point d} (hx : x ∈ G.carrier) :
    -x ∈ G.carrier := by
  exact G.signs (fun _ => true) x hx

theorem Body.zero_mem (G : Body d) : (0 : Point d) ∈ G.carrier := by
  obtain ⟨x, hx⟩ := G.interior_nonempty
  have h := interior_subset hx
  simpa [midpoint_eq_smul_add] using G.convex.midpoint_mem h (G.neg_mem h)

theorem Body.volume_pos (G : Body d) : 0 < volume G.carrier :=
  (isOpen_interior.measure_pos volume G.interior_nonempty).trans_le
    (measure_mono interior_subset)

def Body.uniform (G : Body d) : Measure (Point d) :=
  (volume G.carrier)⁻¹ • (volume.restrict G.carrier)

instance Body.uniform_probability (G : Body d) : IsProbabilityMeasure G.uniform where
  measure_univ := by
    simp only [Body.uniform, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel G.volume_pos.ne' G.compact.measure_lt_top.ne

/-- The measure formulation allows for support in a proper subspace. -/
structure Law (d : ℕ) where
  μ : Measure (Point d)
  probability : IsProbabilityMeasure μ
  signs : ∀ (ε : Fin d → Bool) (A : Set (Point d)), MeasurableSet A →
    μ (reflect ε '' A) = μ A
  logConcave : ∀ (A B : Set (Point d)), IsCompact A → A.Nonempty →
    IsCompact B → B.Nonempty → ∀ θ : ℝ, 0 < θ → θ < 1 →
      μ A ^ (1 - θ) * μ B ^ θ ≤
      μ {z | ∃ x ∈ A, ∃ y ∈ B, z = (1 - θ) • x + θ • y}

attribute [instance] Law.probability

def avg (μ : Measure (Point d)) (f : Point d → ℂ) (t : ℝ) (x : Point d) : ℂ :=
  ∫ y, f (x - t • y) ∂μ

theorem avg_uniform (G : Body d) (f : Point d → ℂ) (t : ℝ) (x : Point d) :
    avg G.uniform f t x =
    (volume G.carrier).toReal⁻¹ • ∫ y in G.carrier, f (x - t • y) := by
  rw [avg, Body.uniform, integral_smul_measure, ENNReal.toReal_inv]

def maximal (μ : Measure (Point d)) (f : Point d → ℂ) (x : Point d) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : 0 < t), ‖avg μ f t x‖ₑ

theorem avg_le_maximal (μ : Measure (Point d)) (f : Point d → ℂ)
    {t : ℝ} (ht : 0 < t) (x : Point d) : ‖avg μ f t x‖ₑ ≤ maximal μ f x :=
  le_iSup_of_le t (le_iSup_of_le ht le_rfl)

def StrongBound (p C : ℝ) (μ : Measure (Point d)) : Prop :=
  ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
    AEStronglyMeasurable (maximal μ f) volume ∧
    eLpNorm (maximal μ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- Theorem 1.1 as a proposition, with the dimension quantified after C. -/
def BodyTheorem : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d →
    ∀ G : Body d, StrongBound p C G.uniform

/-- Theorem 1.2 as a proposition. -/
def LawTheorem : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d →
    ∀ ν : Law d, StrongBound p C ν.μ

def dot (x ξ : Point d) : ℝ := ∑ i, x i * ξ i

def Isotropic (G : Body d) : Prop :=
  volume G.carrier = 1 ∧ ∃ L : ℝ, 0 < L ∧ ∀ ξ : Point d,
    (∫ x in G.carrier, (dot x ξ) ^ 2) = L ^ 2 * ∑ i, (ξ i) ^ 2

def multiplier (G : Body d) (ξ : Point d) : ℂ :=
  ∫ x in G.carrier, Complex.exp (↑(-2 * Real.pi * dot x ξ) * Complex.I)

end Unconditional
