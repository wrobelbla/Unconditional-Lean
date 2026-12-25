module

public import Unconditional.Decay
public import Unconditional.Plancherel
public import Unconditional.Assembly
public import Unconditional.Interpolation

@[expose] public section

/-! The operator part of §§4 and 6. This module specifies the analytic facts
still needed. In particular no bounded operator is postulated as an axiom.
The index of the operator family includes *all* isotropic bodies. -/

noncomputable section
namespace Unconditional
open MeasureTheory Finset
open scoped ENNReal FourierTransform SchwartzMap

structure Index where
  d : ℕ
  hd : 0 < d
  G : Body d
  iso : Isotropic G

abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Clamping below one gives a normed space also at unused parameters. -/
def lpIndex (p : ℝ) : ℝ≥0∞ := max 1 (ENNReal.ofReal p)
instance lpIndex_fact (p : ℝ) : Fact (1 ≤ lpIndex p) := ⟨le_max_left _ _⟩

theorem lpIndex_eq {p : ℝ} (hp : 1 ≤ p) : lpIndex p = ENNReal.ofReal p :=
  max_eq_right (ENNReal.one_le_ofReal.mpr hp)

abbrev LP (p : ℝ) (i : Index) := Lp ℂ (lpIndex p) (volume : Measure (Euclid i.d))
abbrev Op (p : ℝ) (i : Index) := LP p i →L[ℂ] LP p i
abbrev HilbertLp (i : Index) := Lp ℂ 2 (volume : Measure (Euclid i.d))
abbrev HilbertOp (i : Index) := HilbertLp i →L[ℂ] HilbertLp i

/-- F p i R v is the proposed realization of T_R P_v. -/
abbrev Operators := ∀ (p : ℝ) (i : Index), ℝ → ℝ → Op p i

def smoothedSymbol (i : Index) (R v : ℝ) (ξ : Point i.d) : ℂ :=
  ((Real.sqrt (∑ j, ξ j ^ 2) * Real.exp (-Real.pi * (∑ j, ξ j ^ 2) / R ^ 2) : ℝ) : ℂ)
    * multiplier i.G ξ * (splitSymbol univ (heatGap ξ) v : ℂ)

theorem symbol_at_zero (i : Index) (R : ℝ) (ξ : Point i.d) :
    smoothedSymbol i R 0 ξ =
      ((Real.sqrt (∑ j, ξ j ^ 2) * Real.exp (-Real.pi * (∑ j, ξ j ^ 2) / R ^ 2) : ℝ) : ℂ)
        * multiplier i.G ξ := by
  simp [smoothedSymbol, splitSymbol]

def Realizes (F : Operators) : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∀ (i : Index) (R v : ℝ), 1 ≤ R → 0 ≤ v → v ≤ 1 →
    ∀ f : 𝓢(Euclid i.d, ℂ), ∃ g : Euclid i.d → ℂ, Continuous g ∧ Integrable g ∧
      (F p i R v (f.toLp (lpIndex p) volume) : Euclid i.d → ℂ) =ᵐ[volume] g ∧
        ∀ᵐ ξ, 𝓕 g ξ = smoothedSymbol i R v (fun j => ξ j) * 𝓕 f ξ

def firstOp (F : Operators) (p : ℝ) (i : Index) (N : ℕ) (R u : ℝ) : Op p i :=
  ∑ n ∈ range (N + 1), ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • F p i R (n * u)

def RealizesFirst (i : Index) (N : ℕ) (R u : ℝ) (T : HilbertOp i) : Prop :=
  ∀ f : 𝓢(Euclid i.d, ℂ), ∃ g : Euclid i.d → ℂ, Continuous g ∧ Integrable g ∧
    (T (f.toLp 2 volume) : Euclid i.d → ℂ) =ᵐ[volume] g ∧
      ∀ᵐ ξ, 𝓕 g ξ = firstSymbol i.G N R u (fun j => ξ j) * 𝓕 f ξ

/-- Lemma 4.2 together with the contraction bounds for averages and P_v. -/
def LinearEstimate (F : Operators) : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∃ B : ℝ, 0 < B ∧ ∀ (i : Index) (R v : ℝ),
    1 ≤ R → 0 ≤ v → v ≤ 1 → ‖F p i R v‖ ≤ B * R

/-- Realization at the endpoint and interpolation of consistent extensions. -/
def Interpolates (F : Operators) : Prop :=
  ∀ p q θ : ℝ, 1 < q → q < p → p < 2 → 0 < θ → θ < 1 →
    1 / p = (1 - θ) / 2 + θ / q → ∀ (i : Index) (N : ℕ) (R u : ℝ),
    0 < N → 1 ≤ R → 0 < u → N * u ≤ 1 →
    ∃ T : HilbertOp i, RealizesFirst i N R u T ∧
      ‖firstOp F p i N R u‖ ≤ ‖T‖ ^ (1 - θ) * ‖firstOp F q i N R u‖ ^ θ

/-- Corollary 6.2 in the normalization p'−1 = 1/(p−1). -/
def SecondEstimate (F : Operators) : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∃ B : ℝ, 0 < B ∧ ∀ i (R v t : ℝ),
    1 ≤ R → 0 < v → v ≤ 1 → 0 < t → t ≤ 1 →
    ‖F p i R v‖ ≤ B * v⁻¹ * (Real.sqrt (t⁻¹ * Real.log (2 * R)) +
      t ^ (2 * (p - 1)) * ‖F p i R 0‖)

def Subpower (F : Operators) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ i R, 1 ≤ R → ‖F p i R 0‖ ≤ C * R ^ ε

theorem crude_first_bound (F : Operators) (p B : ℝ) (hB : 0 < B)
    (hlin : ∀ (i : Index) (R v : ℝ), 1 ≤ R → 0 ≤ v → v ≤ 1 → ‖F p i R v‖ ≤ B * R)
    (i : Index) (N : ℕ) (R u : ℝ) (hR : 1 ≤ R) (hu : 0 ≤ u) (hNu : N * u ≤ 1) :
    ‖firstOp F p i N R u‖ ≤ B * (2 ^ N * R) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  rw [mul_left_comm]
  apply norm_binomial_sum_le N (range (N + 1)) (fun n => F p i R (n * u)) (B * R)
    (Subset.refl _) (by positivity)
  intro n hn
  have h : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
  exact hlin i R _ hR (by positivity)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hu).trans hNu)

/-- The only input here about L² is an estimate on operators with their
specified symbol. It can be discharged independently by Plancherel. -/
def FirstL2 : Prop :=
  ∀ N : ℕ, 0 < N → ∃ A : ℝ, 0 < A ∧ ∀ (i : Index) (R u : ℝ), 1 ≤ R → 0 < u →
    N * u ≤ 1 → ∀ T : HilbertOp i, RealizesFirst i N R u T → ‖T‖ ≤ A * (R * u ^ N)

theorem subpower_of_estimates (F : Operators) (hlin : LinearEstimate F)
    (hL2 : FirstL2) (hint : Interpolates F) (h₆ : SecondEstimate F)
    (p : ℝ) (hp : 1 < p) (hp₂ : p < 2) : Subpower F p := by
  obtain ⟨K, hK, hcrude⟩ := hlin p hp hp₂
  refine bootstrap_of_split hp (F p)
    ⟨K, hK, fun i R hR => hcrude i R 0 hR le_rfl zero_le_one⟩
    (first_estimate hp hp₂ (F p) ?_) (h₆ p hp hp₂)
  intro q θ hq hqp hθ hθ' heq N hN
  obtain ⟨A, hA, ha⟩ := hL2 N hN
  obtain ⟨B, hB, hb⟩ := hlin q hq (hqp.trans hp₂)
  refine ⟨A, B, hA, hB, ?_⟩
  intro i R u hR hu hNu
  obtain ⟨T, hT, hinter⟩ := hint p q θ hq hqp hp₂ hθ hθ' heq i N R u hN hR hu hNu
  exact hinter.trans (mul_le_mul
    (Real.rpow_le_rpow (norm_nonneg _) (ha i R u hR hu hNu T hT)
      (sub_nonneg.mpr hθ'.le))
    (Real.rpow_le_rpow (norm_nonneg _) (crude_first_bound F q B hB hb i N R u hR hu.le hNu)
      hθ.le) (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))

end Unconditional
