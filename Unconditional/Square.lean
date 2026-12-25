module

public import Unconditional.ShortBody
public import Unconditional.Kernel
public import Unconditional.Boundary
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section

/-! The boundary square function in §5. We integrate the logarithmic
derivative against the Gaussian probability. The operators L on a subset
of coordinates are written as one product integral over those coordinates.

The two vector-valued consequences of the double summation lemma, and the
passage to diagonal operators, are explicit inputs below. -/
noncomputable section
namespace Unconditional
open Finset MeasureTheory
open scoped ENNReal ComplexConjugate

variable {d : ℕ}

abbrev Column (d : ℕ) := Fin d → Point d → ℂ

def squareFn (s : Finset (Fin d)) (f : Column d) (x : Point d) : ℝ :=
  Real.sqrt (∑ i ∈ s, ‖f i x‖ ^ 2)

def smoothOther (s : Finset (Fin d)) (t : ℝ) (g : Point d → ℂ) (x : Point d) : ℂ :=
  ∫ z : s → ℝ, (∏ j, varphi t (z j)) • g (x - (fun i => if h : i ∈ s then z ⟨i,h⟩ else 0))

/-- The factor b i is one on the full body, and an indicator on the short part. -/
def derivativeColumn (G : Body d) (R : ℝ) (b : Column d) (f : Point d → ℂ) : Column d :=
  fun i x => ∫ ω, conj (coeffProd b (score R) i ω) * f (x - (ω.1 + ω.2))
    ∂(G.uniform.prod (scoreMeasure d R))

def diagonalColumn (s : Finset (Fin d)) (G : Body d) (R t : ℝ) (b f : Column d) :
    Column d := fun i => smoothOther (s.erase i) t (derivativeColumn G R b (f i) i)

def fullColumn (s : Finset (Fin d)) (G : Body d) (R t : ℝ) (f : Column d) :=
  diagonalColumn s G R t (fun _ _ => 1) f

def longColumn (s : Finset (Fin d)) (G : Body d) (R t h : ℝ) (f : Column d) :=
  fullColumn s G R t f - diagonalColumn s G R t (shortCoeff G h) f

def colBound (s : Finset (Fin d)) (q K : ℝ) (T : Column d → Column d) : Prop :=
  ∀ f : Column d, (∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) →
    AEStronglyMeasurable (squareFn s (T f)) volume ∧
    eLpNorm (squareFn s (T f)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal K * eLpNorm (squareFn s f) (ENNReal.ofReal q) volume

/-- Theorem 5.1 as a proposition, allowing the exponent range to be specified. -/
def BoundarySquare (rangeQ : ℝ → Prop) : Prop :=
  ∀ q : ℝ, rangeQ q → ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (G : Body d), Isotropic G → ∀ (s : Finset (Fin d)) (R t : ℝ),
    1 ≤ R → 0 < t → t ≤ 1 →
    colBound s q (C * Real.sqrt (t⁻¹ * Real.log (2*R))) (fullColumn s G R t)

private theorem square_add (s : Finset (Fin d)) (f g : Column d) (x : Point d) :
    squareFn s (f + g) x ≤ squareFn s f x + squareFn s g x := by
  let V (u : Column d) : EuclideanSpace ℂ s := WithLp.toLp 2 (fun i : s => u i.val x)
  have he (u : Column d) : squareFn s u x = ‖V u‖ := by
    rw [EuclideanSpace.norm_eq, squareFn]
    congr 1
    exact (Finset.sum_attach s (fun i => ‖u i x‖ ^ 2)).symm
  rw [he, he, he]
  exact norm_add_le (V f) (V g)

theorem square_split (s : Finset (Fin d)) (q A B : ℝ) (T U : Column d → Column d)
    (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : colBound s q A (fun f => T f - U f)) (hU : colBound s q B U)
    (hmeas : ∀ f : Column d, (∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) →
      AEStronglyMeasurable (squareFn s (T f)) volume) :
    colBound s q (A+B) T := by
  intro f hf
  obtain ⟨hm₁, ht⟩ := hT f hf
  obtain ⟨hm₂, hu⟩ := hU f hf
  refine ⟨hmeas f hf, ?_⟩
  rw [ENNReal.ofReal_add hA hB, add_mul]
  refine le_trans ?_ ((eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq)).trans
    (add_le_add ht hu))
  apply eLpNorm_mono (hmeas f hf)
  intro x
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have h := square_add s (T f - U f) (U f) x
  rw [sub_add_cancel] at h
  exact (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (h.trans (le_abs_self _))

/-- Long sections, and the transfer from a common scalar argument on the
short part to a vector of individually smoothed arguments. -/
def VectorInputs (q A B : ℝ) : Prop :=
  ∀ (d : ℕ) (G : Body d), Isotropic G → ∀ (s : Finset (Fin d)) (R t h : ℝ),
    1 ≤ R → 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
    (∀ f : Column d, (∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) →
      AEStronglyMeasurable (squareFn s (fullColumn s G R t f)) volume) ∧
    colBound s q (A * Real.sqrt (t⁻¹ * Real.log (2/h))) (longColumn s G R t h) ∧
    ∀ K : ℝ, 0 ≤ K →
      (∀ f, MemLp f (ENNReal.ofReal q) volume →
        let V := squareFn s (derivativeColumn G R (shortCoeff G h) f)
        AEStronglyMeasurable V volume ∧
        eLpNorm V (ENNReal.ofReal q) volume ≤ ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal q) volume) →
      colBound s q (B * K) (diagonalColumn s G R t (shortCoeff G h))

theorem square_of_vector_inputs {D : ℝ} (hD : 0 < D) (hBN : DistributionBounds D)
    (hBM : BrunnMinkowski)
    (H : ∀ q : ℝ, 2 ≤ q → ∃ A B, 0 < A ∧ 0 < B ∧ VectorInputs q A B) :
    BoundarySquare (fun q => 2 ≤ q) := by
  intro q hq
  obtain ⟨A, B, hA, hB, hab⟩ := H q hq
  let C := 2 * D * scoreConstant
  have hc : 0 < C := mul_pos (by positivity) scoreConstant_pos
  refine ⟨A + 2 * (B * C), by positivity, ?_⟩
  intro d G hG s R t hR ht ht'
  have hr := zero_lt_one.trans_le hR
  have hh := inv_pos.mpr hr
  have hh' := inv_le_one_of_one_le₀ hR
  obtain ⟨hm, hl, hs⟩ := hab d G hG s R t R⁻¹ hR ht ht' hh hh'
  rw [div_inv_eq_mul] at hl
  have hshort := hs C hc.le (fun f hf => by
    have e := short_derivative_bound s G hD hBN hBM hG hq hr hh hh' hf
    rw [mul_inv_cancel₀ hr.ne', mul_one] at e
    exact e)
  have he := square_split s q (A * Real.sqrt (t⁻¹ * Real.log (2*R))) (B*C)
    (fullColumn s G R t) _ (by linarith) (by positivity) (by positivity) hl hshort hm
  intro f hf
  obtain ⟨h₁, h₂⟩ := he f hf
  refine ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)⟩
  linarith only [mul_le_mul_of_nonneg_left (one_le_two_boundary_factor hR ht ht')
    (mul_nonneg hB.le hc.le)]

end Unconditional
