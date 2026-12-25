module

public import Unconditional.Operators
public import Unconditional.Scores
public import Unconditional.Summation
public import Unconditional.Approximation

@[expose] public section

/-! The dyadic decomposition of §1, with the specific Gaussian of density
exp(-π|x|²). The almost-orthogonality estimate, the maximal multiplier
reduction, and an interpolation inequality are separate inputs. -/
noncomputable section
namespace Unconditional
open MeasureTheory
open scoped ENNReal

abbrev Radii (S : Finset ℚ) := {q : ℚ // q ∈ S ∧ 0 < (q : ℝ)}

abbrev ScaleFamily (i : Index) :=
  (Point i.d → ℂ) → ℝ → Point i.d → ℂ

def heatScale (i : Index) (n : ℕ) : ScaleFamily i :=
  fun f t x => smoothAvg i.G (scoreMeasure i.d 1) f n t x

def heatIncrement (i : Index) (j : ℕ) : ScaleFamily i :=
  fun f t x => increment (fun n => heatScale i n f t x) j

/-- Uniform strong bound over all finite collections of positive rational radii. -/
def ScaleBound (i : Index) (T : ScaleFamily i) (p K : ℝ) : Prop :=
  ∀ f : Point i.d → ℂ, MemLp f (ENNReal.ofReal p) volume → ∀ S : Finset ℚ,
    ∃ g : Point i.d → ℝ, AEStronglyMeasurable g volume ∧
      eLpNorm g (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume ∧
      ∀ᵐ x ∂volume, ∀ r : Radii S, ‖T f (r.val : ℝ) x‖ ≤ g x

/-- Includes the base scale K₁ when j = 0. -/
def BourgainL2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (i : Index) (j : ℕ),
    ScaleBound i (heatIncrement i j) 2 (A * ((2 : ℝ) ^ (-(1:ℝ)/2)) ^ j)

/-- Maximal estimate for the smoothed kernels obtained from the multiplier. -/
def CarberyMuller (F : Operators) : Prop :=
  Realizes F → ∀ q : ℝ, 1 < q → q < 2 → Subpower F q →
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ (i : Index) (j : ℕ),
      ScaleBound i (heatScale i j) q (B * ((2 : ℝ) ^ ε) ^ j)

/-- Riesz–Thorin for the finite families of differences, before inserting
any scale-dependent estimate. -/
def ScaleInterpolation : Prop :=
  ∀ p q θ : ℝ, 1 < q → q < p → p < 2 → 0 < θ → θ < 1 →
    1 / p = (1 - θ) / 2 + θ / q → ∀ (i : Index) (j : ℕ) (A B : ℝ),
      0 < A → 0 < B → ScaleBound i (heatIncrement i j) 2 A →
      ScaleBound i (heatIncrement i j) q B →
      ScaleBound i (heatIncrement i j) p (A ^ (1-θ) * B ^ θ)

structure DyadicInput (F : Operators) : Prop where
  almostOrthogonality : BourgainL2
  smoothed : CarberyMuller F
  interpolation : ScaleInterpolation

theorem increment_bound {i : Index} {q B a : ℝ} (hq : 1 ≤ q) (hB : 0 < B) (ha : 1 ≤ a)
    (H : ∀ j : ℕ, ScaleBound i (heatScale i j) q (B * a ^ j)) (j : ℕ) :
    ScaleBound i (heatIncrement i j) q (2 * B * a ^ j) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  intro f hf S
  obtain ⟨g, hg, ng, dg⟩ := H j f hf S
  cases j with
  | zero =>
    refine ⟨g, hg, ng.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le),
      dg⟩
    simp only [pow_zero, mul_one]
    linarith
  | succ n =>
    obtain ⟨h, hh, nh, dh⟩ := H n f hf S
    refine ⟨g+h, hg.add hh, ?_, ?_⟩
    · refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq)).trans
        ((add_le_add ng nh).trans ?_)
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      have hn : B * a ^ n ≤ B * a ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Nat.le_succ n)) hB.le
      linarith
    · filter_upwards [dg, dh] with x hx hy
      intro r
      exact (norm_sub_le _ _).trans (add_le_add (hx r) (hy r))

private theorem scale_constant {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (θ ε : ℝ) (j : ℕ) :
    (A * ((2:ℝ) ^ (-(1:ℝ)/2)) ^ j) ^ (1-θ) * (2 * B * ((2:ℝ) ^ ε) ^ j) ^ θ =
      (A ^ (1-θ) * (2*B) ^ θ) * ((2:ℝ) ^ (-(1-θ)/2 + θ*ε)) ^ j := by
  rw [Real.mul_rpow hA.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    mul_mul_mul_comm, ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  ring

theorem dyadic_bounds {F : Operators} (h : DyadicInput F) (hr : Realizes F)
    (p q θ : ℝ) (hq : 1 < q) (hqp : q < p) (hp₂ : p < 2) (hθ : 0 < θ) (hθ' : θ < 1)
    (heq : 1 / p = (1 - θ) / 2 + θ / q) (hsub : Subpower F q) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ i : Index,
      ∀ f : Point i.d → ℂ, MemLp f (ENNReal.ofReal p) volume → ∀ S : Finset ℚ,
        ∃ g : ℕ → Point i.d → ℝ,
          (∀ j, AEStronglyMeasurable (g j) volume) ∧
          (∀ j, eLpNorm (g j) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (K * ((2 : ℝ) ^ (-(1 - θ) / 2 + θ * ε)) ^ j) *
              eLpNorm f (ENNReal.ofReal p) volume) ∧
          ∀ᵐ x ∂volume, ∀ r : Radii S, ∀ j, ‖heatIncrement i j f (r.val : ℝ) x‖ ≤ g j x := by
  obtain ⟨A, hA, H⟩ := h.almostOrthogonality
  obtain ⟨B, hB, H'⟩ := h.smoothed hr q hq (hqp.trans hp₂) hsub ε hε
  refine ⟨A ^ (1-θ) * (2*B) ^ θ, by positivity, ?_⟩
  intro i f hf S
  have hinc := increment_bound hq.le hB (Real.one_le_rpow (by norm_num) hε.le) (H' i)
  have hk (j : ℕ) := h.interpolation p q θ hq hqp hp₂ hθ hθ' heq i j _ _
    (by positivity) (by positivity) (H i j) (hinc j) f hf S
  simp_rw [scale_constant hA hB] at hk
  choose g hm hn hd using hk
  refine ⟨g, hm, hn, ?_⟩
  filter_upwards [ae_all_iff.mpr hd] with x hx
  exact fun r j => hx j r

end Unconditional
