module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Large and bounded scales in the proof of Theorem 1.1

`bootstrap` starts with the scalar inequality obtained by summing Corollary 6.2
and adding Theorem 4.3. The index `i` may include the dimension and the body.
All thresholds and constants are chosen before that index.
-/

open Filter Real Asymptotics

namespace Unconditional

/-- Absorb the logarithm into an arbitrarily small power. -/
private theorem log_two_mul_eventually {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R : ℝ in atTop, Real.log (2 * R) ≤ R ^ b := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (isLittleO_log_rpow_atTop hb).bound (show 0 < (1 : ℝ) / 2 by norm_num)] with R hR h
  have hp : 0 < R := by linarith
  have hc : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le b)] at h
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith [le_abs_self (Real.log R)]

/-- Scalar absorption once the coefficient of `X` has become small. -/
private theorem absorb {X K u t p R ε : ℝ} (hX : 0 ≤ X) (hK : 0 < K)
    (hε : 1 ≤ R ^ ε)
    (hmain : X ≤ K * (1 + u⁻¹ *
      (Real.sqrt (t⁻¹ * Real.log (2 * R)) + t ^ (2 * (p - 1)) * X)))
    (hs : u⁻¹ * Real.sqrt (t⁻¹ * Real.log (2 * R)) ≤ R ^ ε)
    (ht : K * (u⁻¹ * t ^ (2 * (p - 1))) ≤ 1 / 2) :
    X ≤ 4 * K * R ^ ε := by
  linarith only [hmain, mul_le_mul_of_nonneg_left hε hK.le,
    mul_le_mul_of_nonneg_left hs hK.le, mul_le_mul_of_nonneg_right ht hX]

/-- Parameter choice for the contribution coming from the square root. -/
private theorem sqrt_term {R a b ε : ℝ} (hR : 1 ≤ R) (hs : a + b ≤ ε)
    (hlog : Real.log (2 * R) ≤ R ^ b) :
    (R ^ (-a))⁻¹ * Real.sqrt ((R ^ (-b))⁻¹ * Real.log (2 * R)) ≤ R ^ ε := by
  have hp : 0 < R := by linarith
  rw [Real.rpow_neg hp.le, Real.rpow_neg hp.le, inv_inv, inv_inv]
  calc
    _ ≤ R ^ a * R ^ b := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp.le _)
      refine Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg hp.le _, ?_⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hp.le _)
    _ ≤ R ^ ε := by
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hR hs

/-- Absorption depends on the smallness of the entire coefficient, including
the implicit constant `K`. -/
private theorem feedback_term {R a b p K : ℝ} (hR : 1 ≤ R) (hK : 0 < K)
    (hab : a ≤ b * (p - 1)) (hlarge : 2 * K ≤ R ^ a) :
    K * ((R ^ (-a))⁻¹ * (R ^ (-b)) ^ (2 * (p - 1))) ≤ 1 / 2 := by
  have hp : 0 < R := by linarith
  rw [Real.rpow_neg hp.le a, inv_inv, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  calc
    _ ≤ K * R ^ (-a) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hK.le
    _ ≤ 1 / 2 := by
      rw [Real.rpow_neg hp.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hp _)]
      linarith

/-- For sufficiently large `N` the hypothesis of Theorem 4.3 holds on all
scales, apart from the separate restriction `N * u ≤ 1`. -/
private theorem saving_term {R a p : ℝ} {N : ℕ} (hR : 1 ≤ R)
    (hN : 2 ≤ (N : ℝ) * (a * (p - 1))) :
    R * (R ^ (-a)) ^ ((N : ℝ) * (p - 1) / 2) ≤ 1 := by
  have hp : 0 < R := by linarith
  rw [← Real.rpow_mul hp.le]
  calc
    _ = R ^ ((1 : ℝ) + -a * ((N : ℝ) * (p - 1) / 2)) := by
      rw [Real.rpow_add hp, Real.rpow_one]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)

/-- The subpower bound for the multiplier norms, uniformly in the index.
The only analytic inputs are the crude linear bound and the combined estimate
from the two parts of the splitting. -/
theorem bootstrap {ι : Type*} {p : ℝ} (hp : 1 < p) (T : ι → ℝ → ℝ)
    (hT : ∀ i R, 1 ≤ R → 0 ≤ T i R)
    (hlinear : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ i R, 1 ≤ R → T i R ≤ K₀ * R)
    (hcombined : ∀ N : ℕ, 0 < N → ∃ K : ℝ, 0 < K ∧
      ∀ (i : ι) (R u t : ℝ), 1 ≤ R → 0 < u → (N : ℝ) * u ≤ 1 →
      0 < t → t ≤ 1 → R * u ^ ((N : ℝ) * (p - 1) / 2) ≤ 1 →
      T i R ≤ K * (1 + u⁻¹ * (Real.sqrt (t⁻¹ * Real.log (2 * R)) +
        t ^ (2 * (p - 1)) * T i R))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ i R, 1 ≤ R → T i R ≤ C * R ^ ε := by
  intro ε hε
  -- With u = R^(-a), t = R^(-b), one needs a+b ≤ ε and a ≤ b(p-1).
  let b := ε / 2
  let a := min b (b * (p - 1))
  have hb : 0 < b := half_pos hε
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have ha : 0 < a := lt_min hb (mul_pos hb hpm)
  have hab : a ≤ b * (p - 1) := min_le_right _ _
  have hs : a + b ≤ ε := by
    have hab' : a ≤ b := min_le_left _ _
    dsimp [b] at hab' ⊢
    linarith
  -- Choose N before the implicit constant K and the threshold L.
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (a * (p - 1)))
  have hNpos : 0 < N := by
    have h : (0 : ℝ) < N := lt_trans (div_pos zero_lt_two (mul_pos ha hpm)) hN
    exact_mod_cast h
  have hN' := (div_lt_iff₀ (mul_pos ha hpm)).mp hN
  obtain ⟨K, hK, hsplit⟩ := hcombined N hNpos
  have hlarge : ∀ᶠ R : ℝ in atTop, ∀ i, T i R ≤ 4 * K * R ^ ε := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), log_two_mul_eventually hb,
      (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (N : ℝ)),
      (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (2 * K))]
      with R hR hlog hRN hRK
    intro i
    have hRpos : 0 < R := by linarith
    have hu : (N : ℝ) * R ^ (-a) ≤ 1 := by
      rw [Real.rpow_neg hRpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hRpos _), one_mul]
      exact hRN
    have hmain := hsplit i R (R ^ (-a)) (R ^ (-b)) hR
      (Real.rpow_pos_of_pos hRpos _) hu (Real.rpow_pos_of_pos hRpos _)
      (Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hb.le))
      (saving_term hR hN'.le)
    exact absorb (hT i R hR) hK (Real.one_le_rpow hR hε.le) hmain
      (sqrt_term hR hs hlog) (feedback_term hR hK hab hRK)
  -- Below L use only the linear bound, avoiding the restriction N * u ≤ 1.
  obtain ⟨L, hL⟩ := eventually_atTop.mp hlarge
  obtain ⟨K₀, hK₀, hsmall⟩ := hlinear
  refine ⟨max (4 * K) (K₀ * L), lt_max_of_lt_left (by positivity), ?_⟩
  intro i R hR
  have hpow := Real.one_le_rpow hR hε.le
  have hnonneg : 0 ≤ R ^ ε := zero_le_one.trans hpow
  rcases le_total L R with h | h
  · exact (hL R h i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg)
  · calc
      T i R ≤ K₀ * R := hsmall i R hR
      _ ≤ K₀ * L := mul_le_mul_of_nonneg_left h hK₀.le
      _ ≤ K₀ * L * R ^ ε := le_mul_of_one_le_right
        (mul_nonneg hK₀.le (zero_le_one.trans (hR.trans h))) hpow
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg

end Unconditional
