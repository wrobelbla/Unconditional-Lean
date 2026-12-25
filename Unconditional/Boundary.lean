module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Unconditional.Sections

@[expose] public section

/-!
# Norm inequalities in the boundary argument

The Gaussian energy estimate starts after the Cauchy–Schwarz step and the
evaluation of the mixed Gaussian moments. The inputs needed there are
explicit. The short-section volume estimate comes from `Sections`. The
final splitting is valid in any normed additive group.
-/

namespace Unconditional
open Filter MeasureTheory

/-- Integrated Cauchy–Schwarz estimate in the proof of Lemma 5.6. Here
`M` is the input norm, `X` the output norm and `D²` a uniform bound on the
weighted energy `K`. -/
theorem gaussian_integral_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F K : Ω → ℝ} {M X D q : ℝ} (hq : 2 ≤ q) (hM : 0 ≤ M) (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hF : ∀ᵐ x ∂μ, 0 ≤ F x) (hK : ∀ᵐ x ∂μ, 0 ≤ K x ∧ K x ≤ D ^ 2)
    (hi : Integrable (fun x => F x ^ (q / 2)) μ)
    (hcontract : (∫ x, F x ^ (q / 2) ∂μ) ≤ M ^ q)
    (hcs : X ^ q ≤ ∫ x, F x ^ (q / 2) * K x ^ (q / 2) ∂μ) :
    X ≤ D * M := by
  have hq' : 0 < q := by linarith
  have hs : (D ^ 2) ^ (q / 2) = D ^ q := by
    rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD]
    norm_num
    congr 1
    ring
  apply (Real.rpow_le_rpow_iff hX (mul_nonneg hD hM) hq').mp
  calc
    _ ≤ _ := hcs
    _ ≤ ∫ x, F x ^ (q / 2) * D ^ q ∂μ := by
      refine integral_mono_of_nonneg ?_ (hi.mul_const _) ?_
      · filter_upwards [hF, hK] with x hx hk
        exact mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hk.1 _)
      · filter_upwards [hF, hK] with x hx hk
        exact mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow hk.1 hk.2 (half_pos hq').le).trans_eq hs)
          (Real.rpow_nonneg hx _)
    _ ≤ (D * M) ^ q := by
      rw [integral_mul_const, Real.mul_rpow hD hM, mul_comm (D ^ q)]
      exact mul_le_mul_of_nonneg_right hcontract (Real.rpow_nonneg hD _)

/-- The weighted sum of diagonal Gaussian moments. Here `V i` is the squared
`L²` norm of the `i`-th coefficient, `J i` the Gaussian second moment and
`a i` the modulus of a dual coefficient. -/
theorem gaussian_energy {ι : Type*} (s : Finset ι) {V J a : ι → ℝ} {B C : ℝ}
    (ha : ∑ i ∈ s, a i ^ 2 ≤ 1) (hV : ∀ i ∈ s, V i ≤ B ^ 2)
    (hJ : ∀ i ∈ s, 0 ≤ J i ∧ J i ≤ C ^ 2) :
    ∑ i ∈ s, a i ^ 2 * V i * J i ≤ (B * C) ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, a i ^ 2 * (B * C) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc, mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hV i hi) (hJ i hi).2
        (hJ i hi).1 (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) ha

/-- Short-section estimate before the vector-valued extension. The geometric
input is log-concavity of the section profiles. The analytic input consists
of the dual estimate, contraction for `F`, and the diagonal form of `K`,
including bounds on the projected volumes and Gaussian moments. -/
theorem short_gaussian_bound {Ω Z ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} (s : Finset ι) (ν : ι → Measure Z) [∀ i, IsFiniteMeasure (ν i)]
    (g : ι → Z → ℝ) (J : ι → ℝ) (a : Ω → ι → ℝ)
    {F K : Ω → ℝ} {M X q h A B R : ℝ}
    (hq : 2 ≤ q) (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hgeom : ∀ i ∈ s, Measurable (g i) ∧ Integrable (g i) (ν i) ∧ (∀ z, 0 ≤ g i z) ∧
      2 * (∫ z, g i z ∂ν i) = 1 ∧ SectionLogConcave (sectionTail (ν i) (g i)) ∧
      (ν i).real Set.univ ≤ A)
    (hJ : ∀ i ∈ s, 0 ≤ J i ∧ J i ≤ (B * R) ^ 2)
    (hF : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hK : ∀ᵐ x ∂μ, 0 ≤ K x ∧ (∑ i ∈ s, a x i ^ 2) ≤ 1 ∧
      K x = ∑ i ∈ s, a x i ^ 2 * (∫ z in {z | g i z < h}, 2 * g i z ∂ν i) * J i)
    (hi : Integrable (fun x => F x ^ (q / 2)) μ)
    (hcontract : (∫ x, F x ^ (q / 2) ∂μ) ≤ M ^ q)
    (hcs : X ^ q ≤ ∫ x, F x ^ (q / 2) * K x ^ (q / 2) ∂μ) :
    X ≤ (2 * A * B) * (R * h) * M := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  apply gaussian_integral_bound hq hM hX (by positivity) hF _ hi hcontract hcs
  filter_upwards [hK] with x hx
  refine ⟨hx.1, ?_⟩
  rw [hx.2.2, show 2 * A * B * (R * h) = (2 * A * h) * (B * R) by ring]
  refine gaussian_energy s hx.2.1 ?_ hJ
  intro i hi'
  obtain ⟨hm, hi'', hn, hu, hl, hv⟩ := hgeom i hi'
  calc
    _ ≤ 4 * (ν i).real Set.univ ^ 2 * h ^ 2 := short_sections_volume hm hi'' hn hu hl hh
    _ ≤ 4 * A ^ 2 * h ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hv 2) (by norm_num))
        (sq_nonneg _)
    _ = _ := by ring

/-- The diagonal Gaussian factor in Lemma 5.6 is a fixed constant times
`R²`. A change of variables suffices and avoids computing the constant. -/
theorem gaussian_score_moment {R : ℝ} (hR : 0 < R) :
    4 * Real.pi ^ 2 * R ^ 5 *
        (∫ x : ℝ, x ^ 2 * Real.exp (-Real.pi * R ^ 2 * x ^ 2)) =
      (4 * Real.pi ^ 2 * (∫ y : ℝ, y ^ 2 * Real.exp (-Real.pi * y ^ 2))) * R ^ 2 := by
  let g : ℝ → ℝ := fun y => y ^ 2 * Real.exp (-Real.pi * y ^ 2)
  have he : (∫ x : ℝ, g (R * x)) =
      R ^ 2 * (∫ x : ℝ, x ^ 2 * Real.exp (-Real.pi * R ^ 2 * x ^ 2)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp [g]
    rw [mul_pow, mul_assoc (R ^ 2), mul_assoc (-Real.pi)]
  have he' := Measure.integral_comp_mul_left g R
  rw [he, abs_of_pos (inv_pos.mpr hR), smul_eq_mul] at he'
  calc
    _ = 4 * Real.pi ^ 2 * R ^ 3 *
        (R ^ 2 * (∫ x : ℝ, x ^ 2 * Real.exp (-Real.pi * R ^ 2 * x ^ 2))) := by ring
    _ = 4 * Real.pi ^ 2 * R ^ 3 * (R⁻¹ * ∫ y : ℝ, g y) := by rw [he']
    _ = 4 * Real.pi ^ 2 * (∫ y : ℝ, g y) * R ^ 2 := by
      field_simp

/-- Uniform lower bound used to absorb constants in both Theorem 5.1
and Lemma 6.1. -/
theorem one_le_two_boundary_factor {R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t) (ht' : t ≤ 1) :
    1 ≤ 2 * Real.sqrt (t⁻¹ * Real.log (2 * R)) := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hl
    linarith
  have hs := hlog.trans (Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * R by linarith))
  have hl : 1 / 2 ≤ t⁻¹ * Real.log (2 * R) :=
    hs.trans (le_mul_of_one_le_left (by linarith) (one_le_inv₀ ht |>.mpr ht'))
  have hh : 1 / 2 ≤ Real.sqrt (t⁻¹ * Real.log (2 * R)) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  linarith

/-- Final choice `h = R⁻¹` in Theorem 5.1. Take `X`, `L h` and `S h`
to be the full, long-section and short-section outputs in the vector-valued
space. The hypotheses here are the two vector-valued estimates. -/
theorem boundary_estimate {E : Type*} [NormedAddCommGroup E]
    (X : E) (L S : ℝ → E) {M A B R t : ℝ}
    (hR : 1 ≤ R) (ht : 0 < t) (ht' : t ≤ 1) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hsplit : ∀ h : ℝ, 0 < h → h ≤ 1 → X = L h + S h)
    (hlong : ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖L h‖ ≤ A * Real.sqrt (t⁻¹ * Real.log (2 / h)) * M)
    (hshort : ∀ h : ℝ, 0 < h → h ≤ 1 → ‖S h‖ ≤ B * (R * h) * M) :
    ‖X‖ ≤ (A + 2 * B) * Real.sqrt (t⁻¹ * Real.log (2 * R)) * M := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hh := inv_pos.mpr hR'
  have hh' := inv_le_one_of_one_le₀ hR
  have hl := hlong R⁻¹ hh hh'
  have hs := hshort R⁻¹ hh hh'
  rw [div_inv_eq_mul] at hl
  rw [mul_inv_cancel₀ hR'.ne', mul_one] at hs
  rw [hsplit R⁻¹ hh hh']
  refine (norm_add_le _ _).trans ((add_le_add hl hs).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (one_le_two_boundary_factor hR ht ht')
    (mul_nonneg hB hM)]

/-- Interpolation between a quadratic `L²` gain and a bounded `L^(2q)`
norm in the proof of Lemma 6.1. -/
theorem lambda_interpolation {q t A B : ℝ} (hq : 2 ≤ q) (ht : 0 ≤ t) (hA : 0 ≤ A) :
    let w := 1 / (q - 1)
    0 < w ∧ w ≤ 1 ∧ 1 / q = w / 2 + (1 - w) / (2 * q) ∧
    (A * t ^ 2) ^ w * B ^ (1 - w) =
      (A ^ w * B ^ (1 - w)) * t ^ (2 / (q - 1)) := by
  have hq' : 0 < q := by linarith
  have hq'' : 0 < q - 1 := by linarith
  dsimp only
  refine ⟨by positivity, (div_le_iff₀ hq'').mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · have hs : (t ^ 2) ^ (1 / (q - 1)) = t ^ (2 / (q - 1)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]
      norm_num
      congr 1
    rw [Real.mul_rpow hA (sq_nonneg t), hs]
    ring

/-- The two summands in Lemma 6.1. The input for the smooth part is the
boundary estimate times the projection norm. The input for the remainder is
the vector-valued bound for `Λ` times the Riesz transform bound. -/
theorem lambda_combination {E : Type*} [NormedAddCommGroup E]
    (smooth remainder : E) {A B C D U V T M : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hs : ‖smooth‖ ≤ A * U * (B * M)) (hr : ‖remainder‖ ≤ C * V * (D * T * M)) :
    ‖smooth + remainder‖ ≤ max (A * B) (C * D) * (U + V * T) * M := by
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left (A * B) (C * D)) (mul_nonneg hU hM)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right (A * B) (C * D))
    (mul_nonneg (mul_nonneg hV hT) hM)
  exact (norm_add_le _ _).trans (by linarith only [hs, hr, h₁, h₂])

end Unconditional
