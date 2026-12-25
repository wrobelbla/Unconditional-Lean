module

public import Unconditional.Paper
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! Integral representation of the square-root heat multiplier. -/

noncomputable section
namespace PilotLean.C.Heat
open MeasureTheory Filter Unconditional Real Set
open scoped FourierTransform SchwartzMap RealInnerProductSpace

variable {d n : ℕ} {u t s : ℝ}

def raw (n : ℕ) (s : ℝ) : ℝ := s ^ (-(3:ℝ)/2) * (1 - exp (-s)) ^ n

def normal (n : ℕ) : ℝ := ∫ s in Ioi (0 : ℝ), raw n s

theorem raw_pos (n : ℕ) (hs : 0 < s) : 0 < raw n s := by
  have he : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  unfold raw; positivity

theorem raw_int (hn : 0 < n) : IntegrableOn (raw n) (Ioi 0) := by
  have hm : Measurable (raw n) := by unfold raw; fun_prop
  have he : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ioi, mem_Ioc, mem_union]; constructor
    · exact fun h => (le_or_gt x 1).imp_left fun hx => ⟨h,hx⟩
    · rintro (h|h)
      · exact h.1
      · exact lt_trans zero_lt_one h
  rw [he, integrableOn_union]
  have hpow (s : ℝ) (hs : 0 < s) : (1 - exp (-s)) ^ n ≤ 1 - exp (-s) := by
    have h : 0 ≤ 1 - exp (-s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    exact pow_le_of_le_one h (sub_le_self _ (exp_pos _).le) hn.ne'
  constructor
  · have H : IntegrableOn (fun s : ℝ => s ^ (-(3:ℝ)/2 + 1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      norm_num
    refine H.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_of_nonneg (raw_pos _ hs0).le,raw,Real.rpow_add_one hs0.ne']
    exact mul_le_mul_of_nonneg_left ((hpow _ hs0).trans
      (by linarith [add_one_le_exp (-s)])) (by positivity)
  · have H := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ)/2 < -1) zero_lt_one
    refine H.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_of_nonneg (raw_pos _ hs0).le,raw]
    exact mul_le_of_le_one_right (by positivity) ((hpow _ hs0).trans (sub_le_self _ (exp_pos _).le))

theorem normal_pos (hn : 0 < n) : 0 < normal n := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] raw n :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => (raw_pos n hs).le
  rw [normal,setIntegral_pos_iff_support_of_nonneg_ae h (raw_int hn)]
  refine ((isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi (0:ℝ)).Nonempty))).trans_le (measure_mono ?_)
  exact fun _ hs => ⟨(raw_pos n hs).ne', hs⟩

def coeff (n : ℕ) (s u : ℝ) :=
  (exp (-π / n * u) * (1 - exp (-s * u))) ^ n

def weight (n : ℕ) (s u : ℝ) :=
  (normal n)⁻¹ * s ^ (-(3:ℝ)/2) * coeff n s u

theorem scale (hn : 0 < n) (hs : 0 < s) (hu : 0 < u) :
    weight n s u = ((normal n)⁻¹ * exp (-π*u) * u ^ ((3:ℝ)/2)) * raw n (s*u) := by
  have he : exp (-π / n * u) ^ n = exp (-π*u) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [weight,coeff,raw,mul_pow,he,neg_mul s u,Real.mul_rpow hs.le hu.le,
    show -(3:ℝ)/2 = -((3:ℝ)/2) by ring,Real.rpow_neg hu.le]
  have h : u ^ ((3:ℝ)/2) ≠ 0 := by positivity
  field_simp

theorem weight_identity (hn : 0 < n) (hu : 0 ≤ u) :
    (∫ s in Ioi (0:ℝ), weight n s u) = √u * exp (-π*u) := by
  rcases hu.eq_or_lt with hu|hu
  · subst u; simp [weight,coeff,zero_pow hn.ne']
  have he := setIntegral_congr_fun (μ := volume) (s := Ioi (0:ℝ)) (f := fun s => weight n s u)
    (g := fun s => ((normal n)⁻¹ * exp (-π*u) * u ^ ((3:ℝ)/2)) * raw n (s*u))
    measurableSet_Ioi (fun _ hs => scale hn hs hu)
  rw [he,integral_const_mul,integral_comp_mul_right_Ioi (raw n) 0 hu,
    zero_mul,smul_eq_mul,← normal,show (3:ℝ)/2 = 1/2+1 by norm_num,
    Real.rpow_add_one hu.ne', ← Real.sqrt_eq_rpow]
  have hn' := normal_pos hn
  field_simp

theorem weight_nonneg (hn : 0 < n) (hs : 0 < s) (hu : 0 ≤ u) : 0 ≤ weight n s u := by
  rcases hu.eq_or_lt with hu|hu
  · subst u; simp [weight,coeff,zero_pow hn.ne']
  rw [scale hn hs hu]
  have := normal_pos hn
  exact mul_nonneg (by positivity) (raw_pos n (mul_pos hs hu)).le

theorem weight_int (hn : 0 < n) (hu : 0 ≤ u) :
    IntegrableOn (fun s => weight n s u) (Ioi 0) := by
  rcases hu.eq_or_lt with hu|hu
  · subst u; simp [weight,coeff,zero_pow hn.ne']
  apply Integrable.of_integral_ne_zero
  rw [weight_identity hn hu.le]
  positivity

def slice (n : ℕ) (t : ℝ) (f : 𝓢(Euclid d, ℂ)) (s : ℝ) : Euclid d → ℂ :=
  𝓕⁻ (fun ξ : Euclid d => (↑(coeff n s (heatEnergy t ξ)) : ℂ) * 𝓕 (f : Euclid d → ℂ) ξ)

def wave (x ξ : Euclid d) := Complex.exp (↑(2 * π * ⟪ξ,x⟫) * Complex.I)

theorem slice_meas (n : ℕ) (t : ℝ) (f : 𝓢(Euclid d, ℂ)) :
    Measurable (fun z : ℝ × Euclid d => slice n t f z.1 z.2) := by
  let F (z : (ℝ × Euclid d) × Euclid d) :=
    wave z.1.2 z.2 * (↑(coeff n z.1.1 (heatEnergy t z.2)) * 𝓕 (f : Euclid d → ℂ) z.2)
  have hc : Continuous (𝓕 (f : Euclid d → ℂ)) := (SchwartzMap.fourierTransformCLM ℂ f).continuous
  have hh : Continuous F := by unfold F wave coeff heatEnergy; fun_prop
  simp_rw [slice, Real.fourierInv_eq']
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

def kernel (n : ℕ) (t : ℝ) (f : 𝓢(Euclid d, ℂ)) (x ξ : Euclid d) (s : ℝ) :=
  weight n s (heatEnergy t ξ) • (wave x ξ * 𝓕 (f : Euclid d → ℂ) ξ)

theorem kernel_int (hn : 0 < n) (ht : 0 < t) (f : 𝓢(Euclid d, ℂ)) (x : Euclid d) :
    Integrable (Function.uncurry (kernel n t f x))
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hu (ξ : Euclid d) : 0 ≤ heatEnergy t ξ := by unfold heatEnergy; positivity
  have hc : Continuous (𝓕 (f : Euclid d → ℂ)) := (SchwartzMap.fourierTransformCLM ℂ f).continuous
  have hm : Measurable (Function.uncurry (kernel n t f x)) := by
    unfold Function.uncurry kernel wave weight coeff heatEnergy
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun ξ => ?_), ?_⟩
  · exact Integrable.smul_const (weight_int hn (hu ξ)) (wave x ξ * 𝓕 (f : Euclid d → ℂ) ξ)
  · have H : Integrable (𝓕 (f : Euclid d → ℂ)) := (SchwartzMap.fourierTransformCLM ℂ f).integrable
    have hs : AEStronglyMeasurable (fun ξ => ∫ s in Ioi (0:ℝ), ‖kernel n t f x ξ s‖) volume :=
      (hm.stronglyMeasurable.norm.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).aestronglyMeasurable
    refine H.norm.mono' hs ?_
    filter_upwards with ξ
    have he : (∫ s in Ioi (0:ℝ), ‖kernel n t f x ξ s‖) =
        (√(heatEnergy t ξ) * exp (-π * heatEnergy t ξ)) * ‖𝓕 (f : Euclid d → ℂ) ξ‖ := by
      rw [← weight_identity hn (hu ξ),← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro s hs
      dsimp only
      rw [kernel,norm_smul,Real.norm_of_nonneg (weight_nonneg hn hs (hu ξ)),norm_mul,
        wave,Complex.norm_exp_ofReal_mul_I,one_mul]
    simp only [Function.uncurry,he]
    rw [Real.norm_of_nonneg (by positivity)]
    have hb := radial_gaussian_le (hu ξ) (R := 1) zero_lt_one
    rw [one_pow, div_one] at hb
    exact mul_le_of_le_one_left (norm_nonneg _) hb

theorem kernel_left (hn : 0 < n) (ht : 0 < t) (f : 𝓢(Euclid d, ℂ)) (x ξ : Euclid d) :
    (∫ s in Ioi (0:ℝ), kernel n t f x ξ s) =
      wave x ξ * (↑(√(heatEnergy t ξ) * exp (-π * heatEnergy t ξ)) * 𝓕 (f : Euclid d → ℂ) ξ) := by
  have hu : 0 ≤ heatEnergy t ξ := by unfold heatEnergy; positivity
  unfold kernel
  rw [integral_smul_const,weight_identity hn hu,Complex.real_smul,mul_left_comm]

theorem kernel_right (n : ℕ) (t : ℝ) (f : 𝓢(Euclid d, ℂ)) (x : Euclid d) (s : ℝ) :
    (∫ ξ, kernel n t f x ξ s) =
      ((normal n)⁻¹ * s ^ (-(3:ℝ)/2)) • slice n t f s x := by
  rw [slice,Real.fourierInv_eq',← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [kernel,weight,mul_smul]
  congr 1
  change coeff n s (heatEnergy t ξ) • (wave x ξ * 𝓕 (f : Euclid d → ℂ) ξ) =
      wave x ξ * (↑(coeff n s (heatEnergy t ξ)) * 𝓕 (f : Euclid d → ℂ) ξ)
  rw [Complex.real_smul,mul_left_comm]

theorem slice_int (hn : 0 < n) (ht : 0 < t) (f : 𝓢(Euclid d, ℂ)) (x : Euclid d) :
    IntegrableOn (fun s : ℝ => ((normal n)⁻¹ * s ^ (-(3:ℝ)/2)) • slice n t f s x)
      (Ioi 0) := by
  simpa only [IntegrableOn,Function.uncurry,kernel_right] using (kernel_int hn ht f x).integral_prod_right

theorem represent (n : ℕ) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (t : ℝ), 0 < t → ∀ f : 𝓢(Euclid d, ℂ),
      (𝓕⁻ (fun ξ : Euclid d =>
        (↑(Real.sqrt (heatEnergy t ξ) * Real.exp (-Real.pi * heatEnergy t ξ)) : ℂ) *
        𝓕 (f : Euclid d → ℂ) ξ)) =
      fun x => ∫ s in Set.Ioi (0 : ℝ), (c * s ^ (-(3:ℝ)/2)) •
        (𝓕⁻ (fun ξ : Euclid d =>
          (↑((Real.exp (-Real.pi / n * heatEnergy t ξ) *
            (1 - Real.exp (-s * heatEnergy t ξ))) ^ n) : ℂ) *
          𝓕 (f : Euclid d → ℂ) ξ)) x := by
  refine ⟨(normal n)⁻¹, inv_pos.mpr (normal_pos hn), ?_⟩
  intro d t ht f
  funext x
  have H := integral_integral_swap (f := kernel n t f x) (kernel_int hn ht f x)
  simp_rw [kernel_left hn ht f x, kernel_right] at H
  rw [Real.fourierInv_eq']
  exact H

end PilotLean.C.Heat

end
