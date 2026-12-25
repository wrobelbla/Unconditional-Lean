module

public import Unconditional.Scores
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

/-! Lebesgue density and uniform local square integrability of Gaussian
translations of Lᵖ functions. The bound here is allowed to depend on
dimension and radius. It is used only for existence of the integrals. -/
noncomputable section
namespace Unconditional.DoubleSum
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem product_density (v : ℝ≥0) (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 v) = volume.withDensity
      (fun x : Point d => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i))) := by
  apply Measure.pi_eq
  intro s hs
  let f := gaussianPDFReal 0 v
  have hf : Integrable f := integrable_gaussianPDFReal _ _
  have hn : ∀ x, 0 ≤ f x := gaussianPDFReal_nonneg _ _
  have hprod : Integrable (fun x : Point d => ∏ i, f (x i)) :=
    Integrable.fintype_prod (f := fun _ : Fin d => f) (fun _ => hf)
  have he (x : Point d) :
      (Set.univ.pi s).indicator (fun z : Point d => ∏ i, f (z i)) x =
      ∏ i, (s i).indicator f (x i) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ _)) _).symm
    rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i,hi⟩ := hx
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hh (i : Fin d) : gaussianReal 0 v (s i) = ENNReal.ofReal (∫ y, (s i).indicator f y) := by
    rw [integral_indicator (hs i), gaussianReal_of_var_ne_zero _ hv,
      withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_of_all _ hn)]
    rfl
  change (volume.withDensity (fun x : Point d => ENNReal.ofReal (∏ i, f (x i)))) _ = _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hprod.restrict
      (ae_of_all _ fun _ => prod_nonneg fun _ _ => hn _),
    ← integral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [he, hh]
  rw [integral_fintype_prod_volume_eq_prod (ι := (Fin d)) (E := fun _ => ℝ) (fun i => (s i).indicator f),
    ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => hn _) _

theorem score_density (d : ℕ) {R : ℝ} (hR : 0 < R) :
    scoreMeasure d R = volume.withDensity (fun x : Point d =>
      ENNReal.ofReal (R^d * Real.exp (-Real.pi * R^2 * ∑ i, x i ^ 2))) := by
  let v : ℝ≥0 := ⟨(R⁻¹)^2, sq_nonneg _⟩ * heatVariance
  have hv : 0 < v := mul_pos (show (0:ℝ) < (R⁻¹)^2 by positivity) heatVariance_pos
  have hpdf (x : ℝ) : gaussianPDFReal 0 v x = R * Real.exp (-Real.pi * R^2 * x^2) := by
    have hh := gaussianPDFReal_inv_mul (μ := 0) (v := heatVariance) (inv_ne_zero hR.ne') x
    rw [inv_inv, heat_density, mul_zero, abs_of_pos (inv_pos.mpr hR)] at hh
    change Real.exp _ = R⁻¹ * gaussianPDFReal 0 v x at hh
    rw [show -Real.pi * R^2 * x^2 = -Real.pi * (R*x)^2 by ring, hh,
      ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  change (Measure.pi fun _ : Fin d => gaussianReal 0 v) = _
  rw [product_density v hv.ne']
  congr 1
  funext x
  simp_rw [hpdf]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]

theorem score_bound (d : ℕ) {R : ℝ} (hR : 0 < R) :
    scoreMeasure d R ≤ ENNReal.ofReal (R^d) • volume := by
  rw [score_density d hR, ← withDensity_const]
  apply withDensity_mono
  apply ae_of_all
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _))

private theorem sub_preserving (x : Point d) :
    MeasurePreserving (fun z => x-z) volume volume := by
  simpa only [Function.comp_def, sub_eq_add_neg, add_comm] using
    (measurePreserving_add_right volume x).comp
      (Measure.measurePreserving_neg (volume : Measure (Point d)))

private theorem translated_le {R : ℝ} (hR : 0 < R) (x : Point d) :
    (scoreMeasure d R).map (fun z => x-z) ≤ ENNReal.ofReal (R^d) • volume := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply (sub_preserving x).measurable hA]
  apply le_trans ((score_bound d hR) _)
  rw [smul_apply, smul_apply, (sub_preserving x).measure_preimage hA.nullMeasurableSet]

theorem heat_localSq (d : ℕ) (R q : ℝ) (hR : 0 < R) (hq : 2 ≤ q)
    (f : Point d → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume) (x : Point d) :
    MemLp (fun z => f (x-z)) 2 (scoreMeasure d R) := by
  have hp : (2:ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  have ht := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (translated_le hR x)
  exact (ht.comp_measurePreserving (f := fun z => x-z)
    (μ := scoreMeasure d R) ⟨(sub_preserving x).measurable,rfl⟩).mono_exponent hp

theorem translated_bound (d : ℕ) (R q : ℝ) (hR : 0 < R) (hq : 2 ≤ q)
    (f : Point d → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : Point d, eLpNorm (fun z => f (x-z)) 2 (scoreMeasure d R) ≤ C := by
  have hp : (2:ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  let ν : Measure (Point d) := ENNReal.ofReal (R^d) • volume
  have hf' : MemLp f (ENNReal.ofReal q) ν := hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨_, hf'.eLpNorm_lt_top.ne, ?_⟩
  intro x
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_
  have h := (hf'.mono_measure (translated_le hR x)).aestronglyMeasurable
  refine le_trans ?_ (eLpNorm_mono_measure _ (translated_le hR x))
  exact le_of_eq (eLpNorm_comp_measurePreserving h
    (f := fun z => x-z) (μ := scoreMeasure d R) ⟨(sub_preserving x).measurable,rfl⟩)

theorem heat_productSq (d : ℕ) (R q : ℝ) (hR : 0 < R) (hq : 2 ≤ q)
    (f : Point d → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume)
    (x : Point d) (μ : Measure (Point d)) (hμ : IsProbabilityMeasure μ) :
    MemLp (fun z => f (x-(z.1+z.2))) 2 (μ.prod (scoreMeasure d R)) := by
  let : IsProbabilityMeasure μ := hμ
  let F := fun z : Point d × Point d => x-(z.1+z.2)
  have hm : Measurable F := measurable_const.sub (measurable_fst.add measurable_snd)
  let ν : Measure (Point d) := ENNReal.ofReal (R^d) • volume
  have hh : (μ.prod (scoreMeasure d R)).map F ≤ ν := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.map_apply hm hA, Measure.prod_apply (hA.preimage hm)]
    apply le_trans (b := ∫⁻ _ : Point d, ν A ∂μ) _ (by simp)
    apply lintegral_mono
    intro y
    have hz := translated_le hR (x-y) A
    rw [Measure.map_apply (sub_preserving _).measurable hA] at hz
    simpa only [Set.preimage_preimage, F, Function.comp_def, sub_add_eq_sub_sub] using hz
  have hp : (2:ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  have ht := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hh
  exact (ht.comp_measurePreserving (f := F)
    (μ := μ.prod (scoreMeasure d R)) ⟨hm,rfl⟩).mono_exponent hp

end Unconditional.DoubleSum
