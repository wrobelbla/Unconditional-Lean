module

public import Unconditional.ContractMoments

@[expose] public section

noncomputable section
namespace Unconditional.DoubleSum
open MeasureTheory Finset Filter
open scoped ENNReal

variable {d : ℕ}

abbrev index (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 ^ k : ℕ) : ℝ)
abbrev row (d : ℕ) := Fin d → Point d → ℝ

/-- Bourgain's Lemma 7, in §5 notation, with the terminal power sum. -/
def BourgainLemmaSeven : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
    ∀ h : row d, (∀ i ∈ s, MemLp (h i) (index k) volume) → (∀ i ∈ s, ∀ x, 0 ≤ h i x) →
    eLpNorm (fun x => ∑ i ∈ s, full (s.erase i) t (h i) x) (index k) volume ≤
      ENNReal.ofReal C *
       ((∑ j ∈ range k, (eLpNorm (full s t (fun y => ∑ i ∈ s, (h i y) ^ (2^j : ℕ)))
            (index k / index j) volume) ^ (((2^j : ℕ) : ℝ)⁻¹)) +
        (∑ i ∈ s, eLpNorm (h i) (index k) volume ^ (2^k : ℕ)) ^ (((2^k : ℕ) : ℝ)⁻¹))

private theorem jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    ‖∫ z, g z ∂μ‖ ^ 2 ≤ ∫ z, ‖g z‖ ^ 2 ∂μ := by
  simpa using integral_bessel ({()} : Finset Unit) g (fun _ _ => 1) 1 hg
    (fun _ _ => memLp_const _) (fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ _ => by simp)

private theorem jensen_line (s : Finset (Fin d)) {t q : ℝ} (ht : 0 < t) (hq : 2 ≤ q)
    {g : Point d → ℂ} (hg : MemLp g (ENNReal.ofReal q) volume) :
    AEStronglyMeasurable (smoothOther s t g) volume ∧
    ∀ᵐ x ∂volume, ‖smoothOther s t g x‖ ^ 2 ≤ full s t (fun y => ‖g y‖ ^ 2) x := by
  obtain ⟨μ,hμ,h,_⟩ := smoothOther_probability s ht
  let : IsProbabilityMeasure μ := hμ
  have he (f : Point d → ℝ) (x : Point d) :
      full s t f x = ∫ y, f (x-y) ∂μ := by
    apply Complex.ofReal_injective
    rw [full, ← integral_complex_ofReal, ← integral_complex_ofReal]
    simpa only [smoothOther, Complex.real_smul, Complex.ofReal_mul] using
      h (fun y => (f y : ℂ)) x
  have hq' : 0 < q := by linarith
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  have hF := (random_translation (μ := μ) hq' hg measurable_id).1
  constructor
  · rw [show smoothOther s t g = (fun x => ∫ y, g (x-y) ∂μ) from funext (h _)]
    exact hF.aestronglyMeasurable.integral_prod_right'
  filter_upwards [memLp_slices_ae hq' hF] with x hx
  rw [h,he]
  exact jensen (hx.mono_exponent hq2)

private theorem norm_sq {F : Type*} [NormedAddCommGroup F] (g : Point d → F) (k : ℕ)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x => ‖g x‖ ^ 2) (index k) volume =
      eLpNorm g (ENNReal.ofReal (dy k)) volume ^ 2 := by
  have he : index k * ENNReal.ofReal 2 = ENNReal.ofReal (dy k) := by
    rw [index, ← ENNReal.ofReal_mul (by positivity), dy, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  simpa only [Real.rpow_two, he, ENNReal.rpow_two] using
    (eLpNorm_norm_rpow (μ := volume) (p := index k) g hg (by norm_num : (0 : ℝ) < 2))

private theorem norm_tail (g : Point d → ℂ) (k : ℕ)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (moment (2^k) g) 1 volume =
      eLpNorm g (ENNReal.ofReal (dy k)) volume ^ (2 * 2^k : ℕ) := by
  let p := (2 * 2^k : ℕ)
  simpa only [ENNReal.rpow_natCast, Real.rpow_natCast, one_mul, dy, p, moment] using!
    (eLpNorm_norm_rpow (μ := volume) (p := 1) g hg (by positivity : 0 < (p : ℝ)))


private theorem mass_real {f : Point d → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    eLpNorm f 1 volume = ENNReal.ofReal (∫ x, f x) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn)]
  simp_rw [← ofReal_norm, Real.norm_of_nonneg (hn _)]

private theorem mass_single (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t)
    {f : Point d → ℝ} (hf : Integrable f) :
    Integrable (full s t f) ∧ (∫ x, full s t f x) = ∫ x, f x := by
  obtain ⟨μ,hμ,h⟩ := full_probability s ht
  let : IsProbabilityMeasure μ := hμ
  have ha := (random_translation (μ := μ) one_pos (f := fun x => (f x : ℂ))
    (by rw [ENNReal.ofReal_one]; exact (memLp_one_iff_integrable.mpr hf).ofReal) measurable_id).1
  rw [ENNReal.ofReal_one,memLp_one_iff_integrable] at ha
  have hi : Integrable (fun z : Point d × Point d => f (z.1 - z.2)) (volume.prod μ) := by
    simpa only [id_eq, Complex.ofReal_re] using! ha.re
  rw [show full s t f = fun x => ∫ y, f (x-y) ∂μ from funext (h _)]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun x y => f (x-y)) hi]
  simp [integral_sub_right_eq_self]

private theorem mass_sum (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t)
    (f : row d) (hf : ∀ i ∈ s, Integrable (f i)) (hn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    eLpNorm (fun x => ∑ i ∈ s, full s t (f i) x) 1 volume =
      ∑ i ∈ s, eLpNorm (f i) 1 volume := by
  have hi (i) (h : i ∈ s) := (mass_single s ht (hf i h)).1
  have hnon (x : Point d) : 0 ≤ ∑ i ∈ s, full s t (f i) x := by
    exact sum_nonneg fun i h => integral_nonneg fun _ => mul_nonneg
      (prod_nonneg fun _ _ => varphi_nonneg ht _) (hn i h _)
  rw [mass_real (integrable_finsetSum s hi) hnon, integral_finsetSum _ hi,
      ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro i h
    rw [(mass_single s ht (hf i h)).2, mass_real (hf i h) (hn i h)]
  intro i h
  rw [(mass_single s ht (hf i h)).2]
  exact integral_nonneg (hn i h)


private theorem index_div (j k : ℕ) :
    pIndex (dy k) (2^j) = index k / index j := by
  simp only [pIndex, dy, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0), ENNReal.ofReal_div_of_pos (by positivity)]

private theorem root_le {B X : ℝ≥0∞} (m : ℕ) (hm : 0 < m) (h : X ≤ B ^ (2*m)) :
    X ^ ((m : ℝ)⁻¹) ≤ B ^ 2 := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  refine (ENNReal.rpow_le_rpow h (by positivity : 0 ≤ (m : ℝ)⁻¹)).trans_eq ?_
  rw [pow_mul, ← ENNReal.rpow_natCast_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

private theorem tail_equiv (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t)
    (k : ℕ) (g : Column d) (hg : InputsAt s (dy k) g) :
    (∑ i ∈ s, eLpNorm (fun x => ‖g i x‖ ^ 2) (index k) volume ^ (2^k : ℕ)) =
    eLpNorm (sumMom s (full s t) (2^k) g) (pIndex (dy k) (2^k)) volume := by
  have hi (i) (h : i ∈ s) : Integrable (moment (2^k) (g i)) := by
    apply memLp_one_iff_integrable.mp
    unfold MemLp
    rw [norm_tail _ _ (hg i h).aestronglyMeasurable]
    exact ENNReal.pow_lt_top (hg _ h).eLpNorm_lt_top
  have hp : pIndex (dy k) (2^k) = 1 := by
    rw [pIndex, show ((2*2^k : ℕ) : ℝ) = dy k from rfl, div_self, ENNReal.ofReal_one]
    unfold dy
    positivity
  unfold sumMom
  rw [hp, mass_sum s ht (fun i => moment (2^k) (g i)) hi
    (fun _ _ _ => pow_nonneg (norm_nonneg _) _)]
  exact sum_congr rfl fun i h => by
    rw [norm_tail _ _ (hg i h).aestronglyMeasurable,
      norm_sq _ _ (hg i h).aestronglyMeasurable, pow_mul]

private theorem jensen_col (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t)
    (k : ℕ) (g : Column d) (hg : InputsAt s (dy k) g) :
    AEStronglyMeasurable (squareFn s (smooth s t g)) volume ∧
    size s (dy k) (smooth s t g) ^ 2 ≤
      eLpNorm (fun x => ∑ i ∈ s, full (s.erase i) t (fun y => ‖g i y‖ ^ 2) x) (index k) volume := by
  have hq : (2:ℝ) ≤ dy k := by
    unfold dy
    exact_mod_cast (show 2 ≤ 2 * 2 ^ k from Nat.le_mul_of_pos_right _ (by positivity))
  have hl (i) (h : i ∈ s) := jensen_line (s.erase i) ht hq (hg i h)
  have hm : AEStronglyMeasurable (squareFn s (smooth s t g)) volume := by
    apply Real.continuous_sqrt.comp_aestronglyMeasurable
    exact Finset.aestronglyMeasurable_fun_sum s fun i h => (hl i h).1.norm.pow 2
  refine ⟨hm, ?_⟩
  rw [size, ← norm_sq _ _ hm]
  refine eLpNorm_mono_ae ?_ ?_
  · exact hm.norm.pow 2
  have hu := (ae_ball_iff s.countable_toSet).mpr (fun i h => (hl i h).2)
  filter_upwards [hu] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), squareFn, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.norm_eq_abs]
  exact (sum_le_sum fun i hi => hx i hi).trans (le_abs_self _)


private theorem moment_integrable {μ : Measure (Point d)} [IsProbabilityMeasure μ]
    {g : Point d → ℂ} {k m : ℕ} (hm : 0 < m) (hm' : m ≤ 2^k)
    (hg : MemLp g (ENNReal.ofReal (dy k)) μ) :
    Integrable (moment m g) μ := by
  let p := 2*m
  have hp : (0:ℝ) < p := by dsimp [p]; positivity
  have hle : (p:ℝ) ≤ dy k := by
    unfold dy
    exact_mod_cast Nat.mul_le_mul_left 2 hm'
  have hu := hg.mono_exponent (ENNReal.ofReal_le_ofReal hle)
  apply memLp_one_iff_integrable.mp
  have he := eLpNorm_norm_rpow (μ := μ) (p := 1) g hg.aestronglyMeasurable hp
  rw [one_mul, ENNReal.rpow_natCast] at he
  simp only [Real.rpow_natCast] at he
  exact he.trans_lt (ENNReal.pow_lt_top hu.eLpNorm_lt_top)

private theorem full_sum_mom (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t)
    (k : ℕ) (g : Column d) (hg : InputsAt s (dy k) g) (m : ℕ)
    (hm : 0 < m) (hm' : m ≤ 2^k) :
    full s t (fun y => ∑ i ∈ s, moment m (g i) y) =ᵐ[volume] sumMom s (full s t) m g := by
  obtain ⟨μ,hμ,h⟩ := full_probability s ht
  let : IsProbabilityMeasure μ := hμ
  have hp : 0 < dy k := by unfold dy; positivity
  have hi : ∀ᵐ x ∂volume, ∀ i ∈ s, Integrable (fun y => moment m (g i) (x-y)) μ := by
    refine (ae_ball_iff s.countable_toSet).mpr ?_
    intro i hi
    have hu := (random_translation (μ := μ) hp (hg i hi) measurable_id).1
    filter_upwards [memLp_slices_ae hp hu] with x hx
    exact moment_integrable hm hm' hx
  filter_upwards [hi] with x hx
  simp only [h, sumMom]
  exact integral_finsetSum s (f := fun i y => moment m (g i) (x-y)) hx

private theorem sum_roots (k : ℕ) {C : ℝ} (hC : 0 < C) (y : ℕ → ℝ≥0∞)
    (z B X : ℝ≥0∞) (hy : ∀ j ∈ range k, y j ≤ B ^ 2) (hz : z ≤ B ^ 2)
    (hX : X^2 ≤ ENNReal.ofReal C * ((∑ j ∈ range k, y j) + z)) :
    X ≤ ENNReal.ofReal (Real.sqrt (C * ((k:ℝ)+1))) * B := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity)
    (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_one, mul_assoc]
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  rw [add_mul, one_mul]
  have hs := sum_le_sum hy
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  exact add_le_add hs hz

/-- The moment-majorant estimate follows from the literal double sum
inequality. This also accounts for the terminal moment by mass preservation. -/
theorem doubleSum_of_bourgain (H : BourgainLemmaSeven) : BourgainDoubleSum := by
  intro k
  obtain ⟨C,hC,h⟩ := H k
  refine ⟨Real.sqrt (C * ((k:ℝ)+1)), by positivity, ?_⟩
  intro d s t ht ht' g hg B hB
  let f : row d := fun i x => ‖g i x‖ ^ 2
  have hf (i) (hi : i ∈ s) : MemLp (f i) (index k) volume := by
    unfold MemLp
    rw [show f i = (fun x => ‖g i x‖ ^ 2) from rfl, norm_sq _ _ (hg i hi).aestronglyMeasurable]
    exact ENNReal.pow_lt_top (hg _ hi).eLpNorm_lt_top
  obtain ⟨hm,hj⟩ := jensen_col s ht k g hg
  have he := h d s t ht ht' f hf (fun _ _ _ => sq_nonneg _)
  refine ⟨hm, sum_roots k hC _ _ B _ ?_ ?_ (hj.trans he)⟩
  · intro j hJ
    have hu := hB (2^j) (Nat.succ_le_of_lt (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (mem_range.mp hJ).le)
    rw [index_div] at hu
    apply root_le (2^j) (by positivity)
    have hlin := full_sum_mom s ht k g hg (2^j) (by positivity)
      (Nat.pow_le_pow_right (by norm_num) (mem_range.mp hJ).le)
    rw [← eLpNorm_congr_ae hlin] at hu
    simpa only [f, moment, pow_mul] using hu
  · apply root_le (2^k) (by positivity)
    unfold f
    rw [tail_equiv s ht k g hg]
    exact hB (2^k) (Nat.succ_le_of_lt (by positivity)) le_rfl

end Unconditional.DoubleSum
