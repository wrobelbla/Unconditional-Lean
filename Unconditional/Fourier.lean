module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Real
namespace Unconditional
noncomputable section

/-!
# Frequency decomposition (Section 3)

The constants are independent of the ambient dimension. The variable `M` stands
for the modulus of the Fourier multiplier. The estimates on coordinate
subsets do not restrict frequencies outside those subsets.
-/

variable {d : ℕ}

/-- The product estimate of Proposition 3.3 from the estimate by the sum of
central sections and the Bobkov–Nazarov bound on their volumes. -/
theorem inverse_product_of_sections (ξ : Fin d → ℝ) (M D : ℝ)
    (I : Finset (Fin d)) (sectionVol : Finset (Fin d) → ℝ)
    (hD : 0 ≤ D)
    (hsection : ∀ J ⊆ I, sectionVol J ≤ D ^ J.card)
    (hexpansion : M ≤ (2 / π) ^ I.card * ∑ J ∈ I.powerset,
      sectionVol J * ∏ i ∈ J, (2 / |ξ i|)) :
    M ≤ ∏ i ∈ I, (2 / π + 2 * D / |ξ i|) := by
  have hp : (2 : ℝ) / π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [pi_gt_three])
  calc
    M ≤ _ := hexpansion
    _ ≤ (2 / π) ^ I.card * ∑ J ∈ I.powerset, ∏ i ∈ J, (D * (2 / |ξ i|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro J hJ
      rw [prod_mul_distrib, prod_const]
      exact mul_le_mul_of_nonneg_right (hsection J (mem_powerset.mp hJ))
        (prod_nonneg fun _ _ => by positivity)
    _ = ∏ i ∈ I, (2 / π * (1 + D * (2 / |ξ i|))) := by
      rw [prod_mul_distrib, prod_const, prod_one_add]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      rw [mul_add, mul_one]
      apply add_le_add (le_refl _)
      exact (mul_le_of_le_one_left (show 0 ≤ D * (2 / |ξ i|) by positivity) hp).trans_eq (by ring)

/-- Theorem 3.1 from Propositions 3.2 and 3.3. Instead of taking the
geometric mean, retain the bound for the larger half of the energy. -/
theorem multiplier_decay (ξ : Fin d → ℝ) (M A C₀ C c : ℝ)
    (hA : 1 ≤ A) (hC₀ : 0 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hgap : 2 / π + C₀ / A < 1)
    (hlow : ∀ I : Finset (Fin d), (∀ i ∈ I, |ξ i| ≤ A) →
      M ≤ C * exp (-c * ∑ i ∈ I, ξ i ^ 2))
    (hhigh : ∀ I : Finset (Fin d), (∀ i ∈ I, ξ i ≠ 0) →
      M ≤ ∏ i ∈ I, (2 / π + C₀ / |ξ i|)) :
    M ≤ C * exp (-(min c (1 - (2 / π + C₀ / A)) / 2) * ∑ i, min 1 (ξ i ^ 2)) := by
  let L := univ.filter (fun i => |ξ i| ≤ A)
  let e := fun i => min 1 (ξ i ^ 2)
  let b := 1 - (2 / π + C₀ / A)
  let k := min c b
  have hAp : 0 < A := by linarith
  have hCp : 0 ≤ C := by linarith
  have hbp : 0 < b := sub_pos.mpr hgap
  have hkp : 0 < k := lt_min hc hbp
  have he : ∀ i, 0 ≤ e i := fun i => le_min zero_le_one (sq_nonneg _)
  have heL : 0 ≤ ∑ i ∈ L, e i := sum_nonneg fun i _ => he i
  have heH : 0 ≤ ∑ i ∈ Lᶜ, e i := sum_nonneg fun i _ => he i
  change M ≤ C * exp (-(k / 2) * ∑ i, e i)
  rw [← sum_add_sum_compl L]
  rcases le_total (∑ i ∈ Lᶜ, e i) (∑ i ∈ L, e i) with h | h
  · apply (hlow L (fun _ hi => (mem_filter.mp hi).2)).trans
    apply mul_le_mul_of_nonneg_left _ hCp
    apply exp_le_exp.mpr
    have h₁ : k * (∑ i ∈ L, e i) ≤ c * ∑ i ∈ L, ξ i ^ 2 :=
      mul_le_mul (min_le_left _ _) (sum_le_sum fun i _ => min_le_right _ _) heL hc.le
    linarith [mul_le_mul_of_nonneg_left h hkp.le]
  · have hH : ∀ i ∈ Lᶜ, A < |ξ i| := by
      intro i hi
      exact lt_of_not_ge (fun hle => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, hle⟩))
    apply (hhigh Lᶜ (fun i hi => abs_pos.mp (hAp.trans (hH i hi)))).trans
    calc
      _ ≤ ∏ i ∈ Lᶜ, exp (-b * e i) := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        intro i hi
        have h₁ := div_le_div_of_nonneg_left hC₀ hAp (hH i hi).le
        have h₂ : b * e i ≤ b := mul_le_of_le_one_right hbp.le (min_le_left _ _)
        apply le_trans _ (add_one_le_exp _)
        rw [neg_mul]
        apply le_trans (add_le_add (le_refl _) h₁)
        apply le_trans _ (add_le_add (neg_le_neg h₂) (le_refl _))
        unfold b
        exact le_of_eq (by ring)
      _ = exp (-b * ∑ i ∈ Lᶜ, e i) := by rw [mul_sum, exp_sum]
      _ ≤ exp (-(k / 2) * ((∑ i ∈ L, e i) + ∑ i ∈ Lᶜ, e i)) := by
        apply exp_le_exp.mpr
        have h₁ : k ≤ b := min_le_right _ _
        rw [neg_mul, neg_mul]
        apply neg_le_neg
        apply le_trans _ (mul_le_mul_of_nonneg_right h₁ heH)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hkp.le
        linarith only [h]
      _ ≤ _ := le_mul_of_one_le_left (exp_pos _).le hC

/-- A single choice of the splitting threshold works for every dimension. -/
theorem exists_frequency_threshold {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ A : ℝ, 1 ≤ A ∧ 2 / π + C₀ / A < 1 := by
  refine ⟨1 + 3 * C₀, by linarith, ?_⟩
  have h₁ : (2 : ℝ) / π < 2 / 3 := by
    rw [div_lt_div_iff₀ pi_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [pi_gt_three]
  have h₂ : C₀ / (1 + 3 * C₀) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    linarith
  linarith

open MeasureTheory

section Moment

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def hit (s : Set X) (x : X) : ℝ := s.indicator (fun _ => (1 : ℝ)) x

omit [MeasurableSpace X] in
theorem hit_nonneg (s : Set X) (x : X) : 0 ≤ hit s x := by
  by_cases h : x ∈ s <;> simp [hit, h]

omit [MeasurableSpace X] in
theorem hit_prod (S : Fin d → Set X) (J : Finset (Fin d)) (x : X) :
    ∏ i ∈ J, hit (S i) x = hit (⋂ i ∈ J, S i) x := by
  by_cases h : ∀ i ∈ J, x ∈ S i
  · have hx : x ∈ ⋂ i ∈ J, S i := by simpa only [Set.mem_iInter] using h
    rw [show hit (⋂ i ∈ J, S i) x = 1 by simp [hit, hx]]
    exact prod_eq_one fun i hi => by simp [hit, h i hi]
  · have hx : x ∉ ⋂ i ∈ J, S i := by simpa only [Set.mem_iInter] using h
    push Not at h
    obtain ⟨i, hi, hxi⟩ := h
    rw [show hit (⋂ i ∈ J, S i) x = 0 by simp [hit, hx]]
    exact prod_eq_zero hi (by simp [hit, hxi])

private def moment (S : Fin d → Set X) (w : Fin d → ℝ)
    (I : Finset (Fin d)) (a : ℝ) (x : X) : ℝ :=
  exp (-a * ∑ i ∈ I, w i) * ∏ i ∈ I, (1 + w i * hit (S i) x)


private theorem moment_bound (S : Fin d → Set X) (w : Fin d → ℝ)
    (I : Finset (Fin d)) (a : ℝ) (ha : 0 ≤ a)
    (hS : ∀ i, MeasurableSet (S i)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hBN : ∀ J ⊆ I, μ.real (⋂ i ∈ J, S i) ≤ a ^ J.card) :
    Integrable (moment S w I a) μ ∧ (∫ x, moment S w I a x ∂μ) ≤ 1 := by
  let T (J : Finset (Fin d)) := ⋂ i ∈ J, S i
  have hT (J : Finset (Fin d)) : MeasurableSet (T J) :=
    J.measurableSet_biInter fun i _ => hS i
  let f (J : Finset (Fin d)) (x : X) := (∏ i ∈ J, w i) * hit (T J) x
  have hf (J : Finset (Fin d)) (_ : J ∈ I.powerset) : Integrable (f J) μ :=
    ((integrable_const (1 : ℝ)).indicator (hT J)).const_mul _
  have hid : moment S w I a =
      fun x => exp (-a * ∑ i ∈ I, w i) * ∑ J ∈ I.powerset, f J x := by
    funext x
    unfold moment
    rw [prod_one_add]
    simp only [prod_mul_distrib, hit_prod, f, T]
  rw [hid]
  refine ⟨(integrable_finsetSum _ hf).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hf]
  calc
    _ ≤ exp (-a * ∑ i ∈ I, w i) * ∑ J ∈ I.powerset, ∏ i ∈ J, (w i * a) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply sum_le_sum
      intro J hJ
      have hJI := mem_powerset.mp hJ
      unfold f
      rw [integral_const_mul, prod_mul_distrib, prod_const]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i hi => hw i (hJI hi))
      exact (integral_indicator_one (μ := μ) (hT J)).le.trans (hBN J hJI)
    _ = exp (-a * ∑ i ∈ I, w i) * ∏ i ∈ I, (1 + w i * a) := by rw [prod_one_add]
    _ ≤ exp (-a * ∑ i ∈ I, w i) * exp (a * ∑ i ∈ I, w i) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [mul_sum, exp_sum]
      apply prod_le_prod₀
      · intro i hi
        have := hw i hi
        positivity
      · intro i _
        rw [add_comm, mul_comm]
        exact add_one_le_exp _
    _ = 1 := by rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]

private lemma exp_small {w δ : ℝ} (hw : 0 ≤ w) (hs : w ≤ δ) :
    exp ((1 - δ) * w) ≤ 1 + w := by
  let z := (1 - δ) * w
  have hh : 1 ≤ (1 + w) * (-z + 1) := by
    unfold z
    have hδ : 0 ≤ δ := hw.trans hs
    nlinarith [mul_le_mul_of_nonneg_right hs hw, mul_nonneg hδ (sq_nonneg w)]
  have he := hh.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul] at he
  exact he

omit [MeasurableSpace X] in
private theorem factor_bound (s t : Set X) (x : X) (f w δ : ℝ)
    (hw : 0 ≤ w) (hs : w ≤ δ) (hf : 0 ≤ f) (hf₁ : f ≤ 1)
    (hgood : x ∉ s → x ∉ t → f ≤ exp (-w)) :
    f ^ 2 * exp ((1 - δ) * w) ≤ (1 + w * hit s x) * (1 + w * hit t x) := by
  have hbad : f ^ 2 * exp ((1 - δ) * w) ≤ 1 + w :=
    (mul_le_of_le_one_left (exp_pos _).le (by nlinarith : f ^ 2 ≤ 1)).trans (exp_small hw hs)
  by_cases h : x ∈ s
  · rw [show hit s x = 1 by simp [hit, h], mul_one]
    exact hbad.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (mul_nonneg hw (hit_nonneg _ _))))
  by_cases k : x ∈ t
  · simp only [hit, Set.indicator_of_notMem h, Set.indicator_of_mem k, mul_zero,
      add_zero, one_mul, mul_one]
    exact hbad
  simp only [hit, Set.indicator_of_notMem h, Set.indicator_of_notMem k, mul_zero, add_zero, mul_one]
  have hδ := hw.trans hs
  calc
    _ ≤ exp (-w) * exp ((1 - δ) * w) :=
      mul_le_mul_of_nonneg_right ((show f ^ 2 ≤ f by nlinarith).trans (hgood h k)) (exp_pos _).le
    _ ≤ 1 := by rw [← exp_add, exp_le_one_iff]; nlinarith
private theorem am_gm_bound {z f g k a b W : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : z ^ 2 * exp (k * W) ≤ f * g) :
    z ≤ exp (-((k - a - b) / 2) * W) * ((exp (-a * W) * f + exp (-b * W) * g) / 2) := by
  let t := -((k - a - b) / 2) * W
  let A := exp (-a * W) * f
  let B := exp (-b * W) * g
  have hh : z ^ 2 ≤ (exp t * ((A + B) / 2)) ^ 2 := by
    calc
      _ = exp (-(k * W)) * (z ^ 2 * exp (k * W)) := by
        rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ ≤ exp (-(k * W)) * (f * g) := mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = exp t ^ 2 * (A * B) := by
        dsimp [A, B]
        rw [← mul_mul_mul_comm (exp (-a * W)) (exp (-b * W)) f g,
          ← mul_assoc (exp t ^ 2), sq, ← exp_add, ← exp_add, ← exp_add]
        congr 2
        unfold t
        ring
      _ ≤ exp t ^ 2 * ((A + B) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A - B)]) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have hpos : 0 ≤ exp t * ((A + B) / 2) := by unfold A B; positivity
  change z ≤ exp t * ((A + B) / 2)
  nlinarith

/-- Two families of exceptional events. Only intersections *within* each
family are used. No independence of the families or coordinates is assumed. -/
theorem integral_product_decay (S T : Fin d → Set X) (w : Fin d → ℝ)
    (I : Finset (Fin d)) (a b δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ i, MeasurableSet (S i)) (hT : ∀ i, MeasurableSet (T i))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hwδ : ∀ i ∈ I, w i ≤ δ)
    (hs : ∀ J ⊆ I, μ.real (⋂ i ∈ J, S i) ≤ a ^ J.card)
    (ht : ∀ J ⊆ I, μ.real (⋂ i ∈ J, T i) ≤ b ^ J.card)
    (f : Fin d → X → ℝ) (hf : ∀ i ∈ I, ∀ x, 0 ≤ f i x)
    (hf₁ : ∀ i ∈ I, ∀ x, f i x ≤ 1)
    (hgood : ∀ i ∈ I, ∀ x, x ∉ S i → x ∉ T i → f i x ≤ exp (-w i)) :
    (∫ x, ∏ i ∈ I, f i x ∂μ) ≤ exp (-((1 - δ - a - b) / 2) * ∑ i ∈ I, w i) := by
  let E := exp (-((1 - δ - a - b) / 2) * ∑ i ∈ I, w i)
  obtain ⟨hSi, hSb⟩ := moment_bound S w I a ha hS hw hs
  obtain ⟨hTi, hTb⟩ := moment_bound T w I b hb hT hw ht
  calc
    _ ≤ ∫ x, E * ((moment S w I a x + moment T w I b x) / 2) ∂μ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x => prod_nonneg fun i hi => hf i hi x
      · exact ((hSi.add hTi).div_const _).const_mul _
      apply Filter.Eventually.of_forall
      intro x
      have h₁ (U : Fin d → Set X) :
          0 ≤ ∏ i ∈ I, (1 + w i * hit (U i) x) :=
        prod_nonneg fun i hi => add_nonneg zero_le_one (mul_nonneg (hw i hi) (hit_nonneg _ _))
      apply am_gm_bound (a := a) (b := b) (k := 1 - δ) (W := ∑ i ∈ I, w i) (h₁ S) (h₁ T)
      rw [mul_sum, exp_sum, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => by positivity) fun i hi =>
        factor_bound (S i) (T i) x (f i x) (w i) δ (hw i hi) (hwδ i hi) (hf i hi x)
          (hf₁ i hi x) (hgood i hi x)
    _ ≤ E := by
      rw [integral_const_mul, integral_div, integral_add hSi hTi]
      apply mul_le_of_le_one_right (exp_pos _).le
      linarith


/-- Integrating products of shifted indicators only needs intersection
bounds for the corresponding events. -/
theorem cutoff_product_bound (S : Fin d → Set X) (I : Finset (Fin d))
    (q : ℝ) (hq : 0 ≤ q) (a : Fin d → ℝ)
    (hS : ∀ i, MeasurableSet (S i))
    (hBN : ∀ J ⊆ I, μ.real (⋂ i ∈ J, S i) ≤ ∏ i ∈ J, a i) :
    (∫ x, ∏ i ∈ I, (q + hit (S i) x) ∂μ) ≤ ∏ i ∈ I, (q + a i) := by
  let T (J : Finset (Fin d)) := ⋂ i ∈ J, S i
  have hT (J : Finset (Fin d)) : MeasurableSet (T J) :=
    J.measurableSet_biInter fun i _ => hS i
  let f (J : Finset (Fin d)) (x : X) := hit (T J) x * q ^ (I \ J).card
  have hf (J : Finset (Fin d)) (_ : J ∈ I.powerset) : Integrable (f J) μ :=
    ((integrable_const (1 : ℝ)).indicator (hT J)).mul_const _
  have hid : (fun x => ∏ i ∈ I, (q + hit (S i) x)) =
      fun x => ∑ J ∈ I.powerset, f J x := by
    funext x
    simp only [add_comm q, prod_add, hit_prod, prod_const, f, T]
  rw [hid, integral_finsetSum _ hf]
  simp only [add_comm q, prod_add, prod_const]
  apply sum_le_sum
  intro J hJ
  unfold f
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (integral_indicator_one (μ := μ) (hT J)).le.trans (hBN J (mem_powerset.mp hJ))

end Moment

private theorem moderate_cosine (A u t ξ y : ℝ) (hA : 1 ≤ A)
    (hu : 0 < u) (ht : t ≤ 8 * u ^ 2) (hξ : |ξ| ≤ A)
    (hy : u < |y|) (hyl : |y| < (10 * A)⁻¹) :
    |cos (2 * π * ξ * y)| ≤ exp (-(t * ξ ^ 2)) := by
  have hAp : 0 < A := by linarith
  have hπ := pi_pos
  have hxy : |ξ| * |y| ≤ (1 : ℝ) / 10 := by
    refine (mul_le_mul hξ hyl.le (abs_nonneg _) hAp.le).trans_eq ?_
    field_simp
  have hx : |2 * π * ξ * y| ≤ π / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 2 * π by positivity), mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hxy hπ.le]
  have hpos := cos_nonneg_of_mem_Icc (x := 2 * π * ξ * y) (abs_le.mp hx)
  rw [abs_of_nonneg hpos]
  apply (cos_le_one_sub_mul_cos_sq (hx.trans (by linarith))).trans
  apply le_trans _ (add_one_le_exp _)
  have he : 2 / π ^ 2 * (2 * π * ξ * y) ^ 2 = 8 * y ^ 2 * ξ ^ 2 := by
    field_simp
    ring
  rw [he]
  have hsq : u ^ 2 ≤ y ^ 2 := by nlinarith [sq_abs y]
  have ht' : t ≤ 8 * y ^ 2 := by linarith
  linarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg ξ)]

/-- Proposition 3.2 from the two distributional estimates and the cosine
representation. A direct exponential-moment proof yields prefactor one.
The choices of `a, b, t, δ` in `bounded_frequency_parameters` make the
coefficient of the energy strictly positive. -/
theorem bounded_frequencies {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (Y : Fin d → X → ℝ) (hY : ∀ i, Measurable (Y i))
    (ξ : Fin d → ℝ) (I : Finset (Fin d)) (A u a b t δ : ℝ)
    (hA : 1 ≤ A) (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (ht₁ : t ≤ 8 * u ^ 2) (ht₂ : t * A ^ 2 ≤ δ) (hξ : ∀ i ∈ I, |ξ i| ≤ A)
    (hs : ∀ J ⊆ I, μ.real (⋂ i ∈ J, {x | |Y i x| ≤ u}) ≤ a ^ J.card)
    (hl : ∀ J ⊆ I, μ.real (⋂ i ∈ J, {x | (10 * A)⁻¹ ≤ |Y i x|}) ≤ b ^ J.card) :
    (∫ x, ∏ i ∈ I, |cos (2 * π * ξ i * Y i x)| ∂μ) ≤
      exp (-((1 - δ - a - b) / 2 * t) * ∑ i ∈ I, ξ i ^ 2) := by
  rw [← neg_mul ((1 - δ - a - b) / 2), mul_assoc (-((1 - δ - a - b) / 2)), mul_sum]
  apply integral_product_decay (fun i => {x | |Y i x| ≤ u})
    (fun i => {x | (10 * A)⁻¹ ≤ |Y i x|}) (fun i => t * ξ i ^ 2) I a b δ ha hb
    (fun i => measurableSet_le (continuous_abs.measurable.comp (hY i)) measurable_const)
    (fun i => measurableSet_le measurable_const (continuous_abs.measurable.comp (hY i)))
    (fun _ _ => by positivity) _ hs hl (fun i x => |cos (2 * π * ξ i * Y i x)|)
    (fun _ _ _ => abs_nonneg _) (fun _ _ _ => abs_cos_le_one _)
  · intro i hi x hs' hl'
    exact moderate_cosine A u t (ξ i) (Y i x) hA hu ht₁ (hξ i hi)
      (lt_of_not_ge hs') (lt_of_not_ge hl')
  · intro i hi
    apply le_trans _ ht₂
    apply mul_le_mul_of_nonneg_left _ ht
    nlinarith [sq_abs (ξ i), hξ i hi, abs_nonneg (ξ i)]

/-- The constants use only the frequency threshold, the central-section
constant and the one-coordinate large-deviation factor. -/
theorem bounded_frequency_parameters (A D b : ℝ) (hA : 1 ≤ A) (hD : 0 < D)
    (hb : b < 1) :
    ∃ u t δ : ℝ, 0 < u ∧ 0 < t ∧ t ≤ 8 * u ^ 2 ∧ t * A ^ 2 ≤ δ ∧
      0 < (1 - δ - 2 * D * u - b) / 2 * t := by
  let δ := (1 - b) / 4
  let u := δ / (2 * D)
  let t := min (8 * u ^ 2) (δ / A ^ 2)
  have hA' : 0 < A := by linarith
  have hδ : 0 < δ := by unfold δ; linarith
  have hu : 0 < u := by unfold u; positivity
  have ht : 0 < t := by unfold t; positivity
  refine ⟨u, t, δ, hu, ht, min_le_left _ _, ?_, ?_⟩
  · exact (le_div_iff₀ (by positivity : 0 < A ^ 2)).mp (min_le_right _ _)
  · have he : 2 * D * u = δ := by unfold u; field_simp
    rw [he]
    apply mul_pos _ ht
    unfold δ
    linarith

end
end Unconditional
