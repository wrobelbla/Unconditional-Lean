module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset MeasureTheory Real
namespace Unconditional
noncomputable section

variable {ι X : Type*} [MeasurableSpace X]

/-- Passing from integral bounds for all subsets to the weighted product.
No independence of the coordinate functions under the measure is required. -/
theorem subset_product_transfer (μ : Measure X) (I : Finset ι) (w : ι → ℝ)
    (f g : ι → X → ℝ) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hw : ∀ i ∈ I, w i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i ∈ I, ∀ x, 0 ≤ f i x)
    (hfg : ∀ i ∈ I, ∀ x, f i x ≤ w i * g i x + (1 - w i))
    (hgi : ∀ J ⊆ I, Integrable (fun x => ∏ i ∈ J, g i x) μ)
    (hg : ∀ J ⊆ I, (∫ x, ∏ i ∈ J, g i x ∂μ) ≤ C * ρ ^ J.card) :
    (∫ x, ∏ i ∈ I, f i x ∂μ) ≤ C * exp (-(1 - ρ) * ∑ i ∈ I, w i) := by
  classical
  let W := fun J : Finset ι => (∏ i ∈ J, w i) * ∏ i ∈ I \ J, (1 - w i)
  have hW (J : Finset ι) (hJ : J ∈ I.powerset) : 0 ≤ W J :=
    mul_nonneg (prod_nonneg fun i hi => (hw i (mem_powerset.mp hJ hi)).1)
      (prod_nonneg fun i hi => sub_nonneg.mpr (hw i (mem_sdiff.mp hi).1).2)
  have expand (z : ι → ℝ) :
      ∏ i ∈ I, (w i * z i + (1 - w i)) =
        ∑ J ∈ I.powerset, W J * ∏ i ∈ J, z i := by
    rw [prod_add (fun i => w i * z i) (fun i => 1 - w i)]
    apply sum_congr rfl
    intro J _
    rw [prod_mul_distrib]
    dsimp [W]
    ring
  let G := fun (J : Finset ι) (x : X) => W J * ∏ i ∈ J, g i x
  have intG (J : Finset ι) (hJ : J ∈ I.powerset) : Integrable (G J) μ :=
    (hgi J (mem_powerset.mp hJ)).const_mul _
  calc
    _ ≤ ∫ x, ∑ J ∈ I.powerset, G J x ∂μ := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun x => prod_nonneg fun i hi => hf i hi x)
        (integrable_finsetSum _ intG) (ae_of_all _ fun x => ?_)
      change (∏ i ∈ I, f i x) ≤ ∑ J ∈ I.powerset, W J * ∏ i ∈ J, g i x
      rw [← expand (fun i => g i x)]
      exact prod_le_prod₀ (fun i hi => hf i hi x) (fun i hi => hfg i hi x)
    _ = ∑ J ∈ I.powerset, ∫ x, G J x ∂μ := integral_finsetSum _ intG
    _ ≤ C * ∏ i ∈ I, (w i * ρ + (1 - w i)) := by
      rw [expand (fun _ => ρ), mul_sum]
      apply sum_le_sum
      intro J hJ
      dsimp [G]
      rw [integral_const_mul, prod_const]
      exact (mul_le_mul_of_nonneg_left (hg J (mem_powerset.mp hJ)) (hW J hJ)).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [mul_sum, exp_sum]
      apply mul_le_mul_of_nonneg_left _ hC
      apply prod_le_prod₀
      · intro i hi
        exact add_nonneg (mul_nonneg (hw i hi).1 hρ) (sub_nonneg.mpr (hw i hi).2)
      · intro i _
        exact le_trans (by linarith : w i * ρ + (1 - w i) ≤ -(1 - ρ) * w i + 1)
          (Real.add_one_le_exp _)

/-- The good-coordinate test. We use Jordan's inequality on the cosine;
this changes the numerical exponent from the paper to 8 (u A)². -/
theorem cos_chord {u A ξ x : ℝ} (hu : 0 < u) (hA : 0 < A) (hξ : |ξ| ≤ A) :
    |cos (2 * π * ξ * x)| ≤
      ξ ^ 2 / A ^ 2 * (if u < |x| ∧ |x| < (10 * A)⁻¹ then exp (-(8 * u ^ 2 * A ^ 2)) else 1)
        + (1 - ξ ^ 2 / A ^ 2) := by
  split
  next h =>
    have hAx : A * |x| ≤ 1 / 10 := by
      have hx : |x| < 1 / (10 * A) := by simpa [one_div] using h.2
      have hh := (lt_div_iff₀ (by positivity : 0 < 10 * A)).mp hx
      linarith
    have hphase : |2 * π * ξ * x| ≤ π / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), mul_assoc]
      have hξx := (mul_le_mul_of_nonneg_right hξ (abs_nonneg x)).trans hAx
      exact (mul_le_mul_of_nonneg_left hξx (by positivity : (0 : ℝ) ≤ 2 * π)).trans
        (by linarith [pi_pos])
    have hux : u ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hu]; exact h.1.le)
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp hphase))]
    calc
      _ ≤ 1 - 2 / π ^ 2 * (2 * π * ξ * x) ^ 2 :=
        Real.cos_le_one_sub_mul_cos_sq (hphase.trans (by linarith [pi_pos]))
      _ = 1 - 8 * ξ ^ 2 * x ^ 2 := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ 1 - 8 * ξ ^ 2 * u ^ 2 :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hux (by positivity)) _
      _ = ξ ^ 2 / A ^ 2 * (-(8 * u ^ 2 * A ^ 2) + 1) + (1 - ξ ^ 2 / A ^ 2) := by
        field_simp
        ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
        (by positivity : 0 ≤ ξ ^ 2 / A ^ 2)) _
  next _ => simpa only [mul_one, add_sub_cancel] using Real.abs_cos_le_one (2 * π * ξ * x)

/-- Proposition 3.2, assuming the product of absolute cosines dominates M and the
subset-count estimate (15) at the single scale s = 8 u² A². -/
theorem low_frequency_decay (μ : Measure X) [IsFiniteMeasure μ] (I : Finset ι)
    (x : ι → X → ℝ) (ξ : ι → ℝ) {u A γ C M : ℝ} (hu : 0 < u) (hA : 0 < A) (hC : 0 ≤ C)
    (hξ : ∀ i ∈ I, |ξ i| ≤ A) (hx : ∀ i ∈ I, Measurable (x i))
    (hcos : M ≤ ∫ y, ∏ i ∈ I, |cos (2 * π * ξ i * x i y)| ∂μ)
    (hcount : ∀ J ⊆ I, (∫ y, exp (-(8 * u ^ 2 * A ^ 2) *
      ((J.filter fun i => u < |x i y| ∧ |x i y| < (10 * A)⁻¹).card : ℝ)) ∂μ)
        ≤ C * exp (-γ * J.card)) :
    M ≤ C * exp (-((1 - exp (-γ)) / A ^ 2) * ∑ i ∈ I, ξ i ^ 2) := by
  let w := fun i => ξ i ^ 2 / A ^ 2
  let g := fun i y => if u < |x i y| ∧ |x i y| < (10 * A)⁻¹
                      then exp (-(8 * u ^ 2 * A ^ 2)) else 1
  have hw (i : ι) (hi : i ∈ I) : w i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [w]; positivity, (div_le_one (by positivity : 0 < A ^ 2)).mpr
      (sq_le_sq.mpr (by rw [abs_of_pos hA]; exact hξ i hi))⟩
  have hgi (J : Finset ι) (hJ : J ⊆ I) : Integrable (fun y => ∏ i ∈ J, g i y) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun y => ?_)
    · apply Measurable.aestronglyMeasurable
      apply Finset.measurable_prod
      intro i hi
      have hm : Measurable (fun y => |x i y|) := continuous_abs.measurable.comp (hx i (hJ hi))
      exact Measurable.ite (p := fun y => u < |x i y| ∧ |x i y| < (10 * A)⁻¹)
        ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const))
        measurable_const measurable_const
    · rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => by dsimp [g]; split <;> positivity)]
      apply prod_le_one₀
      · intro i _; dsimp [g]; split <;> positivity
      · intro i _; dsimp [g]; split
        · exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        · exact le_rfl
  have hg (J : Finset ι) (hJ : J ⊆ I) :
      (∫ y, ∏ i ∈ J, g i y ∂μ) ≤ C * exp (-γ) ^ J.card := by
    have e (y : X) : (∏ i ∈ J, g i y) =
        exp (-(8 * u ^ 2 * A ^ 2) *
          ((J.filter fun i => u < |x i y| ∧ |x i y| < (10 * A)⁻¹).card : ℝ)) := by
      dsimp [g]
      rw [← prod_filter, prod_const, ← exp_nat_mul, mul_comm]
    simp_rw [e]
    rw [← exp_nat_mul, mul_comm (J.card : ℝ)]
    exact hcount J hJ
  apply hcos.trans
  refine (subset_product_transfer μ I w (fun i y => |cos (2 * π * ξ i * x i y)|)
    g hC (exp_pos (-γ)).le hw (fun _ _ _ => abs_nonneg _)
      (fun i hi y => cos_chord (x := x i y) hu hA (hξ i hi)) hgi hg).trans_eq ?_
  dsimp [w]
  rw [← Finset.sum_div]
  congr 2
  ring

/-- The moment of the number of events occurring. The assumption only
concerns intersections and does not entail independence. -/
theorem count_moment (μ : Measure X) [IsFiniteMeasure μ] (J : Finset ι) (B : ι → Set X)
    [∀ (i : ι) (y : X), Decidable (y ∈ B i)] {a : ℝ}
    (hm : ∀ i ∈ J, MeasurableSet (B i))
    (hB : ∀ K ⊆ J, μ.real {y | ∀ i ∈ K, y ∈ B i} ≤ a ^ K.card) :
    Integrable (fun y => exp (((J.filter fun i => y ∈ B i).card : ℝ))) μ ∧
    (∫ y, exp (((J.filter fun i => y ∈ B i).card : ℝ)) ∂μ) ≤
      (1 + (exp 1 - 1) * a) ^ J.card := by
  classical
  let S := fun K : Finset ι => {y | ∀ i ∈ K, y ∈ B i}
  let F := fun (K : Finset ι) => (S K).indicator (fun _ => (exp 1 - 1) ^ K.card)
  have he (y : X) : exp (((J.filter fun i => y ∈ B i).card : ℝ)) =
      ∑ K ∈ J.powerset, F K y := by
    calc
      _ = ∏ i ∈ J, (1 + (if y ∈ B i then exp 1 - 1 else 0)) := by
        have hfactor (i : ι) :
            1 + (if y ∈ B i then exp 1 - 1 else 0) = (if y ∈ B i then exp 1 else 1) := by
          split <;> ring
        simp_rw [hfactor]
        rw [← prod_filter, prod_const, ← exp_nat_mul, mul_one]
      _ = _ := by
        rw [prod_one_add]
        apply sum_congr rfl
        intro K _
        by_cases h : y ∈ S K
        · rw [show F K y = _ from Set.indicator_of_mem h (fun _ => (exp 1 - 1) ^ K.card)]
          exact (prod_congr rfl (fun i hi => ite_eq_left (show y ∈ B i from h i hi))).trans
            (prod_const _)
        · rw [show F K y = 0 from Set.indicator_of_notMem h (fun _ => (exp 1 - 1) ^ K.card)]
          change ¬∀ i ∈ K, y ∈ B i at h
          push Not at h
          obtain ⟨i, hi, hiy⟩ := h
          exact prod_eq_zero hi (ite_eq_right hiy)
  have hs (K : Finset ι) (hK : K ∈ J.powerset) : MeasurableSet (S K) := by
    have e : S K = ⋂ i ∈ K, B i := by ext y; simp [S]
    rw [e]
    exact MeasurableSet.biInter K.countable_toSet (fun i hi => hm i (mem_powerset.mp hK hi))
  have hF (K : Finset ι) (hK : K ∈ J.powerset) : Integrable (F K) μ :=
    (integrable_const _).indicator (hs K hK)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hF, ?_⟩
  rw [integral_finsetSum _ hF, ← prod_const (s := J), prod_one_add]
  apply sum_le_sum
  intro K hK
  dsimp [F]
  rw [integral_indicator_const _ (hs K hK), smul_eq_mul, prod_const, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (hB K (mem_powerset.mp hK))
    (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))) _)

/-- Two exponential moments suffice for the count estimate. The ranges
with large and small coordinates need not be independent. -/
theorem count_decay_of_moments (μ : Measure X) [IsProbabilityMeasure μ]
    (H L G : X → ℝ) (n s α β γ : ℝ)
    (hH : Integrable (fun y => exp (H y)) μ)
    (hL : Integrable (fun y => exp (L y)) μ)
    (h₁ : (∫ y, exp (H y) ∂μ) ≤ exp ((α - γ) * n))
    (h₂ : (∫ y, exp (L y) ∂μ) ≤ exp ((β - γ) * n))
    (hG : ∀ y, 0 ≤ G y ∧ n ≤ H y + L y + G y)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hγ : γ ≤ s * (1 - α - β)) :
    (∫ y, exp (-s * G y) ∂μ) ≤ 3 * exp (-γ * n) := by
  have int1 := (integrable_const (μ := μ) (exp (-γ * n)))
  have int2 := hH.const_mul (exp (-α * n))
  have int3 := hL.const_mul (exp (-β * n))
  have int12 : Integrable (fun y => exp (-γ * n) + exp (-α * n) * exp (H y)) μ :=
    int1.add int2
  calc
    _ ≤ ∫ y, exp (-γ * n) + exp (-α * n) * exp (H y) +
        exp (-β * n) * exp (L y) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => (exp_pos _).le)
        ((int1.add int2).add int3) (ae_of_all _ fun y => ?_)
      change exp (-s * G y) ≤ exp (-γ * n) + exp (-α * n) * exp (H y) +
        exp (-β * n) * exp (L y)
      rw [← exp_add, ← exp_add]
      have h0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hG y).1
      by_cases ha : α * n ≤ H y
      · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (exp_pos _).le
          (exp_le_exp.mpr (by linarith))) (exp_pos _).le
      by_cases hb : β * n ≤ L y
      · exact le_add_of_nonneg_of_le (by positivity) (exp_le_exp.mpr (by linarith))
      have hc : (1 - α - β) * n ≤ G y := by linarith [(hG y).2]
      apply le_add_of_le_of_nonneg _ (exp_pos _).le
      apply le_add_of_le_of_nonneg _ (exp_pos _).le
      exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hc hs,
        mul_le_mul_of_nonneg_right hγ hn])
    _ ≤ _ := by
      rw [integral_add int12 int3, integral_add int1 int2, integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      have t₁ := mul_le_mul_of_nonneg_left h₁ (exp_pos (-α * n)).le
      have t₂ := mul_le_mul_of_nonneg_left h₂ (exp_pos (-β * n)).le
      rw [← exp_add, show -α * n + (α - γ) * n = -γ * n by ring] at t₁
      rw [← exp_add, show -β * n + (β - γ) * n = -γ * n by ring] at t₂
      linarith

/-- The estimate in Proposition 3.2 from the two Bobkov–Nazarov
intersection bounds and symmetry. Here α, β are proportion cutoffs.
To obtain positive γ one may take α < 1 close enough to 1, then choose
0 < β < 1 - α, then u (and hence b) small, then γ > 0 sufficiently small. -/
theorem low_frequency_of_intersections (μ : Measure X) [IsProbabilityMeasure μ]
    (I : Finset ι) (x : ι → X → ℝ) (ξ : ι → ℝ) {u A γ M a b α β : ℝ}
    (hu : 0 < u) (hA : 0 < A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hξ : ∀ i ∈ I, |ξ i| ≤ A) (hx : ∀ i ∈ I, Measurable (x i))
    (hcos : M ≤ ∫ y, ∏ i ∈ I, |cos (2 * π * ξ i * x i y)| ∂μ)
    (hlarge : ∀ K ⊆ I, μ.real {y | ∀ i ∈ K, (10 * A)⁻¹ ≤ |x i y|} ≤ a ^ K.card)
    (hsmall : ∀ K ⊆ I, μ.real {y | ∀ i ∈ K, |x i y| ≤ u} ≤ b ^ K.card)
    (hα : 1 + (exp 1 - 1) * a ≤ exp (α - γ))
    (hβ : 1 + (exp 1 - 1) * b ≤ exp (β - γ))
    (hγ : γ ≤ 8 * u ^ 2 * A ^ 2 * (1 - α - β)) :
    M ≤ 3 * exp (-((1 - exp (-γ)) / A ^ 2) * ∑ i ∈ I, ξ i ^ 2) := by
  classical
  refine low_frequency_decay μ I x ξ hu hA (by norm_num) hξ hx hcos ?_
  intro J hJ
  let B := fun i => {y | (10 * A)⁻¹ ≤ |x i y|}
  let D := fun i => {y | |x i y| ≤ u}
  have hm (i : ι) (hi : i ∈ J) : Measurable (fun y => |x i y|) :=
    continuous_abs.measurable.comp (hx i (hJ hi))
  obtain ⟨il, hl⟩ := count_moment μ J B (a := a)
    (fun i hi => measurableSet_le measurable_const (hm i hi))
    (fun K hK => hlarge K (hK.trans hJ))
  obtain ⟨is, hs⟩ := count_moment μ J D (a := b)
    (fun i hi => measurableSet_le (hm i hi) measurable_const)
    (fun K hK => hsmall K (hK.trans hJ))
  have he : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by norm_num))
  refine count_decay_of_moments μ (fun y => ((J.filter fun i => y ∈ B i).card : ℝ))
    (fun y => ((J.filter fun i => y ∈ D i).card : ℝ))
    (fun y => ((J.filter fun i => u < |x i y| ∧ |x i y| < (10 * A)⁻¹).card : ℝ))
    (J.card : ℝ) (8 * u ^ 2 * A ^ 2) α β γ il is ?_ ?_ ?_ (by positivity)
    (by positivity) hγ
  · rw [mul_comm (α - γ), exp_nat_mul]
    exact hl.trans (pow_le_pow_left₀ (by positivity) hα _)
  · rw [mul_comm (β - γ), exp_nat_mul]
    exact hs.trans (pow_le_pow_left₀ (by positivity) hβ _)
  · intro y
    refine ⟨by positivity, ?_⟩
    let H := J.filter (fun i => y ∈ B i)
    let L := J.filter (fun i => y ∈ D i)
    let G := J.filter (fun i => u < |x i y| ∧ |x i y| < (10 * A)⁻¹)
    have hsub : J ⊆ H ∪ L ∪ G := by
      intro i hi
      simp only [H, L, G, B, D, mem_union, mem_filter, Set.mem_ofPred_eq, hi, true_and]
      by_cases hh : (10 * A)⁻¹ ≤ |x i y|
      · exact Or.inl (Or.inl hh)
      by_cases hh' : |x i y| ≤ u
      · exact Or.inl (Or.inr hh')
      exact Or.inr ⟨lt_of_not_ge hh', lt_of_not_ge hh⟩
    have hc : J.card ≤ H.card + L.card + G.card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le H L) _))
    change (J.card : ℝ) ≤ (H.card : ℝ) + (L.card : ℝ) + (G.card : ℝ)
    exact_mod_cast hc

/-- Uniform version. The constant c depends only on A, the upper-tail
factor a, and the constant D in the small-ball estimate. In particular c is
chosen before specifying any finite family of coordinate functions. -/
theorem low_frequency_uniform (A a D : ℝ) (hA : 0 < A) (ha : 0 ≤ a)
    (ha' : a < 1) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ {κ Y : Type*} [MeasurableSpace Y]
      (μ : Measure Y) [IsProbabilityMeasure μ] (I : Finset κ)
      (x : κ → Y → ℝ) (ξ : κ → ℝ) (M : ℝ), (∀ i ∈ I, |ξ i| ≤ A) →
      (∀ i ∈ I, Measurable (x i)) →
      (M ≤ ∫ y, ∏ i ∈ I, |cos (2 * π * ξ i * x i y)| ∂μ) →
      (∀ K ⊆ I, μ.real {y | ∀ i ∈ K, (10 * A)⁻¹ ≤ |x i y|} ≤ a ^ K.card) →
      (∀ u : ℝ, 0 < u → ∀ K ⊆ I, μ.real {y | ∀ i ∈ K, |x i y| ≤ u} ≤ (D * u) ^ K.card) →
      M ≤ 3 * exp (-c * ∑ i ∈ I, ξ i ^ 2) := by
  let r := log (1 + (exp 1 - 1) * a)
  have he : 0 < exp 1 - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num))
  have hr : r < 1 := by
    apply exp_lt_exp.mp
    dsimp [r]
    rw [exp_log (by positivity : 0 < 1 + (exp 1 - 1) * a)]
    linarith [mul_lt_mul_of_pos_left ha' he]
  let δ := (1 - r) / 4
  have hd : 0 < δ := by dsimp [δ]; linarith
  let u := δ / ((exp 1 - 1) * D)
  have hu : 0 < u := div_pos hd (mul_pos he hD)
  let γ := min δ (8 * u ^ 2 * A ^ 2 * δ)
  have hg : 0 < γ := lt_min hd (by positivity)
  have hgd : γ ≤ δ := min_le_left _ _
  refine ⟨(1 - exp (-γ)) / A ^ 2,
    div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (by positivity), ?_⟩
  intro κ Y _ μ _ I x ξ M hξ hx hcos hlarge hsmall
  refine low_frequency_of_intersections μ I x ξ (α := r + δ) (β := 2 * δ) hu hA ha
    (mul_nonneg hD.le hu.le) hξ hx hcos hlarge (hsmall u hu) ?_ ?_ ?_
  · have er : exp r = 1 + (exp 1 - 1) * a := exp_log (by positivity)
    rw [← er]
    exact exp_le_exp.mpr (by linarith)
  · have eu : (exp 1 - 1) * (D * u) = δ := by
      rw [← mul_assoc, show u = δ / ((exp 1 - 1) * D) from rfl,
        mul_div_cancel₀ _ (mul_pos he hD).ne']
    rw [eu]
    exact (by linarith : 1 + δ ≤ (2 * δ - γ) + 1).trans (add_one_le_exp _)
  · have ed : 1 - (r + δ) - 2 * δ = δ := by dsimp [δ]; ring
    rw [ed]
    exact min_le_right _ _

end
end Unconditional
