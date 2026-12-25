module

public import Unconditional.Geometry
public import Unconditional.Periodic
public import Unconditional.Fourier
public import Unconditional.Cosine

@[expose] public section

/-!
# Exponential Fourier decay from distributional estimates

In the high-frequency argument, the error from integrating |cos| on a
section is absorbed by the mass of its intersection with a short interval.
This avoids introducing singular measures on coordinate hyperplanes.
-/

open MeasureTheory Real Finset

noncomputable section
namespace Unconditional

variable {d : ℕ}

/-- The two inequalities from the distributional estimates in Section 2. -/
def DistributionBounds (D : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G →
    ∀ J : Finset (Fin d), ∀ u : Point d, (∀ i, 0 ≤ u i) →
    (volume.restrict G.carrier).real (⋂ i ∈ J, {x : Point d | |x i| ≤ u i}) ≤
      (∏ i ∈ J, 2 * D * u i) ∧
    (volume.restrict G.carrier).real (⋂ i ∈ J, {x : Point d | u i ≤ |x i|}) ≤
      exp (-(2 / √6) * ∑ i ∈ J, u i)

/-- Theorem 3.1, with the exponent independent of dimension. -/
def FourierDecay : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G →
    ∀ ξ : Point d, ‖multiplier G ξ‖ ≤ C * exp (-c * ∑ i, min 1 (ξ i ^ 2))


private def kernel (ξ : Point d) (J : Finset (Fin d)) (i : Fin d) (y : ℝ) : ℝ :=
  if i ∈ J then 2 / π + if |y| ≤ |ξ i|⁻¹ then (1 : ℝ) else 0
  else |cos (2 * π * ξ i * y)|

private theorem kernel_nonneg (ξ : Point d) (J : Finset (Fin d)) (i : Fin d) (y : ℝ) :
    0 ≤ kernel ξ J i y := by
  unfold kernel
  split_ifs <;> positivity

private theorem kernel_measurable (ξ : Point d) (J : Finset (Fin d)) (i : Fin d) :
    Measurable (kernel ξ J i) := by
  change Measurable (fun y => kernel ξ J i y)
  by_cases hi : i ∈ J
  · simp only [kernel, ite_eq_left hi]
    exact measurable_const.add (Measurable.ite
      (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const)
  · simp only [kernel, ite_eq_right hi]
    exact continuous_abs.measurable.comp
      (measurable_cos.comp (measurable_const.mul measurable_id))

private theorem kernel_bounded (ξ : Point d) (J : Finset (Fin d)) (i : Fin d) (y : ℝ) :
    kernel ξ J i y ≤ 2 := by
  have hp : (2 : ℝ) / π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [pi_gt_three])
  unfold kernel
  split_ifs <;> linarith [abs_cos_le_one (2 * π * ξ i * y)]

private theorem kernel_prod_integrable (G : Body d) (ξ : Point d) (I J : Finset (Fin d)) :
    IntegrableOn (fun x : Point d => ∏ i ∈ I, kernel ξ J i (x i)) G.carrier := by
  let : IsFiniteMeasure (volume.restrict G.carrier) :=
    isFiniteMeasure_restrict.mpr G.compact.measure_lt_top.ne
  apply (integrable_const ((2 : ℝ) ^ I.card)).mono'
  · exact (I.measurable_prod (f := fun i (x : Point d) => kernel ξ J i (x i))
      fun i _ => (kernel_measurable ξ J i).comp (measurable_pi_apply i)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => kernel_nonneg ξ J i (x i)),
      ← prod_const]
    exact prod_le_prod₀ (fun i _ => kernel_nonneg ξ J i (x i))
      fun i _ => kernel_bounded ξ J i (x i)

/-- The central-slab estimate after the one-coordinate replacements. -/
theorem inverse_product_of_cutoff (D : ℝ) (hBN : DistributionBounds D)
    (hd : 0 < d) (G : Body d) (hG : Isotropic G)
    (ξ : Point d) (I : Finset (Fin d)) :
    (∫ x in G.carrier, ∏ i ∈ I, (2 / π + if |x i| ≤ |ξ i|⁻¹ then (1 : ℝ) else 0)) ≤
      ∏ i ∈ I, (2 / π + 2 * D / |ξ i|) := by
  let : IsFiniteMeasure (volume.restrict G.carrier) :=
    isFiniteMeasure_restrict.mpr G.compact.measure_lt_top.ne
  let S (i : Fin d) := {x : Point d | |x i| ≤ |ξ i|⁻¹}
  have hS (i : Fin d) : MeasurableSet (S i) :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hh (J : Finset (Fin d)) (_ : J ⊆ I) :
      (volume.restrict G.carrier).real (⋂ i ∈ J, S i) ≤ ∏ i ∈ J, 2 * D * |ξ i|⁻¹ :=
    (hBN d hd G hG J (fun i => |ξ i|⁻¹) (fun _ => by positivity)).1
  simpa only [hit, Set.indicator_apply, S, Set.mem_ofPred_eq, div_eq_mul_inv] using
    cutoff_product_bound S I (2 / π) (by positivity) (fun i => 2 * D * |ξ i|⁻¹) hS hh

private theorem combine_estimates (D : ℝ) (hD : 0 < D) (hBN : DistributionBounds D)
    (hhigh : ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G → ∀ (ξ : Point d)
      (I : Finset (Fin d)), (∀ i ∈ I, ξ i ≠ 0) →
      ‖multiplier G ξ‖ ≤ ∏ i ∈ I, (2 / π + 2 * D / |ξ i|)) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G →
      ∀ ξ : Point d, ‖multiplier G ξ‖ ≤ exp (-c * ∑ i, min 1 (ξ i ^ 2)) := by
  obtain ⟨A, hA, hgap⟩ := exists_frequency_threshold (C₀ := 2 * D) (by positivity)
  have hA' : 0 < A := by linarith
  let b := exp (-(2 / √6) * (10 * A)⁻¹)
  have hb : b < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by
    exact neg_neg_of_pos (by positivity)) (by positivity))
  obtain ⟨u, t, δ, hu, ht, ht₁, ht₂, hc⟩ := bounded_frequency_parameters A D b hA hD hb
  let c := (1 - δ - 2 * D * u - b) / 2 * t
  refine ⟨min c (1 - (2 / π + 2 * D / A)) / 2,
    div_pos (lt_min hc (sub_pos.mpr hgap)) (by norm_num), ?_⟩
  intro d hd G hG ξ
  let : IsFiniteMeasure (volume.restrict G.carrier) :=
    isFiniteMeasure_restrict.mpr G.compact.measure_lt_top.ne
  rw [← one_mul (exp _)]
  apply multiplier_decay ξ _ A (2 * D) 1 c hA (by positivity) le_rfl hc hgap _ (hhigh d hd G hG ξ)
  intro I hξ
  rw [one_mul]
  apply (cosine_majorant G ξ I).trans
  apply bounded_frequencies (μ := volume.restrict G.carrier)
    (fun i (x : Point d) => x i) measurable_pi_apply ξ I A u (2 * D * u) b t δ
    hA hu (by positivity) (exp_pos _).le ht.le ht₁ ht₂ hξ
  · intro J _
    simpa only [prod_const] using (hBN d hd G hG J (fun _ => u) (fun _ => hu.le)).1
  · intro J _
    have hh := (hBN d hd G hG J (fun _ => (10 * A)⁻¹) (fun _ => by positivity)).2
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (-(2 / √6)), mul_assoc, exp_nat_mul] at hh
    exact hh

/-- Replace a single factor by the corresponding slab cutoff. -/
private theorem replace_coordinate (G : Body d) (ξ : Point d) (I J : Finset (Fin d))
    (i : Fin d) (hi : i ∈ I) (hJ : i ∉ J) (hξ : ξ i ≠ 0) :
    (∫ x in G.carrier, ∏ j ∈ I, kernel ξ J j (x j)) ≤
      ∫ x in G.carrier, ∏ j ∈ I, kernel ξ (insert i J) j (x j) := by
  let F (x : Point d) := ∏ j ∈ I.erase i, kernel ξ J j (x j)
  let f (y : ℝ) := |cos (2 * π * ξ i * y)|
  let g (y : ℝ) := 2 / π + if |y| ≤ |ξ i|⁻¹ then (1 : ℝ) else 0
  have he (x : Point d) : (∏ j ∈ I, kernel ξ J j (x j)) = F x * f (x i) := by
    rw [← I.prod_erase_mul _ hi]
    simp only [F, kernel, ite_eq_right hJ, f]
  have he' (x : Point d) : (∏ j ∈ I, kernel ξ (insert i J) j (x j)) = F x * g (x i) := by
    rw [← I.prod_erase_mul _ hi]
    congr 1
    · apply prod_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      simp only [kernel, mem_insert, hji, false_or]
    · simp [kernel, g]
  have hf := kernel_prod_integrable G ξ I J
  have hg := kernel_prod_integrable G ξ I (insert i J)
  simp_rw [he] at hf ⊢
  simp_rw [he'] at hg ⊢
  apply G.coordinate_comparison i F f g
    (fun x => prod_nonneg fun j _ => kernel_nonneg ξ J j (x j)) _ hf hg
    (fun _ hs => periodic_cos_indicator_bound hξ hs)
  intro x y
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Proposition 3.3, proved directly from the small-coordinate estimate. -/
theorem inverse_product_decay (D : ℝ) (hBN : DistributionBounds D)
    (hd : 0 < d) (G : Body d) (hG : Isotropic G)
    (ξ : Point d) (I : Finset (Fin d)) (hξ : ∀ i ∈ I, ξ i ≠ 0) :
    ‖multiplier G ξ‖ ≤ ∏ i ∈ I, (2 / π + 2 * D / |ξ i|) := by
  have h (J : Finset (Fin d)) (hJ : J ⊆ I) :
      ‖multiplier G ξ‖ ≤ ∫ x in G.carrier, ∏ j ∈ I, kernel ξ J j (x j) := by
    induction J using Finset.induction_on with
    | empty => simpa [kernel] using cosine_majorant G ξ I
    | @insert i J hi ih =>
      have hiI : i ∈ I := hJ (mem_insert_self _ _)
      exact (ih (subset_trans (subset_insert _ _) hJ)).trans
        (replace_coordinate G ξ I J i hiI hi (hξ i hiI))
  apply (h I (subset_refl _)).trans
  apply le_trans _ (inverse_product_of_cutoff D hBN hd G hG ξ I)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  exact prod_congr rfl fun j hj => by simp only [kernel, ite_eq_left hj]

/-- The two distribution bounds give Theorem 3.1 with prefactor one. -/
theorem uniform_multiplier_decay_one (D : ℝ) (hD : 0 < D)
    (hBN : DistributionBounds D) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ G : Body d, Isotropic G →
      ∀ ξ : Point d, ‖multiplier G ξ‖ ≤ exp (-c * ∑ i, min 1 (ξ i ^ 2)) :=
  combine_estimates D hD hBN fun _ hd G hG ξ I => inverse_product_decay D hBN hd G hG ξ I

/-- Theorem 3.1 in the form used for the operator bounds. -/
theorem uniform_multiplier_decay (D : ℝ) (hD : 0 < D)
    (hBN : DistributionBounds D) : FourierDecay := by
  obtain ⟨c, hc, h⟩ := uniform_multiplier_decay_one D hD hBN
  exact ⟨1, c, one_pos, hc, fun d hd G hG ξ => by simpa only [one_mul] using h d hd G hG ξ⟩

end Unconditional
