module

public import Unconditional.Square
public import Unconditional.LongBody

@[expose] public section

/-! The double sum argument for Corollary 5.5.
For the last summand of the cited inequality the power is q and the
outer norm is L¹. Inserting a probability convolution does not change it.
Using all integer moments between 1 and q/2 also covers the dyadic ones. -/
noncomputable section
namespace Unconditional
open Finset MeasureTheory
open scoped ENNReal

namespace DoubleSum
variable {d n : ℕ}

def dy (k : ℕ) : ℝ := ((2 * (2^k) : ℕ) : ℝ)

def smooth (s : Finset (Fin d)) (t : ℝ) (f : Column d) : Column d :=
  fun i => smoothOther (s.erase i) t (f i)

def full (s : Finset (Fin d)) (t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∫ z : s → ℝ, (∏ j, varphi t (z j)) * f (x - (fun i => if h : i ∈ s then z ⟨i,h⟩ else 0))

def convolution (G : Body d) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∫ u in G.carrier, f (x - u)

abbrev regular (f : Point d → ℂ) := Continuous f ∧ ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B

def moment (m : ℕ) (f : Point d → ℂ) (x : Point d) := ‖f x‖ ^ (2 * m)

def sumMom (s : Finset (Fin d)) (L : (Point d → ℝ) → Point d → ℝ)
    (m : ℕ) (f : Column d) (x : Point d) := ∑ i ∈ s, L (moment m (f i)) x

abbrev pIndex (q : ℝ) (m : ℕ) := ENNReal.ofReal (q / ((2*m : ℕ) : ℝ))
abbrev size (s : Finset (Fin d)) (q : ℝ) (f : Column d) :=
  eLpNorm (squareFn s f) (ENNReal.ofReal q) volume

/-- Lemma 7 of Bourgain, in the equivalent moment-majorant form obtained
by taking the inputs |gᵢ|² and Jensen. For m = 2^k use that L preserves
integrals. Each summand is then at most B², and the factor k+1 is
included in the constant. -/
def BourgainDoubleSum : Prop :=
  ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
    ∀ g : Column d, (∀ i ∈ s, MemLp (g i) (ENNReal.ofReal (dy k)) volume) →
      ∀ B : ℝ≥0∞, (∀ m : ℕ, 1 ≤ m → m ≤ 2^k →
        eLpNorm (sumMom s (full s t) m g) (pIndex (dy k) m) volume ≤ B ^ (2*m)) →
        AEStronglyMeasurable (squareFn s (smooth s t g)) volume ∧
        size s (dy k) (smooth s t g) ≤ ENNReal.ofReal A * B

private theorem sum_power {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ s, a i ^ m ≤ (∑ i ∈ s, a i) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm]
  simp_rw [pow_succ]
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (ha i) (single_le_sum (fun j _ => ha j) hi) k) (ha i)

theorem power_bound (s : Finset (Fin d)) (f : Column d) (q : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) :
    eLpNorm (sumMom s id m f) (pIndex q m) volume ≤ (size s q f) ^ (2*m) := by
  have hp : (0 : ℝ) < ((2*m : ℕ) : ℝ) := by positivity
  have he : pIndex q m * ENNReal.ofReal ((2*m : ℕ) : ℝ) = ENNReal.ofReal q := by
    rw [pIndex, ENNReal.ofReal_div_of_pos hp, ENNReal.div_mul_cancel
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  unfold size
  have hsq : AEStronglyMeasurable (squareFn s f) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s fun i hi => (hf i hi).aestronglyMeasurable.norm.pow 2)
  rw [← ENNReal.rpow_natCast, ← he, ← eLpNorm_norm_rpow _ hsq hp]
  refine eLpNorm_mono ?_ ?_
  · exact (Finset.aestronglyMeasurable_fun_sum s fun i hi =>
    (hf i hi).aestronglyMeasurable.norm.pow (2*m))
  intro x
  have hn : 0 ≤ ∑ i ∈ s, ‖f i x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ sumMom s id m f x := sum_nonneg fun i _ =>
    pow_nonneg (norm_nonneg _) _
  rw [Real.norm_of_nonneg hx, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), squareFn,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_mul, Real.sq_sqrt hn]
  simpa only [sumMom, id_eq, moment, pow_mul] using
    sum_power s (fun i => ‖f i x‖ ^ 2) (fun _ => sq_nonneg _) hm

theorem dy_ge (k : ℕ) : 2 ≤ dy k := by
  unfold dy
  exact_mod_cast (show 2 ≤ 2 * 2 ^ k from Nat.le_mul_of_pos_right _ (by positivity))

private theorem index_ge {k m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2^k) :
    1 ≤ pIndex (dy k) m := by
  apply ENNReal.one_le_ofReal.mpr
  rw [one_le_div (by positivity : 0 < ((2*m : ℕ) : ℝ))]
  unfold dy
  exact_mod_cast Nat.mul_le_mul_left 2 hm'

private theorem factor_bound (D : ℝ) (hD : 0 < D) (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ t h : ℝ, 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
      let r : ℝ := ((2*m : ℕ) : ℝ)
      (2 ^ r * sectionWeightFactor D r h) * (18 / t) ≤
        (B * Real.sqrt (t⁻¹ * Real.log (2/h))) ^ (2*m) := by
  let r : ℝ := ((2*m : ℕ) : ℝ)
  let a := 2 * D + 4 * D^2
  let b := |(D + 4 * D ^ 2 * ((1 / (r - 1)) / (1 - 1 / (r - 1)))) ^ (r - 1)|
  let C := (2:ℝ) ^ r * (a + 4 * b) * 18
  have hc : 0 < C := by dsimp [C,a,b]; positivity
  refine ⟨2 * (1+C), by positivity, ?_⟩
  intro t h ht ht' hh hh'
  let X := Real.sqrt (t⁻¹ * Real.log (2/h))
  have hx : 1 ≤ 2 * X := by
    simpa only [div_eq_mul_inv, X] using one_le_two_boundary_factor
      ((one_le_inv₀ hh).mpr hh') ht ht'
  have hlog : 1 ≤ 4 * Real.log (2/h) := by
    have ho := one_le_two_boundary_factor ((one_le_inv₀ hh).mpr hh') (by norm_num : (0:ℝ)<1) le_rfl
    rw [inv_one, one_mul, ← div_eq_mul_inv] at ho
    have hz := Real.sq_sqrt (Real.log_nonneg ((one_le_div hh).mpr (by linarith : h ≤ 2)))
    nlinarith [sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (show 0 ≤ 2 * Real.sqrt (Real.log (2/h)) by positivity) |>.mpr ho]
  have hs : sectionWeightFactor D r h ≤ (a + 4*b) * Real.log (2/h) := by
    have hb : 0 ≤ b := abs_nonneg _
    have ha : 0 ≤ a := by dsimp [a]; positivity
    unfold sectionWeightFactor
    split
    · change a * _ ≤ _
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · apply (le_abs_self _).trans
      change b ≤ _
      nlinarith
  have hx2 : X^2 = t⁻¹ * Real.log (2/h) :=
    Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  change (2 ^ r * sectionWeightFactor D r h) * (18 / t) ≤ (2 * (1 + C) * X) ^ (2*m)
  calc
    _ ≤ (2 ^ r * ((a+4*b) * Real.log (2/h))) * (18 / t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
    _ = C * X^2 := by rw [hx2]; dsimp [C]; ring
    _ ≤ (2 * (1 + C) * X) ^ 2 := by
      rw [mul_pow (2*(1+C))]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (sq_nonneg _)
    _ ≤ _ := pow_le_pow_right₀ (by nlinarith) (Nat.le_mul_of_pos_right _ hm)

theorem uniform_factor (D : ℝ) (hD : 0 < D) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 2^k →
      ∀ t h : ℝ, 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
      let r : ℝ := ((2*m : ℕ) : ℝ)
      (2 ^ r * sectionWeightFactor D r h) * (18 / t) ≤
        (B * Real.sqrt (t⁻¹ * Real.log (2/h))) ^ (2*m) := by
  choose b hb hb' using fun j : ℕ => factor_bound D hD (max 1 j) (le_max_left _ _)
  let T := range (2^k + 1)
  have ht : T.Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨j, _, hj⟩ := T.exists_max_image b ht
  refine ⟨b j, hb j, ?_⟩
  intro m hm hm' t h ht ht' hh hh'
  have hu := hb' m t h ht ht' hh hh'
  rw [max_eq_right hm] at hu
  exact hu.trans (pow_le_pow_left₀ (mul_nonneg (hb m).le (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (hj m (mem_range.mpr (Nat.lt_succ_of_le hm'))) (Real.sqrt_nonneg _)) _)

abbrev InputsAt (s : Finset (Fin d)) (q : ℝ) (g : Column d) :=
  ∀ i ∈ s, MemLp (g i) (ENNReal.ofReal q) volume

/-- Scalar contraction applied to a sum of powers. The operator is either
the product kernel alone or its convolution with normalized volume. -/
def ContractMoments (s : Finset (Fin d)) (L : (Point d → ℝ) → Point d → ℝ) : Prop :=
  ∀ k m : ℕ, 1 ≤ m → 1 ≤ pIndex (dy k) m → ∀ g : Column d, InputsAt s (dy k) g →
    eLpNorm (sumMom s L m g) (pIndex (dy k) m) volume ≤
      eLpNorm (sumMom s id m g) (pIndex (dy k) m) volume

/-- Scalar Fubini and positivity for the product density, used on
one coordinate at a time. -/
def CompareLines : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin (n+1))) (t : ℝ), 0 < t → t ≤ 1 →
    ∀ i ∈ s, ∀ F G : Point (n+1) → ℝ, (∀ x, 0 ≤ F x) → (∀ x, 0 ≤ G x) →
    Measurable F → (∀ x, Integrable fun y : ℝ => F (x - Body.axis i y) * varphi t y) →
    (∃ B : ℝ, ∀ x, G x ≤ B) → Measurable G →
    ∀ C : ℝ, 0 ≤ C →
    (∀ x, (∫ y : ℝ, F (x - Body.axis i y) * varphi t y) ≤
      C * ∫ y : ℝ, varphi t y * G (x - Body.axis i y)) →
      ∀ x, full s t F x ≤ C * full s t G x

/-- The order relation needed from interpolation. Both endpoint bounds
can be increased to the same constant before applying Riesz–Thorin. -/
def Interpolation (s : Finset (Fin d)) (T : Column d → Column d) : Prop :=
  ∀ p q : ℝ, 2 ≤ q → q ≤ p → ∀ A : ℝ, 0 < A →
    colBound s 2 A T → colBound s p A T → colBound s q A T

def long (K : Body (n+1)) (h : ℝ) (g : Column (n+1)) : Column (n+1) :=
  fun i => K.longBoundary i h (g i)

/-- The Gaussian regularization and the endpoint identity from FTC are
kept separate from the moment estimate. -/
def gaussian (d : ℕ) (R : ℝ) (f : Column d) : Column d :=
  fun i x => ∫ z, f i (x - z) ∂scoreMeasure d R

def GaussianFTC : Prop :=
  ∀ (n : ℕ) (K : Body (n+1)), Isotropic K →
    ∀ (s : Finset (Fin (n+1))) (R t h : ℝ), 1 ≤ R → 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
    ∀ (q : ℝ), 2 ≤ q → ∀ f : Column (n+1), InputsAt s q f →
      let g := gaussian (n+1) R f
      (∀ i ∈ s, regular (g i)) ∧ InputsAt s q g ∧ InputsAt s q (long K h g) ∧
      size s q g ≤ size s q f ∧
      squareFn s (longColumn s K R t h f) =ᵐ[volume] squareFn s (smooth s t (long K h g))

end DoubleSum

open DoubleSum
structure DoubleSumInputs : Prop where
  bourgain : BourgainDoubleSum
  product : ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
    ContractMoments s (full s t)
  body : ∀ (d : ℕ) (K : Body d), Isotropic K → ∀ (s : Finset (Fin d)) (t : ℝ),
    0 < t → t ≤ 1 → ContractMoments s (full s t ∘ convolution K)
  comparison : CompareLines
  interpolation : ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
    Interpolation s (smooth s t)
  interpolationLong : ∀ (d : ℕ) (K : Body d), Isotropic K → ∀ (s : Finset (Fin d))
    (R t h : ℝ), 1 ≤ R → 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
    Interpolation s (longColumn s K R t h)
  gaussianFTC : GaussianFTC

namespace DoubleSum
variable {d n : ℕ}

private theorem conv_power_regular (K : Body d) (f : Point d → ℂ) (hf : regular f) (m : ℕ) :
    (∃ B : ℝ, ∀ x, convolution K (moment m f) x ≤ B) ∧ Measurable (convolution K (moment m f)) := by
  let : IsFiniteMeasure (volume.restrict K.carrier) :=
    isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  obtain ⟨hc, B, hb⟩ := hf
  constructor
  · refine ⟨B^(2*m) * (volume.restrict K.carrier).real Set.univ, ?_⟩
    intro x
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    refine Filter.Eventually.of_forall fun y => ?_
    rw [moment, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _
  · have hcont : Continuous fun p : Point d × Point d => moment m f (p.1 - p.2) :=
      (hc.comp (continuous_fst.sub continuous_snd)).norm.pow _
    exact hcont.stronglyMeasurable.integral_prod_right'.measurable

private theorem full_nonneg (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t)
    {F : Point d → ℝ} (h : ∀ x, 0 ≤ F x) (x : Point d) : 0 ≤ full s t F x :=
  integral_nonneg fun _ => mul_nonneg (prod_nonneg fun _ _ => varphi_nonneg ht _) (h _)

private theorem long_measurable (K : Body (n+1)) (i : Fin (n+1))
    (h : ℝ) (f : Point (n+1) → ℂ) (hf : Continuous f) :
    Measurable (K.longBoundary i h f) := by
  let μ := (volume.restrict (K.base i)).restrict {z | h ≤ K.radius i z}
  have ht (a : Point n → ℝ) (ha : Measurable a) : Measurable (fun x =>
      ∫ z, Body.lineInput i f x z (a z) ∂μ) := by
    have hm : Measurable (fun z : Point n =>
        Fin.insertNth (α := fun _ => ℝ) i (a z) z) := by
      apply Measurable.of_eval
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Fin.insertNth_apply_same] using ha
      · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
        simp only [Fin.insertNth_apply_succAbove]
        exact measurable_pi_apply l
    have hh : Measurable fun p : Point (n+1) × Point n =>
        Body.lineInput i f p.1 p.2 (a p.2) :=
      hf.measurable.comp (measurable_fst.sub (hm.comp measurable_snd))
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  exact (ht (fun z => -(K.radius i z)) (K.radius_measurable i).neg).sub
    (ht _ (K.radius_measurable i))

theorem moment_comparison {D : ℝ} (hBN : DistributionBounds D) (hBM : BrunnMinkowski)
    (H : CompareLines) (K : Body (n+1)) (hk : Isotropic K)
    (s : Finset (Fin (n+1))) {t h : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1) (g : Column (n+1)) (hg : ∀ i ∈ s, regular (g i))
    (m : ℕ) (hm : 1 ≤ m) {C : ℝ} (hc : 0 ≤ C)
    (hC : let r : ℝ := ((2*m : ℕ) : ℝ)
          (2 ^ r * sectionWeightFactor D r h) * (18 / t) ≤ C)
    (x : Point (n+1)) :
    sumMom s (full s t) m (long K h g) x ≤
      C * sumMom s (full s t ∘ convolution K) m g x := by
  unfold sumMom
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := hg i hi
  obtain ⟨hb, hmeas⟩ := conv_power_regular K (g i) hi' m
  have hn : ∀ x, 0 ≤ convolution K (moment m (g i)) x :=
    fun _ => integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  obtain ⟨hf, B, hB⟩ := hi'
  have hiF (y : Point (n+1)) : Integrable fun z : ℝ =>
      moment m (long K h g i) (y - Body.axis i z) * varphi t z := by
    have hp : (0 : ℝ) ≤ ((2*m : ℕ) : ℝ) := by positivity
    simpa only [Real.rpow_natCast] using! K.longBoundary_integrable i (g i) y hf hB hp ht h
  apply H n s t ht ht' i hi _ _ (fun _ => pow_nonneg (norm_nonneg _) _) hn
    ((long_measurable K i h _ hf).norm.pow_const _) hiF hb hmeas C hc _ x
  intro y
  have hr : (2:ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right 2 hm
  have he := K.longBoundary_estimate i (g i) y D hBN hBM hk hf hB hr hh hh' ht ht'
  simp only [Real.rpow_natCast] at he hC
  refine he.trans (mul_le_mul_of_nonneg_right hC ?_)
  exact integral_nonneg fun z => mul_nonneg (varphi_nonneg ht z) (hn _)

theorem moment_norm_bound {D : ℝ} (hBN : DistributionBounds D) (hBM : BrunnMinkowski)
    (H : DoubleSumInputs) (K : Body (n+1)) (hk : Isotropic K)
    (s : Finset (Fin (n+1))) {t h : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1) (g : Column (n+1)) (hg : ∀ i ∈ s, regular (g i))
    {k : ℕ} (hgq : InputsAt s (dy k) g) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 2^k)
    {C : ℝ} (hc : 0 ≤ C)
    (hC : let r : ℝ := ((2*m : ℕ) : ℝ)
          (2 ^ r * sectionWeightFactor D r h) * (18 / t) ≤ C ^ (2*m)) :
    eLpNorm (sumMom s (full s t) m (long K h g)) (pIndex (dy k) m) volume ≤
      (ENNReal.ofReal C * size s (dy k) g) ^ (2*m) := by
  let F := sumMom s (full s t ∘ convolution K) m g
  have hp := pow_nonneg hc (2*m)
  have he : eLpNorm (sumMom s (full s t) m (long K h g)) (pIndex (dy k) m) volume ≤
      eLpNorm ((C ^ (2*m)) • F) (pIndex (dy k) m) volume := by
    apply eLpNorm_mono
    · apply Finset.aestronglyMeasurable_fun_sum
      intro i hi
      let E : (s → ℝ) → Point (n+1) := fun z j => if hj : j ∈ s then z ⟨j,hj⟩ else 0
      have hmE : Measurable E := by
        apply Measurable.of_eval
        intro j
        by_cases hj : j ∈ s <;> simp only [E, hj, dite_true, dite_false]
        · exact measurable_pi_apply _
        · exact measurable_const
      have hme : Measurable (fun z : Point (n+1) × (s → ℝ) =>
          (∏ j, varphi t (z.2 j)) * moment m (long K h g i) (z.1 - E z.2)) := by
        apply Measurable.mul
        · exact Finset.measurable_fun_prod _ fun j _ => (continuous_varphi t).measurable.comp
            ((measurable_pi_apply j).comp measurable_snd)
        · exact ((long_measurable K i h _ (hg i hi).1).norm.pow_const (2*m)).comp
            (measurable_fst.sub (hmE.comp measurable_snd))
      exact hme.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    intro x
    have hz : 0 ≤ sumMom s (full s t) m (long K h g) x :=
      sum_nonneg fun _ _ => full_nonneg s ht (fun _ => pow_nonneg (norm_nonneg _) _) _
    rw [Real.norm_of_nonneg hz, Real.norm_eq_abs]
    exact (moment_comparison hBN hBM H.comparison K hk s ht ht' hh hh' g hg m hm hp hC x).trans
      (le_abs_self _)
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hp,
    ENNReal.ofReal_pow hc] at he
  rw [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_left
    ((H.body _ K hk s t ht ht' k m hm (index_ge hm hm') g hgq).trans
      (power_bound s g (dy k) m hm hgq)) bot_le)

theorem smoothing_dyadic (H : DoubleSumInputs) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
      colBound s (dy k) A (smooth s t) := by
  obtain ⟨A,hA,h⟩ := H.bourgain k
  refine ⟨A,hA,?_⟩
  intro d s t ht ht' f hf
  exact h d s t ht ht' f hf (size s (dy k) f) (fun m hm hm' =>
    (H.product d s t ht ht' k m hm (index_ge hm hm') f hf).trans
      (power_bound s f (dy k) m hm hf))

theorem long_dyadic {D : ℝ} (hD : 0 < D) (hBN : DistributionBounds D)
    (hBM : BrunnMinkowski) (H : DoubleSumInputs) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) (K : Body d), Isotropic K → ∀ (s : Finset (Fin d)) (R t h : ℝ),
      1 ≤ R → 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
      colBound s (dy k) (A * Real.sqrt (t⁻¹ * Real.log (2/h))) (longColumn s K R t h) := by
  obtain ⟨A,hA,hA'⟩ := H.bourgain k
  obtain ⟨B,hB,hB'⟩ := uniform_factor D hD k
  refine ⟨A*B, mul_pos hA hB, ?_⟩
  intro d K hk s R t h hR ht ht' hh hh' f hf
  cases d with
  | zero =>
    have he : s = ∅ := by ext i; exact Fin.elim0 i
    have hz (v : Column 0) : squareFn s v = 0 := by funext x; simp [he, squareFn]
    rw [hz, hz]
    exact ⟨aestronglyMeasurable_zero, by simp⟩
  | succ n =>
    let g := gaussian (n+1) R f
    let C := B * Real.sqrt (t⁻¹ * Real.log (2/h))
    have hc : 0 ≤ C := mul_nonneg hB.le (Real.sqrt_nonneg _)
    obtain ⟨hg, hgq, hlq, hg', he⟩ := H.gaussianFTC n K hk s R t h hR ht ht' hh hh'
      (dy k) (dy_ge k) f hf
    obtain ⟨hm,hn⟩ := hA' _ s t ht ht' (long K h g) hlq (ENNReal.ofReal C * size s (dy k) g)
      (fun m hp hp' => moment_norm_bound hBN hBM H K hk s ht ht' hh hh' g hg hgq m hp hp' hc
        (hB' m hp hp' t h ht ht' hh hh'))
    refine ⟨hm.congr he.symm, ?_⟩
    rw [eLpNorm_congr_ae he, mul_assoc A, ENNReal.ofReal_mul hA.le, mul_assoc]
    exact hn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg' bot_le) bot_le)

theorem dy_above (q : ℝ) : ∃ k : ℕ, q ≤ dy k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt q (by norm_num : (1:ℝ) < 2)
  refine ⟨k, ?_⟩
  simp only [dy, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  exact hk.le.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem increase {s : Finset (Fin d)} {q A B : ℝ} {T : Column d → Column d}
    (h : colBound s q A T) (hab : A ≤ B) : colBound s q B T := by
  intro f hf
  obtain ⟨hm, hn⟩ := h f hf
  exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hab) bot_le)⟩

end DoubleSum

/-- First conclusion of Corollary 5.5. -/
theorem smoothing_vector_bound (H : DoubleSumInputs) :
    ∀ q : ℝ, 2 ≤ q → ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ),
      0 < t → t ≤ 1 → colBound s q A (fun f i => smoothOther (s.erase i) t (f i)) := by
  intro q hq
  obtain ⟨k, hk⟩ := dy_above q
  obtain ⟨A,hA,hA'⟩ := smoothing_dyadic H 0
  obtain ⟨B,_,hB'⟩ := smoothing_dyadic H k
  refine ⟨max A B, lt_max_of_lt_left hA, ?_⟩
  intro d s t ht ht'
  apply H.interpolation d s t ht ht' (dy k) q hq hk _ (lt_max_of_lt_left hA)
  · apply increase _ (le_max_left A B)
    simpa [dy] using hA' d s t ht ht'
  · exact increase (hB' d s t ht ht') (le_max_right _ _)

/-- Second conclusion of Corollary 5.5 after Gaussian convolution. -/
theorem long_vector_bound {D : ℝ} (hD : 0 < D) (hBN : DistributionBounds D)
    (hBM : BrunnMinkowski) (H : DoubleSumInputs) :
    ∀ q : ℝ, 2 ≤ q → ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) (G : Body d), Isotropic G →
      ∀ (s : Finset (Fin d)) (R t h : ℝ), 1 ≤ R → 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
        colBound s q (A * Real.sqrt (t⁻¹ * Real.log (2/h))) (longColumn s G R t h) := by
  intro q hq
  obtain ⟨k, hk⟩ := dy_above q
  obtain ⟨A,hA,hA'⟩ := long_dyadic hD hBN hBM H 0
  obtain ⟨B,_,hB'⟩ := long_dyadic hD hBN hBM H k
  refine ⟨max A B, lt_max_of_lt_left hA, ?_⟩
  intro d G hG s R t h hR ht ht' hh hh'
  have hu : 0 < Real.sqrt (t⁻¹ * Real.log (2/h)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos ((one_lt_div hh).mpr (by linarith))))
  apply H.interpolationLong d G hG s R t h hR ht ht' hh hh' (dy k) q hq hk _
    (mul_pos (lt_max_of_lt_left hA) hu)
  · apply increase _ (mul_le_mul_of_nonneg_right (le_max_left A B) hu.le)
    simpa [dy] using hA' d G hG s R t h hR ht ht' hh hh'
  · exact increase (hB' d G hG s R t h hR ht ht' hh hh')
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le)

end Unconditional
