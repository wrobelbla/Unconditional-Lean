module

public import Unconditional.Operators
public import Unconditional.Scores
public import Unconditional.LinearYoung

@[expose] public section

/-! Fourier multipliers used in §4. This module separates two classical
functional-analytic inputs from the construction of the operators T_R P_v
and their finite differences. -/

noncomputable section
namespace Unconditional
open Finset MeasureTheory ProbabilityTheory
open scoped FourierTransform SchwartzMap ENNReal RealInnerProductSpace

abbrev MultiplierOp (d : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)] :=
  Lp ℂ a (volume : Measure (Euclid d)) →L[ℂ] Lp ℂ a (volume : Measure (Euclid d))

def HasSymbol {d : ℕ} {a : ℝ≥0∞} [Fact (1 ≤ a)] (T : MultiplierOp d a)
    (m : Point d → ℂ) : Prop :=
  ∀ f : 𝓢(Euclid d, ℂ), ∃ g : Euclid d → ℂ, Continuous g ∧ Integrable g ∧
    (T (f.toLp a volume) : Euclid d → ℂ) =ᵐ[volume] g ∧
    (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) ∧
    ∀ᵐ ξ, 𝓕 g ξ = m (fun j => ξ j) * 𝓕 f ξ

variable {d : ℕ} {a : ℝ≥0∞} [Fact (1 ≤ a)] {T U : MultiplierOp d a}
    {m n : Point d → ℂ}

theorem HasSymbol.add (ht : HasSymbol T m) (hu : HasSymbol U n) :
    HasSymbol (T + U) (fun ξ => m ξ + n ξ) := by
  intro f
  obtain ⟨g, hg, gi, he, ⟨B,hB⟩, hf⟩ := ht f
  obtain ⟨k, hk, ki, he', ⟨D,hD⟩, hf'⟩ := hu f
  refine ⟨g+k, hg.add hk, gi.add ki, ?_, ⟨B+D, fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hD x))⟩, ?_⟩
  · rw [add_apply]
    exact (Lp.coeFn_add _ _).trans (he.add he')
  · have hs : 𝓕 (g+k) = 𝓕 g + 𝓕 k :=
      VectorFourier.fourierIntegral_add (e := Real.fourierChar) (L := innerₗ (Euclid d))
        Real.continuous_fourierChar (by exact continuous_fst.inner continuous_snd) gi ki
    filter_upwards [hf, hf'] with ξ h₁ h₂
    rw [hs, Pi.add_apply, h₁, h₂, add_mul]

set_option maxHeartbeats 600000 in
theorem HasSymbol.real_smul (ht : HasSymbol T m) (c : ℝ) :
    HasSymbol (c • T) (fun ξ => ↑c * m ξ) := by
  intro f
  obtain ⟨g, hg, gi, he, ⟨B,hB⟩, hf⟩ := ht f
  refine ⟨c • g, hg.const_smul c, gi.smul c, ?_, ⟨‖c‖*B, fun x => (norm_smul_le c (g x)).trans
    (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg c))⟩, ?_⟩
  · rw [smul_apply]
    exact (Lp.coeFn_smul _ _).trans (he.const_smul c)
  · filter_upwards [hf] with ξ h
    rw [mul_assoc, ← h, Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring

theorem HasSymbol.finite {s : Finset ℕ} {A : ℕ → MultiplierOp d a} {b : ℕ → Point d → ℂ}
    (h : ∀ j ∈ s, HasSymbol (A j) (b j)) :
    HasSymbol (∑ j ∈ s, A j) (fun ξ => ∑ j ∈ s, b j ξ) := by
  induction s using Finset.induction_on with
  | empty =>
    intro f
    refine ⟨0, continuous_const, integrable_zero _ _ _, ?_, ⟨0,fun _ => by simp⟩, ?_⟩
    · simp only [sum_empty, zero_apply]
      exact Lp.coeFn_zero _ _ _
    · filter_upwards with ξ
      simp [Real.fourier_eq']
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

private theorem gaussian_coord (ξ : Point d) (j : Fin d) :
    (∫ x, Complex.exp (↑(-2 * Real.pi * dot (Pi.single j x) ξ) * Complex.I)
      ∂gaussianReal 0 heatVariance) = ↑(Real.exp (-Real.pi * ξ j ^ 2)) := by
  have he (x : ℝ) : dot (Pi.single j x) ξ = x * ξ j := by
    unfold dot
    rw [sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · simp
  rw [← show charFun (gaussianReal 0 heatVariance) (-2 * Real.pi * ξ j) =
      (∫ x, Complex.exp (↑(-2 * Real.pi * dot (Pi.single j x) ξ) * Complex.I)
        ∂gaussianReal 0 heatVariance) by
        rw [charFun_apply]
        apply integral_congr_ae
        filter_upwards with x
        rw [he, show inner ℝ x (-2 * Real.pi * ξ j) = (-2 * Real.pi * ξ j) * x from rfl]
        ring_nf]
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  rw [show (heatVariance : ℝ) = (2 * Real.pi)⁻¹ from rfl]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

/-- Cowling's functional calculus specialized to the heat semigroup,
with bounded holomorphic function z ↦ √z exp(-πz). The realization includes
the regularity on test functions of this particular multiplier. -/
def CowlingHeat : Prop :=
  ∀ p : ℝ, 1 < p → ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)],
    a = ENNReal.ofReal p → ∀ t : ℝ, 0 < t →
    ∃ T : MultiplierOp d a, ‖T‖ ≤ B ∧
      HasSymbol T (fun ξ => ↑(Real.sqrt (t * ∑ j, ξ j ^ 2) *
        Real.exp (-Real.pi * (t * ∑ j, ξ j ^ 2))))

/-- The probability-measure case of Young's inequality, together with the
convolution identity for the Fourier transform. Here the probability on ℝᵈ
is the pushforward of μ under z. -/
def YoungFourier : Prop :=
  ∀ (d : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)], 1 < a → a < ⊤ →
    ∀ (T : MultiplierOp d a) (m : Point d → ℂ), HasSymbol T m →
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (z : X → Point d), Measurable z →
    ∃ U : MultiplierOp d a, ‖U‖ ≤ ‖T‖ ∧
      HasSymbol U (fun ξ => m ξ *
        ∫ x, Complex.exp (↑(-2 * Real.pi * dot (z x) ξ) * Complex.I) ∂μ)

theorem young_fourier : YoungFourier := by
  intro d a _ ha ha' T m ht X _ μ _ z hz
  let u := fun x => (WithLp.equiv 2 (Point d)).symm (z x)
  have hu : Measurable u :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp hz
  obtain ⟨C,hC,hc⟩ := ProbConv.young (μ := μ) ha.le ha' hu
  refine ⟨C.comp T, (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans_eq (one_mul _)), ?_⟩
  intro f
  obtain ⟨g,hg,hi,he,⟨B,hB⟩,hf⟩ := ht f
  obtain ⟨h₁,h₂⟩ := ProbConv.fourier_smooth (μ := μ) hu hi
  refine ⟨ProbConv.smooth μ u g, ProbConv.smooth_continuous hu hg hB, h₁,
    (hc _).trans (ProbConv.smooth_congr he hu), ⟨B,ProbConv.smooth_bound hu hg hB⟩, ?_⟩
  filter_upwards [hf] with ξ hξ
  have heq (x : X) : ⟪u x,ξ⟫ = dot (z x) (fun j => ξ j) := by
    rw [PiLp.inner_apply, dot]
    refine sum_congr rfl fun j _ => ?_
    exact mul_comm (ξ j) (z x j)
  rw [h₂, hξ]
  simp_rw [heq]
  ring

/-- Riesz–Thorin for any three realizations with a common symbol. -/
def RieszThorinSymbols : Prop :=
  ∀ p q θ : ℝ, 1 < q → q < p → p < 2 → 0 < θ → θ < 1 →
    1 / p = (1-θ) / 2 + θ / q → ∀ (d : ℕ) (m : Point d → ℂ)
      (T : MultiplierOp d (lpIndex p)) (U : MultiplierOp d (lpIndex q)) (V : MultiplierOp d 2),
    HasSymbol T m → HasSymbol U m → HasSymbol V m → ‖T‖ ≤ ‖V‖ ^ (1-θ) * ‖U‖ ^ θ

structure LinearInputs : Prop where
  cowling : CowlingHeat
  interpolation : RieszThorinSymbols

def radial (d : ℕ) (R : ℝ) (ξ : Point d) : ℂ :=
  ↑(Real.sqrt (∑ j, ξ j ^ 2) * Real.exp (-Real.pi * (∑ j, ξ j ^ 2) / R ^ 2))

theorem radial_estimate (hc : CowlingHeat) (p : ℝ) (hp : 1 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)], a = ENNReal.ofReal p →
      ∀ R : ℝ, 0 < R → ∃ T : MultiplierOp d a, ‖T‖ ≤ B * R ∧ HasSymbol T (radial d R) := by
  obtain ⟨B,hB,h⟩ := hc p hp
  refine ⟨B,hB,?_⟩
  intro d a _ ha R hR
  obtain ⟨T, hn, ht⟩ := h d a ha (R^2)⁻¹ (by positivity)
  refine ⟨R • T, ?_, ?_⟩
  · apply (norm_smul_le R T).trans
    rw [Real.norm_of_nonneg hR.le, mul_comm B]
    exact mul_le_mul_of_nonneg_left hn hR.le
  · convert ht.real_smul R using 1
    ext1 ξ
    have e : (R^2)⁻¹ * (∑ j, ξ j ^ 2) = (∑ j, ξ j ^ 2) / R^2 := by rw [div_eq_inv_mul]
    rw [radial, e, Real.sqrt_div (sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sqrt_sq hR.le, ← mul_div_assoc, ← Complex.ofReal_mul]
    congr 1
    field_simp

/-- Compose with a convex combination of the identity and the heat in
coordinate j. This step does not change the operator norm bound. -/
private theorem mix_coordinate (hy : YoungFourier) (ha : 1 < a) (ha' : a < ⊤)
    (ht : HasSymbol T m) (j : Fin d) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ U : MultiplierOp d a, ‖U‖ ≤ ‖T‖ ∧
      HasSymbol U (fun ξ => m ξ * ↑(1 - v * heatGap ξ j)) := by
  have hm : Measurable (fun x : ℝ => (Pi.single j x : Point d)) := by
    refine Measurable.of_eval fun k => ?_
    by_cases h : k = j
    · subst k
      simp only [Pi.single_eq_same]
      exact measurable_id
    · simp only [Pi.single_eq_of_ne h]
      exact measurable_const
  obtain ⟨U,hn,hu⟩ := hy d a ha ha' T m ht ℝ (gaussianReal 0 heatVariance) _ hm
  refine ⟨(1-v) • T + v • U,?_,?_⟩
  · apply (norm_add_le _ _).trans
    apply (add_le_add (norm_smul_le (1-v) T) (norm_smul_le v U)).trans
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv'),
      Real.norm_of_nonneg hv]
    linarith only [mul_le_mul_of_nonneg_left hn hv]
  · convert (ht.real_smul (1-v)).add (hu.real_smul v) using 1
    ext1 ξ
    rw [gaussian_coord, heatGap]
    push_cast
    ring

private theorem mix_product (hy : YoungFourier) (ha : 1 < a) (ha' : a < ⊤)
    (ht : HasSymbol T m) (s : Finset (Fin d)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ U : MultiplierOp d a, ‖U‖ ≤ ‖T‖ ∧
      HasSymbol U (fun ξ => m ξ * ↑(splitSymbol s (heatGap ξ) v)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T, le_rfl, by simpa [splitSymbol] using ht⟩
  | @insert j s hj ih =>
    obtain ⟨V,hV,hv₁⟩ := ih
    obtain ⟨U,hU,hu⟩ := mix_coordinate hy ha ha' hv₁ j hv hv'
    refine ⟨U,hU.trans hV,?_⟩
    convert hu using 1
    ext1 ξ
    simp only [splitSymbol, prod_insert hj, Complex.ofReal_mul]
    ring


theorem smoothed_estimate (h : LinearInputs) (p : ℝ) (hp : 1 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Index) (a : ℝ≥0∞) [Fact (1 ≤ a)],
    a = ENNReal.ofReal p → ∀ R v : ℝ, 0 < R → 0 ≤ v → v ≤ 1 →
    ∃ T : MultiplierOp i.d a, ‖T‖ ≤ B * R ∧ HasSymbol T (smoothedSymbol i R v) := by
  obtain ⟨B,hB,hT⟩ := radial_estimate h.cowling p hp
  refine ⟨B,hB,?_⟩
  intro i a _ ha R v hR hv hv'
  have ha₁ : 1 < a := ha.symm ▸ ENNReal.one_lt_ofReal.mpr hp
  have ha₂ : a < ⊤ := ha.symm ▸ ENNReal.ofReal_lt_top
  obtain ⟨T,hn,ht⟩ := hT i.d a ha R hR
  obtain ⟨V,hV,hv₁⟩ := young_fourier i.d a ha₁ ha₂ T _ ht _ i.G.uniform id measurable_id
  have hμ : i.G.uniform = volume.restrict i.G.carrier := by
    rw [Body.uniform, i.iso.1, inv_one, one_smul]
  rw [hμ] at hv₁
  obtain ⟨U,hU,hu⟩ := mix_product young_fourier ha₁ ha₂ hv₁ univ hv hv'
  exact ⟨U, hU.trans (hV.trans hn), hu⟩

theorem finite_differences {i : Index} {N : ℕ} {R u : ℝ}
    (hu : 0 < u) (hNu : N * u ≤ 1) (T : ℝ → MultiplierOp i.d a)
    (ht : ∀ v, 0 ≤ v → v ≤ 1 → HasSymbol (T v) (smoothedSymbol i R v)) :
    HasSymbol (∑ n ∈ range (N + 1), ((-1 : ℝ) ^ n * (N.choose n : ℝ)) • T (n * u))
      (firstSymbol i.G N R u) := by
  let b := fun (n : ℕ) (ξ : Point i.d) =>
    Complex.ofReal ((-1 : ℝ) ^ n * (N.choose n : ℝ)) * smoothedSymbol i R (n * u) ξ
  have he : firstSymbol i.G N R u = (fun ξ => ∑ n ∈ range (N+1), b n ξ) := by
    ext1 ξ
    rw [firstSymbol, dif_eq_sum, Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [b, smoothedSymbol, zero_add, Complex.ofReal_mul]
    ring
  rw [he]
  apply HasSymbol.finite
  intro n hn
  have hn' : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
  have he' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn') hu.le).trans hNu
  exact (ht (n * u) (by positivity) he').real_smul _

private theorem linear_family (h : LinearInputs) (p : ℝ) :
    ∃ G : ∀ i : Index, ℝ → ℝ → Op p i, 1 < p →
      ∃ B : ℝ, 0 < B ∧ ∀ (i : Index) (R v : ℝ), 1 ≤ R → 0 ≤ v → v ≤ 1 →
        ‖G i R v‖ ≤ B * R ∧ HasSymbol (G i R v) (smoothedSymbol i R v) := by
  by_cases hp : 1 < p
  · obtain ⟨B,hB,H⟩ := smoothed_estimate h p hp
    have H' (i : Index) (R v : ℝ) :
        ∃ T : Op p i, 1 ≤ R → 0 ≤ v → v ≤ 1 →
          ‖T‖ ≤ B * R ∧ HasSymbol T (smoothedSymbol i R v) := by
      by_cases hg : 1 ≤ R ∧ 0 ≤ v ∧ v ≤ 1
      · obtain ⟨T,ht⟩ := H i (lpIndex p) (lpIndex_eq hp.le) R v (zero_lt_one.trans_le hg.1) hg.2.1 hg.2.2
        exact ⟨T, fun _ _ _ => ht⟩
      · exact ⟨0, fun h₁ h₂ h₃ => False.elim (hg ⟨h₁,h₂,h₃⟩)⟩
    choose G hG using H'
    exact ⟨G, fun _ => ⟨B,hB,hG⟩⟩
  · exact ⟨fun _ _ _ => 0, fun h₁ => False.elim (hp h₁)⟩

theorem operators_with_symbol (h : LinearInputs) :
    ∃ F : Operators, (∀ p : ℝ, 1 < p → p < 2 → ∀ (i : Index) (R v : ℝ),
      1 ≤ R → 0 ≤ v → v ≤ 1 → HasSymbol (F p i R v) (smoothedSymbol i R v)) ∧
      Realizes F ∧ LinearEstimate F ∧ Interpolates F := by
  choose F hF using linear_family h
  have hr (p : ℝ) (hp : 1 < p) (i : Index) (R v : ℝ) (hR : 1 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
      HasSymbol (F p i R v) (smoothedSymbol i R v) := by
    obtain ⟨_,_,H⟩ := hF p hp
    exact (H i R v hR hv hv').2
  have hr' : Realizes F := by
    intro p hp _ i R v hR hv hv' f
    obtain ⟨g, hg, hi, he, _, hf⟩ := hr p hp i R v hR hv hv' f
    exact ⟨g,hg,hi,he,hf⟩
  refine ⟨F, fun p hp _ => hr p hp, hr', ?_, ?_⟩
  · intro p hp _
    obtain ⟨B,hB,H⟩ := hF p hp
    exact ⟨B,hB, fun i R v hR hv hv' => (H i R v hR hv hv').1⟩
  intro p q θ hq hqp hp₂ hθ hθ' he i N R u _ hR hu hNu
  obtain ⟨_,_,H⟩ := smoothed_estimate h 2 (by norm_num)
  have H' (v : ℝ) : ∃ T : HilbertOp i, 0 ≤ v → v ≤ 1 →
      HasSymbol T (smoothedSymbol i R v) := by
    by_cases hv : 0 ≤ v ∧ v ≤ 1
    · obtain ⟨T,_,ht⟩ := H i 2 (by norm_num) R v (zero_lt_one.trans_le hR) hv.1 hv.2
      exact ⟨T,fun _ _ => ht⟩
    · exact ⟨0, fun h₁ h₂ => False.elim (hv ⟨h₁,h₂⟩)⟩
  choose T hT using H'
  have hv := finite_differences (i := i) hu hNu T hT
  refine ⟨_,?_, h.interpolation p q θ hq hqp hp₂ hθ hθ' he i.d
    (firstSymbol i.G N R u) _ _ _ ?_ ?_ hv⟩
  · intro f
    obtain ⟨g,hg,hi,he,_,hf⟩ := hv f
    exact ⟨g,hg,hi,he,hf⟩
  · exact finite_differences (i := i) hu hNu (F p i R)
      (fun v => hr p (hq.trans hqp) i R v hR)
  · exact finite_differences (i := i) hu hNu (F q i R)
      (fun v => hr q hq i R v hR)

theorem operators_of_linear_inputs (h : LinearInputs) :
    ∃ F : Operators, Realizes F ∧ LinearEstimate F ∧ Interpolates F := by
  obtain ⟨F,_,hr⟩ := operators_with_symbol h
  exact ⟨F,hr⟩

end Unconditional
