module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Unconditional.Paper
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-! Scalar Riesz–Thorin and measurable linearization of finite suprema. -/

noncomputable section
namespace PilotLean.B
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc
open scoped ENNReal

variable {d : ℕ} {ι : Type} {p q : ℝ}

/-- A maximizing choice with measurable fibres. Ties are resolved by the first
occurrence in a fixed enumeration. No measurable structure on ι is needed. -/
theorem measurable_argmax [Fintype ι] [Nonempty ι]
    (F : Point d → ι → ℂ) (hm : Measurable F) :
    ∃ k : Point d → ι, (∀ j, MeasurableSet {x | k x = j}) ∧
      ∀ x, ‖F x‖ = ‖F x (k x)‖ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hp : ∀ x, ∃ n : ℕ, ‖F x‖ = ‖F x (e n)‖ := by
    intro x
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun j => ‖F x j‖)
      Finset.univ_nonempty
    obtain ⟨n, rfl⟩ := he j
    exact ⟨n, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => hj i (Finset.mem_univ _)) (norm_le_pi_norm _ _)⟩
  have hfind : Measurable (fun x => Nat.find (hp x)) :=
    measurable_find hp fun n => measurableSet_eq_fun hm.norm
      ((measurable_pi_apply (e n)).comp hm).norm
  refine ⟨fun x => e (Nat.find (hp x)), fun j => ?_, fun x => Nat.find_spec (hp x)⟩
  exact hfind (t := {n | e n = j}) (Set.to_countable _).measurableSet

/-- Multiplication by a measurable indicator on the actual Lp quotient. -/
theorem restrict_op (p : ℝ) (s : Set (Point d)) (hs : MeasurableSet s) :
    ∃ T : ColumnCalc.End d p, ∀ f : X d p,
      ⇑(T f) =ᵐ[volume] s.indicator ⇑f := by
  let R (f : X d p) := ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp _
  have hr (f : X d p) : ⇑(R f) =ᵐ[volume] s.indicator ⇑f :=
    MemLp.coeFn_toLp _
  let L : X d p →ₗ[ℂ] X d p :=
    { toFun := R
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hr (f + g), hr f, hr g, Lp.coeFn_add f g,
          Lp.coeFn_add (R f) (R g)] with x h h₁ h₂ h₃ h₄
        rw [h, h₄, Pi.add_apply, h₁, h₂]
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h₃]
          rfl
        · simp [hx]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hr (c • f), hr f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (R f)] with x h h₁ h₂ h₃
        by_cases hx : x ∈ s <;> simp [h, h₃, h₁, hx, h₂] }
  refine ⟨L.mkContinuous 1 ?_, hr⟩
  intro f
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hr f] with x hx
  change ‖R f x‖ ≤ ‖f x‖
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

/-- Freeze a measurable selector before applying scalar interpolation. -/
theorem selected_op [Fintype ι] (k : Point d → ι)
    (hk : ∀ j, MeasurableSet {x | k x = j}) (U : ι → ColumnCalc.End d p) :
    ∃ T : ColumnCalc.End d p, ∀ f : X d p,
      ⇑(T f) =ᵐ[volume] fun x => U (k x) f x := by
  classical
  choose R hR using fun j => restrict_op p _ (hk j)
  refine ⟨∑ j, (R j).comp (U j), fun f => ?_⟩
  rw [sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h : ∀ᵐ x ∂volume, ∀ j, R j (U j f) x = {y | k y = j}.indicator ⇑(U j f) x :=
    ae_all_iff.mpr fun j => hR j _
  filter_upwards [h] with x hx
  rw [Finset.sum_apply]
  change ∑ j, R j (U j f) x = U (k x) f x
  rw [Finset.sum_eq_single (k x)]
  · rw [hx, Set.indicator_of_mem (by simp)]
  · intro j _ hj
    rw [hx, Set.indicator_of_notMem (by simpa using Ne.symm hj)]
  · simp

def ScalarAgree (U : ColumnCalc.End d p) (V : ColumnCalc.End d q) : Prop :=
  ∀ (f : X d p) (g : X d q), ⇑f =ᵐ[volume] g → ⇑(U f) =ᵐ[volume] V g

def ScalarBound (U : ColumnCalc.End d p) (A : ℝ) : Prop :=
  ∀ f : X d p, eLpNorm (U f) (lpIndex p) volume ≤
    ENNReal.ofReal A * eLpNorm f (lpIndex p) volume

theorem selected_agree [Fintype ι] {k : Point d → ι}
    {U : ι → ColumnCalc.End d p} {V : ι → ColumnCalc.End d q}
    {T : ColumnCalc.End d p} {S : ColumnCalc.End d q}
    (hT : ∀ f, ⇑(T f) =ᵐ[volume] fun x => U (k x) f x)
    (hS : ∀ g, ⇑(S g) =ᵐ[volume] fun x => V (k x) g x)
    (h : AgreeOnIntersection U V) : ScalarAgree T S := by
  intro f g hfg
  have he : ∀ᵐ x ∂volume, ∀ j, U j f x = V j g x :=
    ae_all_iff.mpr fun j => h j f g hfg
  filter_upwards [hT f, hS g, he] with x ht hs hx
  exact ht.trans ((hx (k x)).trans hs.symm)

theorem selected_bound [Fintype ι] {k : Point d → ι}
    {U : ι → ColumnCalc.End d p} {T : ColumnCalc.End d p} {A : ℝ}
    (hT : ∀ f, ⇑(T f) =ᵐ[volume] fun x => U (k x) f x)
    (h : FiniteSupNormBound U A) : ScalarBound T A := by
  intro f
  refine le_trans (eLpNorm_mono_ae (Lp.memLp (T f)).aestronglyMeasurable ?_) (h f)
  filter_upwards [hT f] with x hx
  rw [hx]
  exact norm_le_pi_norm (fun j => U j f x) (k x)

theorem empty_bound [Fintype ι] [IsEmpty ι] (W : ι → ColumnCalc.End d p) (C : ℝ) :
    FiniteSupNormBound W C := by
  intro f
  have he : (fun x => fun j => W j f x) = (0 : Point d → ι → ℂ) := by
    funext x j
    exact isEmptyElim j
  rw [he, eLpNorm_zero]
  exact bot_le

/-- Scalar interpolation for compatible continuous linear maps. -/
def ScalarRieszThorin : Prop :=
  ∀ (d : ℕ) (p q θ : ℝ), 1 < q → q < p → p < 2 →
    0 < θ → θ < 1 → 1 / p = (1-θ) / 2 + θ / q →
    ∀ (U : ColumnCalc.End d 2) (V : ColumnCalc.End d q)
      (W : ColumnCalc.End d p), ScalarAgree U V →
      ScalarAgree U W → ScalarAgree V W →
      ∀ A B : ℝ, 0 < A → 0 < B → ScalarBound U A → ScalarBound V B →
        ScalarBound W (A ^ (1-θ) * B ^ θ)

/-- Scalar interpolation implies the exact finite supremum statement of the project. -/
theorem finite_of_scalar (h : ScalarRieszThorin) : FiniteRieszThorin := by
  intro d ι inst p q θ hq hqp hp hθ hθ' he U V W huv huw hvw A B ha hb hu hv
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact empty_bound W _
  | inr hne =>
    intro f
    let F := fun (x : Point d) (j : ι) => W j f x
    have hm : Measurable F := Measurable.of_eval fun j => (Lp.stronglyMeasurable _).measurable
    obtain ⟨k, hk, hmax⟩ := measurable_argmax F hm
    obtain ⟨T, ht⟩ := selected_op k hk U
    obtain ⟨S, hs⟩ := selected_op k hk V
    obtain ⟨R, hr⟩ := selected_op k hk W
    have hR := h d p q θ hq hqp hp hθ hθ' he T S R
      (selected_agree ht hs huv) (selected_agree ht hr huw) (selected_agree hs hr hvw)
      A B ha hb (selected_bound ht hu) (selected_bound hs hv)
    refine le_trans (eLpNorm_mono_ae hm.aestronglyMeasurable ?_) (hR f)
    filter_upwards [hr f] with x hx
    rw [hx]
    exact (hmax x).le

/-! Scalar interpolation. -/

variable {r s : ℝ}

theorem finite_index (p : ℝ) : lpIndex p ≠ ∞ := by
  simp [lpIndex]

theorem nonzero_index (p : ℝ) : lpIndex p ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one (lpIndex_fact p).out)

theorem index_holder (h : Real.HolderConjugate p q) :
    ENNReal.HolderConjugate (lpIndex p) (lpIndex q) := by
  rw [lpIndex_eq (Real.holderConjugate_iff.mp h).1.le,
      lpIndex_eq (Real.holderConjugate_iff.mp h.symm).1.le]
  exact h.ennrealOfReal

def pairing (d : ℕ) (h : Real.HolderConjugate p q) :
    X d p →L[ℂ] X d q →L[ℂ] ℂ :=
  let _ := index_holder h
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume (lpIndex p) (lpIndex q)

theorem pairing_integral (h : Real.HolderConjugate p q) (f : X d p) (g : X d q) :
    pairing d h f g = ∫ x, f x * g x := by
  let _ := index_holder h
  exact (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral f g

theorem pairing_le (h : Real.HolderConjugate p q) (f : X d p) (g : X d q) :
    ‖pairing d h f g‖ ≤ ‖f‖ * ‖g‖ := by
  let _ := index_holder h
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hi : pairing d h f g = L1.integral (B.holder 1 f g) := by
    rw [pairing_integral, L1.integral_eq_integral]
    exact integral_congr_ae (B.coeFn_holder f g).symm
  rw [hi]
  refine (L1.norm_integral_le (B.holder 1 f g)).trans ?_
  refine (B.norm_holder_apply_apply_le f g).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ℂ ℂ))
    (norm_nonneg _)

theorem pairing_congr (h : Real.HolderConjugate p q) (h' : Real.HolderConjugate r s)
    {f : X d p} {g : X d q} {u : X d r} {v : X d s}
    (hf : ⇑f =ᵐ[volume] u) (hg : ⇑g =ᵐ[volume] v) :
    pairing d h f g = pairing d h' u v := by
  rw [pairing_integral, pairing_integral]
  exact integral_congr_ae (hf.mul hg)

theorem scalar_iff {A : ℝ} (ha : 0 ≤ A) (U : ColumnCalc.End d p) :
    ScalarBound U A ↔ ∀ f, ‖U f‖ ≤ A * ‖f‖ := by
  unfold ScalarBound
  apply forall_congr'
  intro f
  rw [← ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  rfl

theorem norm_power (hp : 1 < p) (hr : 1 < r) {f : X d p} {g : X d r}
    (h : ∀ᵐ x ∂volume, ‖g x‖ = ‖f x‖ ^ (p / r)) :
    ‖g‖ = ‖f‖ ^ (p / r) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : lpIndex r * ENNReal.ofReal (p / r) = lpIndex p := by
    rw [lpIndex_eq hr.le, lpIndex_eq hp.le, ← ENNReal.ofReal_mul hr0.le,
      mul_div_cancel₀ _ hr0.ne']
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_rpow,
      ← eLpNorm_norm g (Lp.aestronglyMeasurable _), eLpNorm_congr_ae h,
      eLpNorm_norm_rpow f (Lp.aestronglyMeasurable _) (div_pos hp0 hr0), he]

open scoped ComplexConjugate

theorem norm_integral (hp : 1 < p) (f : X d p) :
    ‖f‖ ^ p = ∫ x, ‖f x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have he : (lpIndex p).toReal = p := by
    rw [lpIndex_eq hp.le, ENNReal.toReal_ofReal hp0.le]
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ p := integral_nonneg fun _ => by positivity
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (nonzero_index _)
    (finite_index _), he, ENNReal.toReal_ofReal (by positivity), Real.rpow_inv_rpow hi hp0.ne']

/-- The norming functional, with no truncation near zero. -/
theorem dual_witness (h : Real.HolderConjugate p q) (f : X d p) :
    ∃ g : X d q, ‖g‖ = ‖f‖ ^ (p - 1) ∧ ‖pairing d h f g‖ = ‖f‖ ^ p := by
  have hp := (Real.holderConjugate_iff.mp h).1
  have hq := (Real.holderConjugate_iff.mp h.symm).1
  have hp0 : 0 < p := zero_lt_one.trans hp
  let G (x : Point d) := conj (f x) * ((‖f x‖ ^ (p - 2) : ℝ) : ℂ)
  have hg (x) : ‖G x‖ = ‖f x‖ ^ (p - 1) := by
    by_cases hz : f x = 0
    · simp [G, hz, Real.zero_rpow (sub_pos.mpr hp).ne']
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (norm_pos_iff.mpr hz),
      Real.rpow_one, mul_comm]
    simp [G, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have he (x) : f x * G x = ((‖f x‖ ^ p : ℝ) : ℂ) := by
    by_cases hz : f x = 0
    · simp [hz, Real.zero_rpow hp0.ne']
    dsimp [G]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      ← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hz), add_sub_cancel]
  have hdiv : lpIndex p / ENNReal.ofReal (p - 1) = lpIndex q := by
    rw [lpIndex_eq hp.le, lpIndex_eq hq.le, ← ENNReal.ofReal_div_of_pos h.sub_one_pos,
      ← h.conjugate_eq]
  have hmem := (Lp.memLp f).norm_rpow_div (ENNReal.ofReal (p - 1))
  rw [hdiv, ENNReal.toReal_ofReal h.sub_one_pos.le] at hmem
  have hG : MemLp G (lpIndex q) volume := by
    refine hmem.mono ?_ (ae_of_all _ fun x => ?_)
    · have hfm := (Lp.stronglyMeasurable f).measurable
      exact ((Complex.continuous_conj.measurable.comp hfm).mul
        (Complex.continuous_ofReal.measurable.comp (hfm.norm.pow_const _))).aestronglyMeasurable
    · rw [hg, Real.norm_of_nonneg (by positivity)]
  let g := hG.toLp G
  refine ⟨g, ?_, ?_⟩
  · rw [← h.div_conj_eq_sub_one]
    apply norm_power hp hq
    filter_upwards [hG.coeFn_toLp] with x hx
    change ‖hG.toLp G x‖ = _
    rw [hx, hg, h.div_conj_eq_sub_one]
  · have hh : pairing d h f g = ((‖f‖ ^ p : ℝ) : ℂ) := by
      rw [pairing_integral, norm_integral hp, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hG.coeFn_toLp] with x hx
      change f x * hG.toLp G x = _
      rw [hx, he]
    rw [hh, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_of_pairing_bound (h : Real.HolderConjugate p q) (f : X d p)
    {C : ℝ} (hc : 0 ≤ C) (hbound : ∀ g : X d q, ‖pairing d h f g‖ ≤ C * ‖g‖) :
    ‖f‖ ≤ C := by
  by_cases hz : f = 0
  · simpa [hz] using hc
  obtain ⟨g, hg, he⟩ := dual_witness h f
  have hb := hbound g
  rw [hg, he] at hb
  have hn := norm_pos_iff.mpr hz
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (p - 1))
  rwa [mul_comm ‖f‖, ← Real.rpow_add_one hn.ne', sub_add_cancel]

abbrev Simple (d : ℕ) (p : ℝ) :=
  Lp.simpleFunc ℂ (lpIndex p) (volume : Measure (Point d))

/-- Multiplication by an exponential, avoiding complex powers at zero. -/
def twist (b v : ℂ) : ℂ := Complex.exp ((Real.log ‖v‖ : ℂ) * (b - 1)) * v

theorem norm_twist (b v : ℂ) (hb : 0 < b.re) :
    ‖twist b v‖ = ‖v‖ ^ b.re := by
  by_cases hv : v = 0
  · simp [hv, twist, Real.zero_rpow hb.ne']
  have hv' := norm_pos_iff.mpr hv
  rw [twist, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re, Complex.one_re, ← Real.rpow_def_of_pos hv',
    ← Real.rpow_add_one hv'.ne', sub_add_cancel]

theorem atom_exists (f : Simple d p) (r : ℝ) (v : ℂ) :
    ∃ a : X d r, ⇑a =ᵐ[volume]
      (⇑(Lp.simpleFunc.toSimpleFunc f) ⁻¹' {v}).indicator (fun _ => v) := by
  let F := Lp.simpleFunc.toSimpleFunc f
  by_cases hv : v = 0
  · refine ⟨0, ?_⟩
    simpa [hv] using! Lp.coeFn_zero ℂ (lpIndex r) (volume : Measure (Point d))
  have hs := F.measurableSet_fiber v
  have hf := F.measure_preimage_lt_top_of_memLp (nonzero_index p) (finite_index p)
    (Lp.simpleFunc.memLp f) v hv
  exact ⟨indicatorConstLp _ hs hf.ne v, indicatorConstLp_coeFn⟩

/-- An entire curve with the same pointwise formula at all target exponents. -/
theorem curve_exists (f : Simple d p) (r : ℝ) (b : ℂ → ℂ) (hb : Differentiable ℂ b) :
    ∃ F : ℂ → X d r, Differentiable ℂ F ∧
      ∀ z, ⇑(F z) =ᵐ[volume] fun x => twist (b z) ((f : X d p) x) := by
  classical
  choose a ha using atom_exists f r
  let L := Lp.simpleFunc.toSimpleFunc f
  let c (v z : ℂ) := Complex.exp ((Real.log ‖v‖ : ℂ) * (b z - 1))
  refine ⟨fun z => ∑ v ∈ L.range, c v z • a v, ?_, ?_⟩
  · apply Differentiable.fun_sum
    intro v _
    dsimp [c]
    fun_prop
  · intro z
    refine (Lp.coeFn_finsetSum L.range (fun v => c v z • a v)).trans ?_
    have he : ∀ᵐ x ∂volume, ∀ v ∈ L.range, (c v z • a v : X d r) x =
        c v z * (⇑L ⁻¹' {v}).indicator (fun _ => v) x := by
      apply (ae_ball_iff (Finset.countable_toSet L.range)).mpr
      intro v _
      filter_upwards [Lp.coeFn_smul (c v z) (a v), ha v] with x hx hx'
      rw [hx, Pi.smul_apply, hx']
      rfl
    filter_upwards [he, Lp.simpleFunc.toSimpleFunc_eq_toFun f] with x hx hx'
    rw [Finset.sum_apply, Finset.sum_eq_single (L x)]
    · rw [hx _ (L.mem_range_self x), Set.indicator_of_mem (by simp)]
      rw [← hx']
      rfl
    · intro v hv hne
      rw [hx v hv, Set.indicator_of_notMem (by simpa using Ne.symm hne), mul_zero]
    · exact fun h => (h (L.mem_range_self x)).elim

end PilotLean.B
/-! Allow both exponents to vary. -/
namespace PilotLean.B.General
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc
open scoped ENNReal
open Complex.HadamardThreeLines
variable {d : ℕ} {ι : Type} {p q r s u v : ℝ}

def beta (p u q : ℝ) (z : ℂ) : ℂ := (p : ℂ) * ((1-z) / (u : ℂ) + z / (q : ℂ))

theorem beta_diff (p u q : ℝ) : Differentiable ℂ (beta p u q) := by
  unfold beta
  fun_prop

theorem beta_re (p q : ℝ) (z : ℂ) :
    (beta p u q z).re = p * ((1-z.re) / u + z.re / q) := by
  simp [beta, Complex.mul_re, Complex.div_ofReal_re]

theorem beta_mid {θ : ℝ} (hp : 1 < p) (he : 1 / p = (1-θ) / u + θ / q) :
    beta p u q (θ : ℂ) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  unfold beta
  norm_cast
  rw [← he, mul_one_div, div_self hp0.ne']

theorem dual_parameters {θ : ℝ} (hp : Real.HolderConjugate p r)
    (hq : Real.HolderConjugate q s) (hu : Real.HolderConjugate u v) (he : 1 / p = (1-θ) / u + θ / q) :
    1 / r = (1-θ) / v + θ / s := by
  rw [div_eq_mul_inv θ q, div_eq_mul_inv (1-θ) u, one_div] at he
  rw [div_eq_mul_inv θ s, div_eq_mul_inv (1-θ) v, one_div, ← hu.one_sub_inv, ← hp.one_sub_inv, ← hq.one_sub_inv, he]
  ring

def OnCurve (f : Simple d p) (u q : ℝ) (F : ℂ → X d r) : Prop :=
  ∀ z, ⇑(F z) =ᵐ[volume] fun x => twist (beta p u q z) ((f : X d p) x)

theorem curve_norm {f : Simple d p} {F : ℂ → X d r} (hf : OnCurve f u q F)
    (hp : 1 < p) (hr : 1 < r) {z : ℂ} (hz : (beta p u q z).re = p / r) :
    ‖F z‖ = ‖(f : X d p)‖ ^ (p / r) := by
  have hpos : 0 < (beta p u q z).re := by
    rw [hz]
    exact div_pos (zero_lt_one.trans hp) (zero_lt_one.trans hr)
  apply norm_power hp hr
  filter_upwards [hf z] with x hx
  rw [hx, norm_twist _ _ hpos, hz]

theorem curve_mid {f : Simple d p} {F : ℂ → X d p} (hf : OnCurve f u q F)
    (hp : 1 < p) {θ : ℝ} (he : 1 / p = (1-θ) / u + θ / q) :
    F θ = (f : X d p) := by
  apply Lp.ext
  filter_upwards [hf θ] with x hx
  rw [hx, beta_mid hp he]
  simp [twist]

theorem curve_bdd {f : Simple d p} {F : ℂ → X d r} (hf : OnCurve f u q F)
    (hd : Differentiable ℂ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous.comp Complex.continuous_ofReal).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  refine le_trans ?_ ((hC z.re hz).trans (le_max_left _ _))
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf z, hf (z.re : ℂ)] with x hx hy
  simp only [Function.comp_apply, hx, hy, twist, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, beta_re, le_refl]

theorem boundary_bound {a b C : ℝ} (hpr : Real.HolderConjugate p r)
    (hab : Real.HolderConjugate a b) {W : ColumnCalc.End d p} {U : ColumnCalc.End d a}
    (hag : ScalarAgree U W) (hc : 0 ≤ C) (hU : ScalarBound U C)
    {f : Simple d p} {g : Simple d r} {F : ℂ → X d p} {G : ℂ → X d r}
    (hf : OnCurve f u q F) (hg : OnCurve g v s G)
    {z : ℂ} (hz : (beta p u q z).re = p / a) (hz' : (beta r v s z).re = r / b) :
    ‖pairing d hpr (W (F z)) (G z)‖ ≤
      C * ‖(f : X d p)‖ ^ (p / a) * ‖(g : X d r)‖ ^ (r / b) := by
  obtain ⟨F', _, hF'⟩ := curve_exists f a _ (beta_diff p u q)
  obtain ⟨G', _, hG'⟩ := curve_exists g b _ (beta_diff r v s)
  have he := hag (F' z) (F z) ((hF' z).trans (hf z).symm)
  rw [← pairing_congr hab hpr he ((hG' z).trans (hg z).symm)]
  refine (pairing_le hab _ _).trans ?_
  have h₁ := curve_norm (u := u) (q := q) (f := f) (F := F') hF'
    (Real.holderConjugate_iff.mp hpr).1 (Real.holderConjugate_iff.mp hab).1 hz
  have h₂ := curve_norm (u := v) (q := s) (f := g) (F := G') hG'
    (Real.holderConjugate_iff.mp hpr.symm).1 (Real.holderConjugate_iff.mp hab.symm).1 hz'
  rw [← h₁, ← h₂]
  exact mul_le_mul_of_nonneg_right ((scalar_iff hc U).mp hU _) (norm_nonneg _)

theorem power_mix {θ A B x y : ℝ}
    (hp : 1 < p) (hr : 1 < r) (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 1 / p = (1-θ) / u + θ / q) (he' : 1 / r = (1-θ) / v + θ / s) :
    (A * x ^ (p / u) * y ^ (r / v)) ^ (1-θ) *
      (B * x ^ (p / q) * y ^ (r / s)) ^ θ =
      A ^ (1-θ) * B ^ θ * x * y := by
  have hx' : 0 ≤ x ^ (p / u) := by positivity
  have hy' : 0 ≤ y ^ (r / v) := by positivity
  have hx'' : 0 ≤ x ^ (p / q) := by positivity
  have hy'' : 0 ≤ y ^ (r / s) := by positivity
  have half {u v t w : ℝ} (hu : 1 < u) (ht : 0 ≤ t)
      (h : 1 / u = (1-θ) / w + θ / v) :
      (t ^ (u / w)) ^ (1-θ) * (t ^ (u / v)) ^ θ = t := by
    have hu0 : 0 < u := zero_lt_one.trans hu
    have heq : u / w * (1-θ) + u / v * θ = 1 := by
      calc
        _ = u * ((1-θ) / w + θ / v) := by ring
        _ = 1 := by rw [← h, mul_one_div, div_self hu0.ne']
    rw [← Real.rpow_mul ht, ← Real.rpow_mul ht, ← Real.rpow_add' ht (ne_of_eq_of_ne heq one_ne_zero), heq,
      Real.rpow_one]
  rw [Real.mul_rpow (mul_nonneg ha hx') hy', Real.mul_rpow ha hx',
      Real.mul_rpow (mul_nonneg hb hx'') hy'', Real.mul_rpow hb hx'']
  conv_rhs =>
    rw [← half hp hx he, ← half hr hy he']
  ring

theorem simple_estimate {θ A B : ℝ} (hpr : Real.HolderConjugate p r)
    (hqs : Real.HolderConjugate q s) (huv : Real.HolderConjugate u v) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (he : 1 / p = (1-θ) / u + θ / q)
    {U : ColumnCalc.End d u} {V : ColumnCalc.End d q} {W : ColumnCalc.End d p}
    (huw : ScalarAgree U W) (hvw : ScalarAgree V W)
    (ha : 0 < A) (hb : 0 < B) (hu : ScalarBound U A) (hv : ScalarBound V B)
    (f : Simple d p) (g : Simple d r) :
    ‖pairing d hpr (W (f : X d p)) (g : X d r)‖ ≤
      A ^ (1-θ) * B ^ θ * ‖(f : X d p)‖ * ‖(g : X d r)‖ := by
  have hp := (Real.holderConjugate_iff.mp hpr).1
  have hr := (Real.holderConjugate_iff.mp hpr.symm).1
  have he' := dual_parameters hpr hqs huv he
  obtain ⟨F, hdF, hf⟩ := curve_exists f p _ (beta_diff p u q)
  obtain ⟨G, hdG, hg⟩ := curve_exists g r _ (beta_diff r v s)
  change OnCurve f u q F at hf
  change OnCurve g v s G at hg
  let H := fun z => pairing d hpr (W (F z)) (G z)
  have hd : Differentiable ℂ H :=
    ((pairing d hpr).differentiable.comp (W.differentiable.comp hdF)).clm_apply hdG
  have hbounded : BddAbove ((norm ∘ H) '' verticalClosedStrip 0 1) := by
    obtain ⟨C, hC, hF⟩ := curve_bdd hf hdF
    obtain ⟨D, _, hG⟩ := curve_bdd hg hdG
    refine ⟨‖W‖ * C * D, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (pairing_le hpr _ _).trans ?_
    exact mul_le_mul ((W.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hF z hz) (norm_nonneg _))) (hG z hz)
      (norm_nonneg _) (by positivity)
  have hleft : ∀ z ∈ Complex.re ⁻¹' {0}, ‖H z‖ ≤
      A * ‖(f : X d p)‖ ^ (p / u) * ‖(g : X d r)‖ ^ (r / v) := by
    intro z hz
    change z.re = 0 at hz
    exact boundary_bound hpr huv huw ha.le hu hf hg
      (by rw [beta_re, hz]; ring) (by rw [beta_re, hz]; ring)
  have hright : ∀ z ∈ Complex.re ⁻¹' {1}, ‖H z‖ ≤
      B * ‖(f : X d p)‖ ^ (p / q) * ‖(g : X d r)‖ ^ (r / s) := by
    intro z hz
    change z.re = 1 at hz
    exact boundary_bound hpr hqs hvw hb.le hv hf hg
      (by rw [beta_re, hz]; ring) (by rw [beta_re, hz]; ring)
  have hm : (θ : ℂ) ∈ verticalClosedStrip 0 1 := ⟨hθ, hθ'⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' H hm hd.diffContOnCl
    hbounded hleft hright
  dsimp only [H, Complex.ofReal_re] at h
  rw [curve_mid hf hp he, curve_mid hg hr he',
      power_mix hp hr ha.le hb.le (norm_nonneg _) (norm_nonneg _) he he'] at h
  exact h

theorem scalar_general {θ A B : ℝ} (hp : 1 < p) (hu' : 1 < u) (hq : 1 < q)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (he : 1 / p = (1-θ) / u + θ / q)
    {U : ColumnCalc.End d u} {V : ColumnCalc.End d q} {W : ColumnCalc.End d p}
    (huw : ScalarAgree U W) (hvw : ScalarAgree V W)
    (ha : 0 < A) (hb : 0 < B) (hu : ScalarBound U A) (hv : ScalarBound V B) :
    ScalarBound W (A ^ (1-θ) * B ^ θ) := by
  have huv := Real.HolderConjugate.conjExponent hu'
  have hpr := Real.HolderConjugate.conjExponent hp
  have hqs := Real.HolderConjugate.conjExponent hq
  let C := A ^ (1-θ) * B ^ θ
  have hc : 0 ≤ C := by unfold C; positivity
  apply (scalar_iff hc W).mpr
  intro f
  apply (Lp.simpleFunc.denseRange (E := ℂ) (μ := (volume : Measure (Point d)))
    (finite_index p)).induction_on (p := fun v => ‖W v‖ ≤ C * ‖v‖) f
  · exact isClosed_le W.continuous.norm (continuous_const.mul continuous_norm)
  intro u
  apply norm_of_pairing_bound hpr _ (mul_nonneg hc (norm_nonneg _))
  intro g
  apply (Lp.simpleFunc.denseRange (E := ℂ) (μ := (volume : Measure (Point d)))
    (finite_index p.conjExponent)).induction_on
    (p := fun v => ‖pairing d hpr (W (u : X d p)) v‖ ≤ C * ‖(u : X d p)‖ * ‖v‖) g
  · exact isClosed_le (pairing d hpr _).continuous.norm (continuous_const.mul continuous_norm)
  intro v
  exact simple_estimate hpr hqs huv hθ hθ' he huw hvw ha hb hu hv u v

end PilotLean.B.General

namespace PilotLean.B
open Unconditional

theorem scalar : ScalarRieszThorin := by
  intro d p q θ hq hqp _ hθ hθ' he U V W _ huw hvw A B ha hb hu hv
  exact General.scalar_general (hq.trans hqp) (by norm_num) hq hθ.le hθ'.le he huw hvw ha hb hu hv

theorem solved : Unconditional.FiniteRieszThorin := finite_of_scalar scalar

end PilotLean.B
end
