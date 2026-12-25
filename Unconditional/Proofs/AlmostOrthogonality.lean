module

public import Unconditional.Proofs.FourierPhase
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Unconditional.Proofs.BrunnMinkowski

@[expose] public section

/-! Single-scale L² maximal bound and the decay of the one-dimensional marginal. -/

noncomputable section
namespace PilotLean.D
open MeasureTheory Unconditional Unconditional.Reduction
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem square_norm {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => ‖f x‖ ^ 2) 1 μ = eLpNorm f 2 μ ^ 2 := by
  simpa [Real.rpow_two, ENNReal.rpow_two] using
    eLpNorm_norm_rpow (p := 1) (q := 2) f hf (by norm_num)

/-- A one-sided estimate avoids a second Hölder term. -/
theorem square_step (u v : ℂ) :
    ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + (‖v‖ * ‖v-u‖ + ‖v‖ * ‖v-u‖) := by
  nlinarith [mul_le_mul_of_nonneg_left (norm_sub_norm_le v u) (norm_nonneg v),
    sq_nonneg (‖u‖ - ‖v‖)]

theorem cost {u v : X → ℂ} (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x => ‖v x‖ * ‖v x - u x‖) 1 μ ≤
      eLpNorm v 2 μ * eLpNorm (v - u) 2 μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    hv.norm (hv.sub hu).norm
  rw [eLpNorm_norm _ hv, eLpNorm_norm _ (hv.sub hu)] at h
  exact h

/-- Finite-scale maximal estimate in squared form. N is the input norm. -/
theorem finite_energy (F : ℝ → X → ℂ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (N : ℝ≥0∞)
    (hm : ∀ t ∈ Set.Icc (1:ℝ) 2, AEStronglyMeasurable (F t) μ)
    (hA : ∀ t ∈ Set.Icc (1:ℝ) 2, eLpNorm (F t) 2 μ ≤ ENNReal.ofReal A * N)
    (hB : ∀ s ∈ Set.Icc (1:ℝ) 2, ∀ t ∈ Set.Icc (1:ℝ) 2, s ≤ t →
      eLpNorm (F t - F s) 2 μ ≤ ENNReal.ofReal (B * (t-s)) * N)
    (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Set.Icc (1:ℝ) 2) :
    ∃ s ∈ Set.Icc (1:ℝ) 2, (s = 1 ∨ s ∈ S) ∧
      ∃ g : X → ℝ, AEStronglyMeasurable g μ ∧
        eLpNorm g 1 μ ≤ ENNReal.ofReal (A^2 + 2*A*B*(s-1)) * N^2 ∧
        (∀ x, ‖F s x‖^2 ≤ g x) ∧ ∀ t ∈ S, ∀ x, ‖F t x‖^2 ≤ g x := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h1 : (1:ℝ) ∈ Set.Icc (1:ℝ) 2 := ⟨le_rfl, by norm_num⟩
    refine ⟨1, h1, Or.inl rfl, fun x => ‖F 1 x‖^2, (hm 1 h1).norm.pow 2, ?_,
      fun x => le_rfl, by simp⟩
    rw [square_norm (hm 1 h1), sub_self, mul_zero, add_zero, ENNReal.ofReal_pow ha,
      ← mul_pow]
    exact ENNReal.pow_le_pow_left (hA 1 h1)
  | insert t S ht ih =>
    have hT := hS t (Finset.mem_insert_self _ _)
    obtain ⟨s,hs,hsmax,g,hg,hgn,hgs,hgu⟩ := ih (fun u hu => hS u (Finset.mem_insert_of_mem hu))
    -- To compare with the new time, the previous endpoint must be sampled or 1.
    have hst : s ≤ t := by
      rcases hsmax with rfl | hu
      · exact hT.1
      · exact (ht s hu).le
    let w := fun x => ‖F t x‖ * ‖F t x - F s x‖
    have hw : AEStronglyMeasurable w μ :=
      (hm t hT).norm.mul ((hm t hT).sub (hm s hs)).norm
    have hw0 (x) : 0 ≤ w x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hstep (x) : ‖F t x‖^2 ≤ g x + (w x + w x) :=
      (square_step _ _).trans (add_le_add (hgs x) le_rfl)
    refine ⟨t,hT,Or.inr (Finset.mem_insert_self _ _),g + (w + w),hg.add (hw.add hw),
      ?_, hstep, ?_⟩
    · have hcost : eLpNorm w 1 μ ≤ ENNReal.ofReal (A * (B * (t-s))) * N^2 := by
        refine (cost (hm s hs) (hm t hT)).trans ?_
        rw [ENNReal.ofReal_mul ha, sq, mul_mul_mul_comm]
        exact mul_le_mul (hA t hT) (hB s hs t hT hst) bot_le bot_le
      have hs0 := sub_nonneg.mpr hs.1
      have hts := sub_nonneg.mpr hst
      refine (eLpNorm_add_le le_rfl).trans (add_le_add hgn
        ((eLpNorm_add_le le_rfl).trans (add_le_add hcost hcost)) |>.trans ?_)
      rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact le_of_eq (by ring_nf)
    · intro u hu x
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hstep x
      · exact (hgu u hu x).trans (le_add_of_nonneg_right (add_nonneg (hw0 x) (hw0 x)))
/-- Uniform fixed-radius and L²-Lipschitz estimates suffice on the window. -/
theorem window {d : ℕ} (T : Family d) {A B K : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hk : 0 ≤ K) (hK : A^2 + 2*A*B ≤ K^2)
    (h : ∀ f : Point d → ℂ, MemLp f 2 volume →
      (∀ t ∈ Set.Icc (1:ℝ) 2, AEStronglyMeasurable (T f t) volume ∧
        eLpNorm (T f t) 2 volume ≤ ENNReal.ofReal A * eLpNorm f 2 volume) ∧
      (∀ s ∈ Set.Icc (1:ℝ) 2, ∀ t ∈ Set.Icc (1:ℝ) 2, s ≤ t →
        eLpNorm (T f t - T f s) 2 volume ≤
          ENNReal.ofReal (B * (t-s)) * eLpNorm f 2 volume)) :
    bound (cut T) 2 K := by
  intro f hf S
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [h2] at hf ⊢
  obtain ⟨hF,hB⟩ := h f hf
  let R := (S.image (fun q : ℚ => (q : ℝ))).filter (· ∈ Set.Icc (1:ℝ) 2)
  obtain ⟨s,hs,_,g,hg,hgn,hgs,hgu⟩ := finite_energy (T f) ha hb (eLpNorm f 2 volume)
    (fun t ht => (hF t ht).1) (fun t ht => (hF t ht).2) hB R
    (fun _ ht => (Finset.mem_filter.mp ht).2)
  have hg0 (x) : 0 ≤ g x := (sq_nonneg _).trans (hgs x)
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hg
  refine ⟨fun x => Real.sqrt (g x),hm,?_,?_⟩
  · apply (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ← square_norm hm, mul_pow, ← ENNReal.ofReal_pow hk]
    have he : (fun x => ‖Real.sqrt (g x)‖ ^ 2) = g := by
      funext x
      simp [Real.norm_eq_abs, Real.sq_sqrt (hg0 x)]
    rw [he]
    apply hgn.trans
    refine mul_le_mul ?_ le_rfl bot_le bot_le
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
      (by linarith [hs.2]))) hK
  · refine Filter.Eventually.of_forall fun x r => ?_
    unfold cut
    split
    next ht =>
      exact Real.le_sqrt_of_sq_le (hgu _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨r.val,r.property.1,rfl⟩,ht⟩) x)
    next => simp

open ColumnCalc
open scoped FourierTransform SchwartzMap RealInnerProductSpace
variable {d : ℕ}

abbrev Act (d : ℕ) := (Point d → ℂ) → Point d → ℂ

/-- Keep the physical action on arbitrary representatives when composing symbols. -/
def Models (U : Act d) (m : Point d → ℂ) : Prop :=
  ∃ T : MultiplierOp d 2, HasSymbol T m ∧
    ∀ (v : Space2 d) (f : Point d → ℂ), ⇑v =ᵐ[volume] f ∘ toPt d →
      ⇑(T v) =ᵐ[volume] U f ∘ toPt d

variable {U V : Act d} {m n : Point d → ℂ}

theorem models_id : Models (d := d) id (fun _ => 1) := by
  refine ⟨ContinuousLinearMap.id ℂ _, ?_, fun _ _ h => h⟩
  intro f
  refine ⟨f, f.continuous, f.integrable, f.coeFn_toLp 2 volume, ?_, ?_⟩
  · exact ⟨_,fun x => f.norm_le_seminorm ℂ x⟩
  · filter_upwards with ξ
    simp only [one_mul]; rfl

theorem Models.sub (h : Models U m) (k : Models V n) : Models (U - V) (m - n) := by
  obtain ⟨T,ht,ht'⟩ := h
  obtain ⟨W,hw,hw'⟩ := k
  refine ⟨T-W,?_,fun v f hv => (Lp.coeFn_sub _ _).trans ((ht' v f hv).sub (hw' v f hv))⟩
  have hw1 := hw.real_smul (-1)
  have hw2 : (-1:ℝ) • W = -W := by
    apply ContinuousLinearMap.ext
    intro x
    change (-1:ℝ) • (W x) = -(W x)
    exact neg_one_smul ℝ (W x)
  rw [hw2] at hw1
  simpa [sub_eq_add_neg, Pi.neg_def, Pi.add_def] using ht.add hw1

open PilotLean.Phase

set_option maxHeartbeats 800000 in
theorem Models.average (h : Models U m) (ν : Measure (Point d)) [IsProbabilityMeasure ν]
    (t : ℝ) : Models (fun f => avg ν (U f) t) (m * dilatedPhase ν t) := by
  obtain ⟨T,ht,ht'⟩ := h
  let u := fun x : Point d => toEu d (t • x)
  have hu : Measurable u :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp (by fun_prop)
  obtain ⟨C,_,hc⟩ := ProbConv.young (μ := ν) (a := 2) (by norm_num) (by norm_num) hu
  refine ⟨C.comp T,?_,?_⟩
  case refine_2 =>
    intro v f hv
    refine ((hc (T v)).trans (ProbConv.smooth_congr (ht' v f hv) hu)).trans ?_
    exact Filter.Eventually.of_forall fun x => rfl
  intro f
  obtain ⟨g,hg,hi,he,⟨B,hB⟩,hf⟩ := ht f
  obtain ⟨h₁,h₂⟩ := ProbConv.fourier_smooth (μ := ν) hu hi
  refine ⟨ProbConv.smooth ν u g, ProbConv.smooth_continuous hu hg hB, h₁,
    (hc _).trans (ProbConv.smooth_congr he hu), ⟨B,ProbConv.smooth_bound hu hg hB⟩, ?_⟩
  filter_upwards [hf] with ξ hξ
  have heq (x : Point d) : ⟪u x,ξ⟫ = dot (t • x) (fun j => ξ j) := by
    rw [PiLp.inner_apply, dot]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm (ξ j) ((t • x) j)
  rw [h₂, hξ, Pi.mul_apply, dilatedPhase]
  simp_rw [heq]
  ring

theorem Models.estimate (h : Models U m) {K : ℝ} (hk : 0 ≤ K) (hm : ∀ ξ, ‖m ξ‖ ≤ K)
    {f : Point d → ℂ} (hf : MemLp f 2 volume) :
    AEStronglyMeasurable (U f) volume ∧
    eLpNorm (U f) 2 volume ≤ ENNReal.ofReal K * eLpNorm f 2 volume := by
  obtain ⟨T,ht,ht'⟩ := h
  have hn : ‖T‖ ≤ K := by
    apply opNorm_le_of_schwartz T hk
    intro g
    obtain ⟨k,hk₁,hk₂,he,_,hs⟩ := ht g
    have hh := schwartz_multiplier_bound g k (K := K) hk₁ hk₂ (by
      filter_upwards [hs] with ξ hξ
      rw [hξ,norm_mul]
      exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _))
    rw [Lp.norm_def, eLpNorm_congr_ae he, SchwartzMap.norm_toLp]
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (g.eLpNorm_lt_top 2 volume).ne) hh
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk] at h'
  have hv := hf.comp_measurePreserving (ptMP d)
  let v := hv.toLp _
  have he : ⇑(T v) ∘ toEu d =ᵐ[volume] U f :=
    (euMP d).quasiMeasurePreserving.ae (ht' v f hv.coeFn_toLp)
  refine ⟨((Lp.memLp (T v)).aestronglyMeasurable.comp_measurePreserving (euMP d)).congr he, ?_⟩
  rw [← eLpNorm_congr_ae he, eLpNorm_comp_measurePreserving (Lp.memLp _).aestronglyMeasurable (euMP d),
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (ptMP d),
    ← eLpNorm_congr_ae hv.coeFn_toLp]
  apply (ENNReal.toReal_le_toReal (Lp.memLp (T v)).eLpNorm_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).eLpNorm_lt_top.ne)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
  exact (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

def delta (ν : Measure (Point d)) (j : ℕ) : Family d :=
  fun f t x => increment (fun n => regularized ν n f t x) j

def gauss (r t : ℝ) (j : ℕ) :=
  Real.exp (-((t * r / 2^j)^2))

def radius (ξ : Point d) := Real.sqrt (Real.pi * ∑ i, ξ i ^ 2)

theorem score_phase (ξ : Point d) (t : ℝ) :
    dilatedPhase (scoreMeasure d 1) t ξ = ↑(Real.exp (-((t * radius ξ)^2))) := by
  have he (x : Point d) : dot (t • x) ξ = dot x (t • ξ) := by
    unfold dot
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold dilatedPhase
  simp_rw [he]
  rw [score_fourier (by norm_num : (0:ℝ) < 1)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, radius,
    Real.sq_sqrt (by positivity : 0 ≤ Real.pi * ∑ i, ξ i ^ 2)]
  congr 2
  ring

variable (ν : Measure (Point d)) [IsProbabilityMeasure ν]

theorem regularized_model (t : ℝ) (j : ℕ) :
    Models (fun f => regularized ν j f t) (fun ξ => dilatedPhase ν t ξ * ↑(gauss (radius ξ) t j)) := by
  have h := (models_id.average ν t).average (scoreMeasure d 1) (t / 2^j)
  have he : ((fun _ => (1:ℂ)) * dilatedPhase ν t) * dilatedPhase (scoreMeasure d 1) (t / 2^j) =
      fun ξ => dilatedPhase ν t ξ * ↑(gauss (radius ξ) t j) := by
    funext ξ
    simp only [Pi.mul_apply, one_mul, score_phase, gauss, div_mul_eq_mul_div]
  rw [he] at h
  exact h

def gap (r t : ℝ) : ℕ → ℝ
  | 0 => gauss r t 0
  | j+1 => gauss r t (j+1) - gauss r t j

def symbol (j : ℕ) (t : ℝ) (ξ : Point d) : ℂ :=
  dilatedPhase ν t ξ * ↑(gap (radius ξ) t j)

theorem delta_model (t : ℝ) (j : ℕ) :
    Models (fun f => delta ν j f t) (symbol ν j t) := by
  cases j with
  | zero => exact regularized_model ν t 0
  | succ j =>
    have h := (regularized_model ν t (j+1)).sub (regularized_model ν t j)
    have he : symbol ν (j+1) t =
        (fun ξ => dilatedPhase ν t ξ * ↑(gauss (radius ξ) t (j+1))) -
        (fun ξ => dilatedPhase ν t ξ * ↑(gauss (radius ξ) t j)) := by
      funext ξ
      simp only [symbol, gap, Complex.ofReal_sub, mul_sub, Pi.sub_apply]
    rw [he]
    exact h

theorem exp_drop {x y : ℝ} :
    Real.exp (-x) - Real.exp (-y) ≤ Real.exp (-x) * (y-x) := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x + (x-y) = -y by ring] at hh
  linarith

theorem gauss_range (r t : ℝ) (j : ℕ) : gauss r t j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩

theorem gauss_lip (r : ℝ) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) (j : ℕ) :
    |gauss r t j - gauss r s j| ≤ 4 * (t-s) := by
  let a := (r / 2^j)^2
  have ha : 0 ≤ a := sq_nonneg _
  have hx : s^2*a ≤ t^2*a := mul_le_mul_of_nonneg_right (by nlinarith) ha
  have he (u : ℝ) : gauss r u j = Real.exp (-(u^2 * a)) := by
    rw [gauss, mul_div_assoc, mul_pow]
  rw [he, he, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hx))), neg_sub]
  refine (exp_drop).trans ?_
  have h1 : t^2*a - s^2*a ≤ 4*(t-s)*(s^2*a) := by
    rw [show t^2*a - s^2*a = (t-s)*((t+s)*a) by ring,
      show 4*(t-s)*(s^2*a) = (t-s)*((4*s^2)*a) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) ha)
      (sub_nonneg.mpr hst)
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, Real.exp_neg]
  apply mul_le_of_le_one_right (by linarith)
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (s^2*a)]

theorem gap_le_one (r t : ℝ) (j : ℕ) : |gap r t j| ≤ 1 := by
  cases j with
  | zero =>
    rw [gap, abs_of_nonneg (gauss_range r t 0).1]
    exact (gauss_range r t 0).2
  | succ j =>
    rw [gap,abs_le]
    constructor <;> linarith [(gauss_range r t j).1,(gauss_range r t j).2,
      (gauss_range r t (j+1)).1,(gauss_range r t (j+1)).2]

theorem gap_lip (r : ℝ) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) (j : ℕ) :
    |gap r t j - gap r s j| ≤ 8 * (t-s) := by
  cases j with
  | zero => rw [gap,gap]; linarith [gauss_lip r hs hst ht 0]
  | succ j =>
    rw [gap,gap,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (gauss_lip r hs hst ht (j+1))
      (gauss_lip r hs hst ht j)).trans_eq (by ring))

theorem gap_small {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (j : ℕ) :
    |gap r t (j+1)| ≤ t*r/2^j := by
  let x := t*r/2^j
  have hx : 0 ≤ x := by unfold x; positivity
  have he : gauss r t j ≤ gauss r t (j+1) := by
    unfold gauss
    rw [Real.exp_le_exp, neg_le_neg_iff, pow_succ (2:ℝ) j, ← div_div]
    nlinarith
  have h := (gauss_range r t (j+1)).2
  have h0 := (gauss_range r t j).1
  rw [gap, abs_of_nonneg (sub_nonneg.mpr he)]
  by_cases hx1 : x ≤ 1
  · have hh := Real.add_one_le_exp (-(x^2))
    change gauss r t (j+1) - Real.exp (-(x^2)) ≤ x
    nlinarith
  · change _ ≤ x
    linarith

/-- The scalar radial estimates used on a single scale. -/
structure Radial (L : ℝ) : Prop where
  large : 1 ≤ L
  decay : ∀ ξ t, 1 ≤ t → t ≤ 2 → radius ξ * ‖dilatedPhase ν t ξ‖ ≤ L
  variation : ∀ ξ s t, 1 ≤ s → s ≤ t → t ≤ 2 →
    ‖dilatedPhase ν t ξ - dilatedPhase ν s ξ‖ ≤ L * (t-s)

variable {ν} {L : ℝ}

theorem symbol_lip (h : Radial ν L) (ξ : Point d) {s t : ℝ}
    (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) (j : ℕ) :
    ‖symbol ν j t ξ - symbol ν j s ξ‖ ≤ (L+8) * (t-s) := by
  let a := dilatedPhase ν t ξ
  let b := dilatedPhase ν s ξ
  let u := gap (radius ξ) t j
  let v := gap (radius ξ) s j
  change ‖a * ↑u - b * ↑v‖ ≤ _
  rw [show a * ↑u - b * ↑v = (a-b) * ↑u + b * ↑(u-v) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, add_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (gap_le_one _ _ _)).trans
    (h.variation ξ s t hs hst ht)) ((mul_le_of_le_one_left (abs_nonneg _) (phase_le ν s ξ)).trans
      (gap_lip _ hs hst ht j))

theorem symbol_decay (h : Radial ν L) (ξ : Point d) {t : ℝ}
    (ht : 1 ≤ t) (ht' : t ≤ 2) (j : ℕ) :
    ‖symbol ν j t ξ‖ ≤ 4 * L / 2^j := by
  rw [symbol,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  cases j with
  | zero =>
    exact ((mul_le_of_le_one_right (norm_nonneg _) (gap_le_one _ _ _)).trans
      (phase_le ν _ _)).trans (by norm_num; linarith [h.large])
  | succ j =>
    have ht0 : 0 ≤ t := by linarith
    refine (mul_le_mul_of_nonneg_left (gap_small (r := radius ξ) (Real.sqrt_nonneg _) ht0 j)
      (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc, pow_succ, ← div_div, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show ‖dilatedPhase ν t ξ‖ * (t * radius ξ) = t * (radius ξ * ‖dilatedPhase ν t ξ‖) by ring]
    nlinarith [mul_le_mul_of_nonneg_left (h.decay ξ t ht ht') ht0,h.large]

theorem rate (j : ℕ) :
    (((2:ℝ) ^ (-(1:ℝ)/2))^j)^2 = 1 / 2^j := by
  rw [← pow_mul, mul_comm, pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [one_div]
  rw [one_div, inv_pow]

theorem constant_bound (hL : 1 ≤ L) (j : ℕ) :
    (4*L/2^j)^2 + 2*(4*L/2^j)*(L+8) ≤
      (10*L*((2:ℝ)^(-(1:ℝ)/2))^j)^2 := by
  rw [mul_pow,rate]
  have hp : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hl : 0 ≤ L := by linarith
  have hh : 4*L/2^j ≤ 4*L := div_le_self (by positivity) hp
  calc
    _ ≤ 4*L*(4*L/2^j) + 2*(4*L/2^j)*(9*L) := by
      rw [sq]
      exact add_le_add (mul_le_mul_of_nonneg_right hh (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = 88*L^2/2^j := by ring
    _ ≤ _ := by rw [← mul_div_assoc, mul_one]; gcongr; nlinarith [sq_nonneg L]

theorem delta_bound (h : Radial ν L) (j : ℕ) :
    bound (cut (delta ν j)) 2 (10*L*((2:ℝ)^(-(1:ℝ)/2))^j) := by
  have hL := h.large
  have hl : 0 ≤ L := by linarith
  refine window _ (by positivity) (by positivity) (by positivity) (constant_bound hL j) ?_
  intro f hf
  constructor
  · intro t ht
    exact (delta_model ν t j).estimate (by positivity)
      (fun ξ => symbol_decay h ξ ht.1 ht.2 j) hf
  · intro s hs t ht hst
    exact ((delta_model ν t j).sub (delta_model ν s j)).estimate
      (K := (L+8)*(t-s)) (mul_nonneg (by positivity) (sub_nonneg.mpr hst))
      (fun ξ => symbol_lip h ξ hs.1 hst ht.2 j) hf |>.2

theorem almost_of_radial
    (H : ∀ a b : ℝ, 0 < a → 0 < b → ∃ L : ℝ, 1 ≤ L ∧
      ∀ d : ℕ, 0 < d → ∀ ν : Measure (Point d), Symmetric a b ν → Radial ν L) :
    AlmostOrthogonality := by
  intro a b ha hb
  obtain ⟨L,hL,h⟩ := H a b ha hb
  refine ⟨10*L, by linarith, ?_⟩
  intro d hd ν hν j
  have : IsProbabilityMeasure ν := by
    obtain ⟨K,_,_,_,_,hK,rfl,_⟩ := hν
    exact ⟨by simp [hK]⟩
  exact delta_bound (h d hd ν hν) j

open Set
open scoped Real
def wave (t x : ℝ) : ℂ := Complex.exp (↑(-2 * π * (t*x)) * Complex.I)
theorem wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem wave_cont (t : ℝ) : Continuous (wave t) := by unfold wave; fun_prop

variable {w : ℝ → ℝ}
structure Profile (w : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ w x
  mono : ∀ x y, |x| ≤ |y| → w y ≤ w x
  int : Integrable w
  mid : ∀ x, w 0 * w x ≤ w (x/2)^2

def oscill (w : ℝ → ℝ) (t : ℝ) := ∫ x, w x • wave t x

theorem Profile.shift (h : Profile w) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, |w x - w (x+a)|) ≤ 2*w 0*a := by
  let g := (Ici (0:ℝ)).indicator w
  have hg : Integrable g := h.int.indicator measurableSet_Ici
  have hw := (measurePreserving_add_right volume a).integrable_comp_of_integrable h.int
  have hg' := (measurePreserving_add_right volume a).integrable_comp_of_integrable hg
  have hi : Integrable ((Icc (-a) 0).indicator (fun _ : ℝ => 2*w 0)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hb (x : ℝ) : |w x - w (x+a)| ≤ (w (x+a) - w x) +
      2 * (g x - g (x+a)) + (Icc (-a) 0).indicator (fun _ => 2*w 0) x := by
    by_cases hx : 0 ≤ x
    · have hxa : 0 ≤ x+a := by linarith
      have hh := h.mono x (x+a) (by rwa [abs_of_nonneg hx, abs_of_nonneg hxa, le_add_iff_nonneg_right])
      rw [abs_of_nonneg (sub_nonneg.mpr hh), show g x = w x from indicator_of_mem hx _,
        show g (x+a) = w (x+a) from indicator_of_mem hxa _]
      exact le_add_of_le_of_nonneg (by linarith) (indicator_nonneg (fun _ _ => by
        exact mul_nonneg (by norm_num) (h.pos _)) _)
    · rw [show g x = 0 from indicator_of_notMem hx _]
      by_cases hy : 0 ≤ x+a
      · rw [show g (x+a) = w (x+a) from indicator_of_mem hy _,
          indicator_of_mem (show x ∈ Icc (-a) 0 from ⟨by linarith, by linarith⟩)]
        rw [abs_le]
        constructor <;> linarith [h.mono 0 x (by simp), h.mono 0 (x+a) (by simp)]
      · rw [show g (x+a) = 0 from indicator_of_notMem hy _,
          indicator_of_notMem (show x ∉ Icc (-a) 0 from fun e => by linarith [e.1]),
          abs_of_nonpos (sub_nonpos.mpr (h.mono (x+a) x (by
            rw [abs_of_neg (not_le.mp hy),abs_of_neg (not_le.mp hx)]; linarith)))]
        linarith
  have hh := integral_mono (h.int.sub hw).abs
    (((hw.sub h.int).add ((hg.sub hg').const_mul 2)).add hi) hb
  simp only [Pi.add_apply, Pi.sub_apply] at hh
  erw [integral_add ((hw.sub h.int).add ((hg.sub hg').const_mul 2)) hi,
    integral_add (hw.sub h.int) ((hg.sub hg').const_mul 2), integral_const_mul,
    integral_sub hw h.int, integral_sub hg hg', integral_indicator measurableSet_Icc,
    setIntegral_const, Real.volume_real_Icc] at hh
  simpa [Function.comp_def,integral_add_right_eq_self, max_eq_left ha, mul_comm] using hh

theorem wave_int (hw : Integrable w) (t : ℝ) : Integrable (fun x => w x • wave t x) := by
  refine hw.mono (hw.1.smul (wave_cont t).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x => by simp [wave_norm]

theorem Profile.decay (h : Profile w) {t : ℝ} (ht : 1 ≤ t) :
    ‖oscill w t‖ ≤ w 0 := by
  let a := 1/(2*t)
  have ht0 : 0 < t := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < 2*t)).mpr (by linarith)
  have he (x : ℝ) : wave t (x+a) = - wave t x := by
    have ee : -2 * π * (t*(x+a)) = -2 * π * (t*x) + -π := by
      unfold a
      field_simp
      ring
    rw [wave,wave,ee,Complex.ofReal_add,Complex.ofReal_neg, add_mul,Complex.exp_add,
      neg_mul (π:ℂ),Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  have hw := (measurePreserving_add_right volume a).integrable_comp_of_integrable h.int
  have h₁ := wave_int h.int t
  have h₂ := wave_int hw t
  have e : (∫ x, w (x+a) • wave t x) = -oscill w t := by
    unfold oscill
    rw [← integral_add_right_eq_self (fun x => w x • wave t x) a]
    simp_rw [he,smul_neg,integral_neg,neg_neg]
  have hi := norm_integral_le_integral_norm (μ := volume) (fun x => w x • wave t x - w (x+a) • wave t x)
  change Integrable (fun x => w (x+a) • wave t x) at h₂
  rw [integral_sub h₁ h₂] at hi
  simp only [← sub_smul,norm_smul,wave_norm,mul_one,Real.norm_eq_abs] at hi
  change ‖oscill w t - (∫ x, w (x+a) • wave t x)‖ ≤ _ at hi
  rw [e,sub_neg_eq_add,← two_smul ℝ,norm_smul] at hi
  change ‖(2:ℝ)‖ * ‖oscill w t‖ ≤ _ at hi
  norm_num at hi
  linarith [hi.trans (h.shift ha), mul_le_of_le_one_right (by linarith [h.pos 0] : 0 ≤ 2*w 0) ha']

theorem Profile.lip (h : Profile w) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    ‖oscill w t - oscill w s‖ ≤ 2*(t-s)*(∫ x, w x) := by
  let c := t/s
  have hs0 : 0 < s := by linarith
  have hc : 1 ≤ c := (one_le_div hs0).mpr hst
  have hc0 : 0 < c := by linarith
  have hi := (integrable_comp_mul_left_iff w hc0.ne').mpr h.int
  have hh (x : ℝ) : w (c*x) ≤ w x := h.mono _ _ (by
    rw [abs_mul, abs_of_pos hc0]; exact le_mul_of_one_le_left (abs_nonneg _) hc)
  let z := ∫ x, w (c*x) • wave t x
  have he : z = c⁻¹ • oscill w s := by
    have e (x : ℝ) : wave t x = wave s (c*x) := by
      unfold wave c
      rw [← mul_assoc s, mul_div_cancel₀ _ hs0.ne']
    unfold z oscill
    simp_rw [e]
    exact (Measure.integral_comp_mul_left (fun x => w x • wave s x) c).trans (by rw [abs_of_pos (by positivity : 0 < c⁻¹)])
  have hz : ‖oscill w t - z‖ ≤ (1-c⁻¹)*(∫ x, w x) := by
    unfold oscill z
    rw [← integral_sub (wave_int h.int t) (wave_int hi t)]
    apply (norm_integral_le_integral_norm _).trans
    simp_rw [← sub_smul,norm_smul,wave_norm,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hh _))]
    rw [integral_sub h.int hi, Measure.integral_comp_mul_left,abs_of_pos (by positivity : 0 < c⁻¹),
      smul_eq_mul,sub_mul,one_mul]
  have hci : 0 ≤ 1 - c⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hc)
  have hz' : ‖z - oscill w s‖ ≤ (1-c⁻¹)*(∫ x, w x) := by
    rw [norm_sub_rev,he,← one_smul ℝ (oscill w s),smul_smul,mul_one,← sub_smul,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hci]
    apply mul_le_mul_of_nonneg_left _ hci
    exact (norm_integral_le_integral_norm _).trans (by simp [wave_norm,abs_of_nonneg (h.pos _)])
  have ht0 : 0 < t := by linarith
  have hle : 1 - c⁻¹ ≤ t-s := by
    unfold c
    rw [inv_div, sub_le_comm, le_div_iff₀ ht0]
    nlinarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ((add_le_add hz hz').trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg h.pos)

theorem Profile.height (h : Profile w) (x : ℝ) :
    |x| * w x ≤ ∫ y, w y := by
  have hi : IntegrableOn (fun _ : ℝ => w x) (Icc 0 |x|) := integrableOn_const measure_Icc_lt_top.ne
  have hl := setIntegral_mono_on hi h.int.integrableOn measurableSet_Icc
    (fun y hy => h.mono y x (by rw [abs_of_nonneg hy.1]; exact hy.2))
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (abs_nonneg _),smul_eq_mul] at hl
  exact hl.trans (setIntegral_le_integral h.int (Filter.Eventually.of_forall h.pos))

theorem Profile.peak (h : Profile w) (hi : Integrable (fun x => x^2 * w x)) :
    w 0 ^ 2 * (∫ x, x^2 * w x) ≤ 32 * (∫ x, w x)^3 := by
  let M := ∫ x, w x
  have hM : 0 ≤ M := integral_nonneg h.pos
  have hb (x : ℝ) : w 0 ^ 2 * (x^2 * w x) ≤ 16*M^2 * w ((2:ℝ)⁻¹ * x) := by
    have H := h.height (x/2/2)
    rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
    have HH : |x| * w (x/2/2) ≤ 4*M := by unfold M; linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (h.pos _)) HH 2
    rw [mul_pow,sq_abs,mul_pow,show (4:ℝ)^2=16 by norm_num] at hsq
    rw [inv_mul_eq_div]
    calc
      _ = x^2 * (w 0 * (w 0 * w x)) := by ring
      _ ≤ x^2 * (w 0 * w (x/2)^2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.mid x) (h.pos _)) (sq_nonneg _)
      _ = x^2 * (w 0 * w (x/2)) * w (x/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (h.mid (x/2)) (sq_nonneg _)).trans hsq) (h.pos _)
  have hj := (integrable_comp_mul_left_iff w (by norm_num : (2:ℝ)⁻¹ ≠ 0)).mpr h.int
  have H := integral_mono (hi.const_mul (w 0 ^ 2)) (hj.const_mul (16*M^2)) hb
  rw [integral_const_mul,integral_const_mul,Measure.integral_comp_inv_mul_left,smul_eq_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  exact H.trans_eq (by unfold M; ring)

variable {K : Set (Point d)} {ε : ℝ}

def slab (K : Set (Point d)) (ξ : Point d) (ε y : ℝ) :=
  {x ∈ K | |dot x ξ - y| ≤ ε}

def weight (K : Set (Point d)) (ξ : Point d) (ε y : ℝ) :=
  volume.real (slab K ξ ε y)

theorem compact_slab (hk : IsCompact K) (ξ : Point d) (ε y : ℝ) :
    IsCompact (slab K ξ ε y) :=
  hk.inter_right (isClosed_le (show Continuous (fun x => |dot x ξ - y|) by unfold dot; fun_prop) (continuous_const (y := ε)))

theorem disintegrate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hk : IsCompact K) (ξ : Point d) (ε : ℝ) {g : ℝ → E} (hg : Continuous g) :
    Integrable (fun y => weight K ξ ε y • g y) ∧
    (∫ y, weight K ξ ε y • g y) =
      ∫ x in K, ∫ y in Icc (dot x ξ - ε) (dot x ξ + ε), g y ∧
      IntegrableOn (fun x => ∫ y in Icc (dot x ξ - ε) (dot x ξ + ε), g y) K := by
  let S := {p : Point d × ℝ | p.1 ∈ K ∧ |dot p.1 ξ - p.2| ≤ ε}
  have hs : IsCompact S := by
    have e : S = (fun p : Point d × ℝ => (p.1, dot p.1 ξ - p.2)) '' (K ×ˢ Icc (-ε) ε) := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,hy⟩
        exact ⟨(x,dot x ξ-y),⟨hx,abs_le.mp hy⟩,by simp⟩
      · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,he⟩
        rw [← he]
        exact ⟨hu, by simpa using abs_le.mpr hv⟩
    rw [e]
    exact (hk.prod isCompact_Icc).image (by unfold dot; fun_prop)
  let F := S.indicator (fun p : Point d × ℝ => g p.2)
  have hi : Integrable F (volume.prod volume) :=
    (integrable_indicator_iff hs.measurableSet).mpr
      ((hg.comp continuous_snd).continuousOn.integrableOn_compact hs)
  have hx (y : ℝ) : (∫ x, F (x,y)) = weight K ξ ε y • g y := by
    change (∫ x, (slab K ξ ε y).indicator (fun _ => g y) x) = _
    rw [integral_indicator (compact_slab hk ξ ε y).measurableSet,setIntegral_const]
    rfl
  have hy (x : Point d) : (∫ y, F (x,y)) =
      K.indicator (fun u => ∫ y in Icc (dot u ξ - ε) (dot u ξ + ε), g y) x := by
    by_cases h : x ∈ K
    · rw [indicator_of_mem h, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have e : (x,y) ∈ S ↔ y ∈ Icc (dot x ξ - ε) (dot x ξ + ε) := by
        change x ∈ K ∧ |dot x ξ - y| ≤ ε ↔ _
        rw [abs_le,mem_Icc,and_iff_right h]
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
      simp only [F,indicator,e]
      split <;> simp_all only
    · rw [indicator_of_notMem h]
      simp [F,S,h]
  constructor
  · simpa only [hx] using hi.integral_prod_right
  · constructor
    · have hh := integral_integral_swap (f := fun x y => F (x,y)) hi
      simp_rw [hx,hy, integral_indicator hk.measurableSet] at hh
      exact hh.symm
    · rw [← integrable_indicator_iff hk.measurableSet]
      simpa only [hy] using hi.integral_prod_left

theorem mass (hk : IsCompact K) (hv : volume K = 1) (ξ : Point d) (he : 0 < ε) :
    Integrable (weight K ξ ε) ∧ (∫ y, weight K ξ ε y) = 2*ε := by
  have H := disintegrate hk ξ ε (continuous_const (y := (1:ℝ)))
  simp only [smul_eq_mul, mul_one, setIntegral_const,Real.volume_real_Icc,
    show ∀ z : ℝ, z + ε - (z - ε) = 2*ε from fun z => by ring,
    max_eq_left (by positivity : 0 ≤ 2*ε)] at H
  simp only [measureReal_def,hv,ENNReal.toReal_one,one_mul] at H
  exact ⟨H.1,H.2.1⟩

theorem moment (hk : IsCompact K) (hv : volume K = 1) (ξ : Point d) (he : 0 < ε) :
    Integrable (fun y => y^2 * weight K ξ ε y) ∧
    2*ε * (∫ x in K, (dot x ξ)^2) ≤ ∫ y, y^2 * weight K ξ ε y := by
  have H := disintegrate hk ξ ε (show Continuous (fun y : ℝ => y^2) by fun_prop)
  simp only [smul_eq_mul,mul_comm (weight _ _ _ _)] at H
  refine ⟨H.1,?_⟩
  rw [H.2.1]
  have e (z : ℝ) : (∫ y in Icc (z-ε) (z+ε), y^2) = 2*ε*z^2 + 2*ε^3/3 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : z-ε ≤ z+ε),
      integral_pow]
    ring
  simp_rw [e]
  have hi : IntegrableOn (fun x => (dot x ξ)^2) K :=
    (show Continuous (fun x => (dot x ξ)^2) by unfold dot; fun_prop).continuousOn.integrableOn_compact hk
  rw [integral_add (hi.const_mul _) (integrableOn_const hk.measure_lt_top.ne),
    integral_const_mul, setIntegral_const,measureReal_def,hv]
  exact le_add_of_nonneg_right (by simp; positivity)

theorem weight_even (hk : IsCompact K) (hn : ∀ x ∈ K, -x ∈ K) (ξ : Point d) (ε y : ℝ) :
    weight K ξ ε (-y) = weight K ξ ε y := by
  have he : slab K ξ ε (-y) = Neg.neg ⁻¹' slab K ξ ε y := by
    ext x
    have hh : -x ∈ K ↔ x ∈ K := ⟨fun h => by simpa using hn _ h, hn x⟩
    have hd : dot (-x) ξ = -dot x ξ := by simp [dot,Finset.sum_neg_distrib]
    change x ∈ K ∧ |dot x ξ - -y| ≤ ε ↔ -x ∈ K ∧ |dot (-x) ξ - y| ≤ ε
    rw [hh,hd, show -dot x ξ-y = -(dot x ξ - -y) by ring,abs_neg]
  rw [weight,weight,measureReal_def,measureReal_def,he,
    (Measure.measurePreserving_neg volume).measure_preimage (compact_slab hk ξ ε y).measurableSet.nullMeasurableSet]

theorem weight_concave (bm : BrunnMinkowski) (hk : IsCompact K) (hc : Convex ℝ K)
    (ξ : Point d) (ε x y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    weight K ξ ε x ^ a * weight K ξ ε y ^ b ≤ weight K ξ ε (a*x + b*y) := by
  simp only [weight,measureReal_def,ENNReal.toReal_rpow,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (compact_slab hk ξ ε _).measure_lt_top.ne
    ((bm.compact _ _ (compact_slab hk ξ ε x) (compact_slab hk ξ ε y) a b ha hb hab).trans
    (measure_mono ?_))
  rintro _ ⟨u,⟨hu,hu'⟩,v,⟨hv,hv'⟩,rfl⟩
  refine ⟨hc hu hv ha.le hb.le hab,?_⟩
  have hd : dot (a • u + b • v) ξ = a*dot u ξ + b*dot v ξ := by
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hd,show a*dot u ξ + b*dot v ξ - (a*x+b*y) = a*(dot u ξ-x)+b*(dot v ξ-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu' ha.le)
    (mul_le_mul_of_nonneg_left hv' hb.le)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem profile (bm : BrunnMinkowski) (hk : IsCompact K) (hc : Convex ℝ K)
    (hn : ∀ x ∈ K, -x ∈ K) (hv : volume K = 1) (ξ : Point d) (he : 0 < ε) :
    Profile (weight K ξ ε) := by
  have h := weight_concave bm hk hc ξ ε
  refine ⟨fun _ => measureReal_nonneg,?_,(mass hk hv ξ he).1,?_⟩
  · intro x y hxy
    rcases hxy.eq_or_lt with heq|hlt
    · rcases abs_eq_abs.mp heq with rfl|rfl
      · exact le_rfl
      · rw [weight_even hk hn]
    have hy : y ≠ 0 := abs_pos.mp ((abs_nonneg x).trans_lt hlt)
    have hq : |x/y| < 1 := by rw [abs_div,div_lt_one (abs_pos.mpr hy)]; exact hlt
    obtain ⟨hl,hr⟩ := abs_lt.mp hq
    have hh := h y (-y) (a := (1+x/y)/2) (b := (1-x/y)/2) (by linarith) (by linarith) (by ring)
    rw [weight_even hk hn,← Real.rpow_add_of_nonneg (by exact measureReal_nonneg)
      (by linarith) (by linarith),show (1+x/y)/2+(1-x/y)/2=1 by ring,Real.rpow_one,
      show (1+x/y)/2*y+(1-x/y)/2*(-y)=x by field_simp; ring] at hh
    exact hh
  · intro x
    have hh := h 0 x (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [mul_zero,zero_add,show (1:ℝ)/2*x=x/2 by ring,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hh
    have h2 := pow_le_pow_left₀ (by positivity) hh 2
    rwa [mul_pow,Real.sq_sqrt (by exact measureReal_nonneg),Real.sq_sqrt (by exact measureReal_nonneg)] at h2

theorem wave_diff {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) {y z : ℝ} (hy : |y-z| ≤ ε) :
    ‖wave t y - wave t z‖ ≤ 4 * π * ε := by
  have he : wave t y = wave t z * Complex.exp (Complex.I * ↑(-2*π*(t*(y-z)))) := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,← mul_sub_one,norm_mul,wave_norm,one_mul]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos (by linarith : 0 < t),
    abs_of_pos Real.pi_pos,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul ht' hy (abs_nonneg _) (by norm_num))
    (by positivity : 0 ≤ 2*π)).trans_eq (by ring)

theorem wave_average {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) (he : 0 < ε) (z : ℝ) :
    ‖(∫ y in Icc (z-ε) (z+ε), wave t y) - (2*ε) • wave t z‖ ≤ (2*ε)*(4*π*ε) := by
  let I := Icc (z-ε) (z+ε)
  have hi : volume.real I = 2*ε := by
    rw [Real.volume_real_Icc,show z+ε-(z-ε)=2*ε by ring,max_eq_left (by positivity)]
  have hw : IntegrableOn (wave t) I :=
    (wave_cont t).continuousOn.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ => wave t z) I := integrableOn_const measure_Icc_lt_top.ne
  have hb : ∀ y ∈ I, ‖wave t y - wave t z‖ ≤ 4 * π * ε :=
    fun y hy => wave_diff ht ht' (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := I)
    (f := fun y => wave t y - wave t z) measure_Icc_lt_top hb
  rw [integral_sub hw hc,setIntegral_const,hi,mul_comm (4*π*ε)] at h
  exact h

theorem error (hk : IsCompact K) (hv : volume K = 1) (ξ : Point d)
    {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) (he : 0 < ε) :
    ‖oscill (weight K ξ ε) t - (2*ε) • dilatedPhase (volume.restrict K) t ξ‖ ≤ (2*ε)*(4*π*ε) := by
  let g := fun x : Point d => ∫ y in Icc (dot x ξ-ε) (dot x ξ+ε), wave t y
  let f := fun x : Point d => wave t (dot x ξ)
  have hf : Continuous f := (wave_cont t).comp (by unfold dot; fun_prop)
  have hfi : IntegrableOn f K := hf.continuousOn.integrableOn_compact hk
  have hgi : IntegrableOn g K := by
    have H := (disintegrate hk ξ ε (wave_cont t)).2
    exact H.2
  have hphase : dilatedPhase (volume.restrict K) t ξ = ∫ x in K, f x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hd : dot (t • x) ξ = t*dot x ξ := by simp [dot,Finset.mul_sum,mul_assoc]
    simp only [f,wave,hd]
  erw [oscill,(disintegrate hk ξ ε (wave_cont t)).2.1,hphase,← integral_smul,
    ← integral_sub hgi (hfi.smul (2*ε))]
  have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K)
    (f := fun x => g x - (2*ε) • f x) hk.measure_lt_top
    (fun x _ => wave_average ht ht' he (dot x ξ))
  simpa only [measureReal_def,hv,ENNReal.toReal_one,mul_one] using! hh

theorem peak_bound {a σ : ℝ} (ha : 0 < a) (haσ : a ≤ σ) (hk : IsCompact K)
    (hv : volume K = 1) (hcov : ScalarCovariance (volume.restrict K) σ)
    (ξ : Point d) (he : 0 < ε) (hw : Profile (weight K ξ ε)) :
    radius ξ * weight K ξ ε 0 ≤ (2*ε) * (Real.sqrt (32*π) / a) := by
  obtain ⟨hi,hm⟩ := moment hk hv ξ he
  rw [hcov ξ] at hm
  have H := (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans (hw.peak hi)
  rw [(mass hk hv ξ he).2] at H
  have hr : 0 ≤ radius ξ := Real.sqrt_nonneg _
  have hx : 0 ≤ ∑ i, ξ i ^ 2 := by positivity
  have h0 := hw.pos 0
  rw [← mul_div_assoc,le_div_iff₀ ha]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),radius,Real.sq_sqrt (by positivity)]
  have he2 : 0 < 2*ε := by positivity
  apply le_of_mul_le_mul_left _ he2
  calc
    _ ≤ 2*ε * (π*(∑ i, ξ i^2)*weight K ξ ε 0^2*σ^2) := by gcongr
    _ = π * (weight K ξ ε 0^2 * (2*ε * (σ^2 * ∑ i, ξ i^2))) := by ring
    _ ≤ π * (32*(2*ε)^3) := mul_le_mul_of_nonneg_left H Real.pi_pos.le
    _ = _ := by ring

theorem remove_error {A B C : ℝ} (hc : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → (2*ε)*A ≤ (2*ε)*B + (2*ε)*(C*ε)) : A ≤ B := by
  refine le_of_forall_pos_le_add fun δ hd => ?_
  let ε := δ / (C+1)
  have he : 0 < ε := by unfold ε; positivity
  have h₁ := h ε he
  rw [← mul_add] at h₁
  refine (le_of_mul_le_mul_left h₁ (by positivity)).trans (add_le_add le_rfl ?_)
  unfold ε
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

omit [IsProbabilityMeasure ν] in
theorem radial (bm : BrunnMinkowski) {a b : ℝ} (ha : 0 < a) (hs : Symmetric a b ν) :
    Radial ν (max 2 (Real.sqrt (32*π) / a)) := by
  obtain ⟨K,hk,hc,_,hn,hv,rfl,σ,haσ,_,hcov⟩ := hs
  refine ⟨by exact le_trans (by norm_num) (le_max_left _ _),?_,?_⟩
  · intro ξ t ht ht'
    have hr : 0 ≤ radius ξ := Real.sqrt_nonneg _
    apply le_trans _ (le_max_right _ _)
    apply remove_error (C := radius ξ * (4*π)) (by positivity)
    intro ε he
    have hw := profile bm hk hc hn hv ξ he
    have H := hw.decay ht
    have E := error hk hv ξ ht ht' he
    rw [norm_sub_rev] at E
    have hh := (norm_le_norm_sub_add _ _).trans (add_le_add E H)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*ε)] at hh
    have hx := peak_bound ha haσ hk hv hcov ξ he hw
    linarith only [mul_le_mul_of_nonneg_left hh hr,hx]
  · intro ξ s t hs hst ht
    have h1 : 2 * (t-s) ≤ max 2 (Real.sqrt (32*π) / a) * (t-s) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hst)
    apply le_trans _ h1
    apply remove_error (C := 8*π) (by positivity)
    intro ε he
    have hw := profile bm hk hc hn hv ξ he
    have H := hw.lip hs hst
    rw [(mass hk hv ξ he).2] at H
    have Et := error hk hv ξ (hs.trans hst) ht he
    have Es := error hk hv ξ hs (hst.trans ht) he
    rw [norm_sub_rev] at Et
    have H1 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add Et H)
    have H2 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add H1 Es)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*ε)] at H2
    linarith only [H2]

theorem from_geometry (bm : BrunnMinkowski) : AlmostOrthogonality := by
  apply almost_of_radial
  intro a b ha _
  exact ⟨max 2 (Real.sqrt (32*π) / a), le_trans (by norm_num) (le_max_left _ _),
    fun _ _ _ hs => radial bm ha hs⟩

theorem solved : Unconditional.Reduction.AlmostOrthogonality :=
  from_geometry PilotLean.A.solved

end PilotLean.D

end
