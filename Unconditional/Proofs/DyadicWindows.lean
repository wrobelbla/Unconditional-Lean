module

public import Unconditional.Proofs.WindowNorms

@[expose] public section

/-! Interpolation on a dyadic window and geometric decay. -/

noncomputable section
namespace PilotLean.D.Global
open PilotLean.Phase
open MeasureTheory Filter Unconditional Unconditional.Reduction Set ProbabilityTheory ColumnCalc
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace Real Topology
variable {d : ℕ} {p t s : ℝ} {μ : Measure (Point d)} [IsProbabilityMeasure μ]
variable {f g : Fn d}
variable {I : Finset ℤ} {T : Finset ℚ} {F G : Grid d} {A B : ℝ} {l : Bool} {u : ℝ}

def InWin (T : Finset ℚ) := ∀ t ∈ T, (t:ℝ) ∈ Icc (1:ℝ) 2

def Win (L : ℝ → Act d) (p A : ℝ) : Prop :=
  ∀ (T : Finset ℚ), InWin T → ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) volume →
  ∃ g : Point d → ℝ≥0∞, eLpNorm g (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume ∧
    ∀ᵐ x ∂volume, ∀ t ∈ T, ‖L t f x‖ₑ ≤ g x

omit [IsProbabilityMeasure μ] in
theorem win_start (hp : 1 < p) (hA : 0 < A) (h : onWindow μ p A) (l : Bool) (s : ℝ) :
    Win (Z μ l s) p ((A+1)*2) := by
  intro T ht f hf
  let g := cutter l s f
  obtain ⟨hg,hn⟩ := cut_contr hp l s hf
  have hh := h g hg T
  have hh' := (av_contr hp (scoreMeasure d 1) (Real.sqrt 1) hg).2
  let w (x : Point d) := ⨆ j : Radii T, ‖cut (avg μ) g (j.val : ℝ) x‖ₑ
  refine ⟨w + (fun x => ‖P 1 g x‖ₑ),?_,ae_of_all _ ?_⟩
  · have H : eLpNorm (fun x => ‖P 1 g x‖ₑ) (ENNReal.ofReal p) volume ≤
        eLpNorm g (ENNReal.ofReal p) volume := by
      rw [eLpNorm_eNorm (P 1 g) (av_contr hp (scoreMeasure d 1) (Real.sqrt 1) hg).1.aestronglyMeasurable]
      exact hh'
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp.le)).trans ((add_le_add hh H).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hA.le zero_le_one,
      ENNReal.ofReal_one,ENNReal.ofReal_ofNat,mul_assoc]
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_left hn
      (bot_le : 0 ≤ ENNReal.ofReal A + 1)
  · intro x t hT
    have hu := ht t hT
    let j : Radii T := ⟨t,hT,zero_lt_one.trans_le hu.1⟩
    refine (eNorm_sub_le (a:=Av μ t g x) (b:=P 1 g x)).trans (add_le_add ?_ le_rfl)
    apply le_iSup_of_le j
    simp only [cut, show (1:ℝ) ≤ (j.val:ℝ) ∧ (j.val:ℝ) ≤ 2 from hu]
    exact le_rfl

theorem win_two {L : ℝ → Act d} (h : bound (cut (fun f t => L t f)) 2 A) :
    Win L 2 A := by
  intro T ht f hf
  obtain ⟨g,hm,hn,hd⟩ := h f hf T
  refine ⟨fun x => ‖g x‖ₑ, by rw [eLpNorm_eNorm _ hm]; exact hn, ?_⟩
  filter_upwards [hd] with x hx
  intro t hT
  have hu := ht t hT
  have he := hx ⟨t,hT,zero_lt_one.trans_le hu.1⟩
  simp only [cut,show (1:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2 from hu] at he
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (he.trans (le_abs_self _))

def TActs (L : ℝ → Act d) (p : ℝ) (U : T → ColumnCalc.End d p) :=
  ∀ j : T, RepOp p (U j) (L (j.val:ℝ))

theorem TActs.agree {L : ℝ → Act d} {U : T → ColumnCalc.End d p} {V : T → ColumnCalc.End d u}
    (hu : TActs L p U) (hv : TActs L u V) : AgreeOnIntersection U V :=
  fun j f g h => (hu j f g h).trans (hv j g g EventuallyEq.rfl).symm

theorem TActs.pi {L : ℝ → Act d} {U : T → ColumnCalc.End d p} (hp : 1 < p)
    (ht : InWin T) (hu : TActs L p U) (h : Win L p A) : FiniteSupNormBound U A := by
  intro f
  have hf : MemLp (f : Point d → ℂ) (ENNReal.ofReal p) volume := by
    rw [← lpIndex_eq hp.le]
    exact Lp.memLp _
  obtain ⟨g,hn,hd⟩ := h T ht f hf
  have he : ∀ᵐ x ∂volume, ∀ j : T, U j f x = L (j.val:ℝ) f x :=
    ae_all_iff.mpr (fun j => hu j f f EventuallyEq.rfl)
  conv_lhs => arg 2; rw [lpIndex_eq hp.le]
  conv_rhs => arg 2; arg 2; rw [lpIndex_eq hp.le]
  refine le_trans ?_ hn
  apply eLpNorm_mono_eNorm_ae ((Measurable.of_eval fun j =>
    (Lp.stronglyMeasurable (U j f)).measurable).aestronglyMeasurable)
  filter_upwards [he,hd] with x hx hg
  change ‖fun j => U j f x‖ₑ ≤ g x
  by_cases he' : g x = ⊤
  · rw [he']; exact le_top
  rw [← ofReal_norm,ENNReal.ofReal_le_iff_le_toReal he']
  apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
  intro j
  change ‖U j f x‖ ≤ _
  rw [hx,← ENNReal.ofReal_le_iff_le_toReal he',ofReal_norm]
  exact hg _ j.property

theorem interp (hi : FiniteRieszThorin) {θ : ℝ} (hu : 1 < u) (hup : u < p) (hp₂ : p < 2)
    (ht : 0 < θ) (ht' : θ < 1) (he : 1/p = (1-θ)/2 + θ/u) (ha : 0 < A) (hb : 0 < B)
    (h₂ : Win (Z μ l s) 2 A) (h₁ : Win (Z μ l s) u B) :
    Win (Z μ l s) p (A ^ (1-θ) * B ^ θ) := by
  intro T hT f hf
  have hp := hu.trans hup
  choose U hU using fun j : T => has_Z (by norm_num : (1:ℝ) < 2) μ l s (j.val:ℝ)
  choose V hV using fun j : T => has_Z hu μ l s (j.val:ℝ)
  choose W hW using fun j : T => has_Z hp μ l s (j.val:ℝ)
  have a : TActs (Z μ l s) 2 U := hU
  have b : TActs (Z μ l s) u V := hV
  have c : TActs (Z μ l s) p W := hW
  have hw := hi d T p u θ hu hup hp₂ ht ht' he U V W
    (a.agree b) (a.agree c) (b.agree c) A B ha hb (a.pi (by norm_num) hT h₂) (b.pi hu hT h₁)
  have hf' : MemLp f (lpIndex p) volume := by rw [lpIndex_eq hp.le]; exact hf
  let F := hf'.toLp f
  let G := fun x => fun j => W j F x
  have hm : Measurable G := Measurable.of_eval fun j => (Lp.stronglyMeasurable _).measurable
  refine ⟨fun x => ‖G x‖ₑ, ?_, ?_⟩
  · rw [eLpNorm_eNorm G hm.aestronglyMeasurable,← lpIndex_eq hp.le,← eLpNorm_congr_ae hf'.coeFn_toLp]
    exact hw F
  · have hx : ∀ᵐ x ∂volume, ∀ j : T, W j F x = Z μ l s (j.val:ℝ) f x :=
      ae_all_iff.mpr (fun j => hW j F f hf'.coeFn_toLp)
    filter_upwards [hx] with x h
    intro t hT
    rw [← show W ⟨t,hT⟩ F x = Z μ l s t f x from h _]
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (G x) ⟨t,hT⟩)

theorem low_freq {a b : ℝ} (ha : 0 < a) (h : Symmetric a b μ) (ξ : Point d)
    (ht : t ∈ Icc (1:ℝ) 2) :
    ‖dilatedPhase μ t ξ - 1‖ ≤ (4*π*b) * radius ξ := by
  obtain ⟨K,hK,_,_,_,_,e,σ,hσ,hb,hcov⟩ := h
  have hb' : 0 < b := (ha.trans_le hσ).trans_le hb
  have hm : Continuous (fun x => dot x ξ) := by unfold dot; fun_prop
  have hm' : Integrable (fun x => |dot x ξ|) μ := by
    rw [e]; exact hm.abs.continuousOn.integrableOn_compact hK
  have hm₂ : Integrable (fun x => (dot x ξ)^2) μ := by
    rw [e]; exact (hm.pow 2).continuousOn.integrableOn_compact hK
  let c := ∫ x, |dot x ξ| ∂μ
  have hi : c^2 ≤ σ^2 * ∑ i, ξ i ^ 2 := by
    have hu : 0 ≤ ∫ x, ((dot x ξ)^2 - 2*c*|dot x ξ| + c^2) ∂μ := by
      apply integral_nonneg
      intro x
      change 0 ≤ (dot x ξ)^2 - 2*c*|dot x ξ| + c^2
      nlinarith [sq_nonneg (|dot x ξ|-c),sq_abs (dot x ξ)]
    have hh : Integrable (fun x => (dot x ξ)^2 - 2*c*|dot x ξ|) μ :=
      hm₂.sub (hm'.const_mul _)
    rw [integral_add hh (integrable_const _),integral_sub hm₂ (hm'.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul,hcov] at hu
    change 0 ≤ σ^2 * ∑ i, ξ i ^ 2 - 2*c*c + c^2 at hu
    linarith
  have hr : 0 ≤ radius ξ := Real.sqrt_nonneg _
  have he : c ≤ b * radius ξ := by
    have he : (b * radius ξ)^2 = b^2 * (π * ∑ i, ξ i ^ 2) := by
      rw [mul_pow,radius,Real.sq_sqrt (by positivity)]
    have he' : c^2 ≤ (b * radius ξ)^2 := by
      rw [he]
      exact hi.trans (mul_le_mul (pow_le_pow_left₀ (ha.trans_le hσ).le hb _)
        (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))
        (by positivity) (by positivity))
    nlinarith [mul_nonneg hb'.le hr]
  have hiw : Integrable (fun x => wave t (dot x ξ)) μ :=
    (integrable_const (1:ℝ)).mono' ((wave_cont t).comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => (wave_norm _ _).le)
  have heq : dilatedPhase μ t ξ - 1 = ∫ x, wave t (dot x ξ) - 1 ∂μ := by
    have ee (x : Point d) : dot (t • x) ξ = t * dot x ξ := by
      simp [dot,Finset.mul_sum,mul_assoc]
    rw [integral_sub hiw (integrable_const _),integral_const,probReal_univ,one_smul,dilatedPhase]
    simp_rw [ee,wave]
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (hiw.sub (integrable_const (1:ℂ))).norm (hm'.const_mul (4*π)) ?_).trans ?_)
  · intro x
    have hh := wave_diff ht.1 ht.2 (y:=dot x ξ) (z:=0) (ε:=|dot x ξ|) (by simp)
    simpa [wave] using hh
  · rw [integral_const_mul,mul_assoc (4*π)]
    exact mul_le_mul_of_nonneg_left he (by positivity)

def heatM (s : ℝ) (ξ : Point d) := dilatedPhase (scoreMeasure d 1) (Real.sqrt s) ξ
def cutM (l : Bool) (s : ℝ) (ξ : Point d) : ℂ := if l then heatM s ξ else 1 - heatM s ξ
def mult (μ : Measure (Point d)) (l : Bool) (s t : ℝ) (ξ : Point d) :=
  cutM l s ξ * (dilatedPhase μ t ξ - heatM 1 ξ)

theorem model_Z (μ : Measure (Point d)) [IsProbabilityMeasure μ] (l : Bool) (s t : ℝ) :
    Models (Z μ l s t) (mult μ l s t) := by
  have hh (u) : Models (P (d:=d) u) (heatM u) := by
    simpa only [Pi.one_def.symm,one_mul] using! models_id.average (scoreMeasure d 1) (Real.sqrt u)
  have hc : Models (cutter (d:=d) l s) (cutM l s) := by
    cases l
    · exact models_id.sub (hh s)
    · exact hh s
  have e : mult μ l s t = cutM l s * dilatedPhase μ t - cutM l s * heatM 1 := by
    ext1 ξ
    exact mul_sub _ _ _
  rw [e]
  exact (hc.average μ t).sub (hc.average (scoreMeasure d 1) (Real.sqrt 1))

theorem heat_value (s : ℝ) (ξ : Point d) :
    heatM s ξ = ↑(Real.exp (-((Real.sqrt s * radius ξ)^2))) := score_phase _ _

theorem heat_bounds (s : ℝ) (ξ : Point d) :
    ‖heatM s ξ‖ ≤ 1 ∧ ‖1 - heatM s ξ‖ ≤ 1 ∧
    Real.sqrt s * radius ξ * ‖heatM s ξ‖ ≤ 1 ∧ ‖1 - heatM s ξ‖ ≤ Real.sqrt s * radius ξ := by
  let z := Real.sqrt s * radius ξ
  have hz : 0 ≤ z := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hn := Real.exp_pos (-(z^2))
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg z))
  rw [heat_value,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he)]
  refine ⟨he,by linarith,?_,?_⟩
  · change z * Real.exp (-(z^2)) ≤ 1
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp (z^2)]
  · change 1 - Real.exp (-(z^2)) ≤ z
    by_cases h : z ≤ 1
    · nlinarith [Real.add_one_le_exp (-(z^2))]
    · linarith

theorem cutM_one (l : Bool) (s : ℝ) (ξ : Point d) : ‖cutM l s ξ‖ ≤ 1 := by
  cases l
  · exact (heat_bounds _ _).2.1
  · exact (heat_bounds _ _).1

def factor (l : Bool) (s : ℝ) := if l then (Real.sqrt s)⁻¹ else Real.sqrt s

theorem mult_drop {a b L : ℝ} (ha : 0 < a) (h : Symmetric a b μ) (hr : Radial μ L)
    (l : Bool) (hs : 0 < s) (ht : t ∈ Icc (1:ℝ) 2) (ξ : Point d) :
    ‖mult μ l s t ξ‖ ≤ (L+1+4*π*b) * factor l s := by
  have hL : 0 < L := zero_lt_one.trans_le hr.large
  have hb : 0 < b := by obtain ⟨_,_,_,_,_,_,_,_,e,e',_⟩ := h; linarith
  have hu : 0 ≤ radius ξ := Real.sqrt_nonneg _
  have he : radius ξ * ‖heatM 1 ξ‖ ≤ 1 := by
    simpa only [Real.sqrt_one,one_mul] using (heat_bounds 1 ξ).2.2.1
  have he' : ‖1-heatM 1 ξ‖ ≤ radius ξ := by
    simpa only [Real.sqrt_one,one_mul] using (heat_bounds 1 ξ).2.2.2
  rw [mult,norm_mul]
  cases l
  · change ‖1-heatM s ξ‖ * _ ≤ _ * Real.sqrt s
    refine (mul_le_mul (heat_bounds s ξ).2.2.2 (norm_sub_le _ _) (norm_nonneg _)
      (by positivity)).trans ?_
    rw [mul_assoc,mul_add (radius ξ),mul_comm _ (Real.sqrt s)]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.decay ξ t ht.1 ht.2, (by positivity : 0 < 4*π*b)]) (by positivity)
  · change ‖heatM s ξ‖ * _ ≤ _ * (Real.sqrt s)⁻¹
    have hh := (norm_sub_le_norm_sub_add_norm_sub (dilatedPhase μ t ξ) 1 (heatM 1 ξ)).trans
      (add_le_add (low_freq ha h ξ ht) he')
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
      (Real.sqrt_nonneg _)).trans ?_
    have hf := mul_le_mul_of_nonneg_left (heat_bounds s ξ).2.2.1 (by positivity : 0 ≤ 4*π*b+1)
    linarith

theorem both (hi : FiniteRieszThorin) {a b L θ : ℝ} (ha : 0 < a) (h : Symmetric a b μ)
    (hr : Radial μ L) (hu : 1 < u) (hup : u < p) (hp₂ : p < 2)
    (ht : 0 < θ) (ht' : θ < 1) (he : 1/p = (1-θ)/2 + θ/u) (hA : 0 < A)
    (hwin : onWindow μ u A) (l : Bool) (hs : 0 < s) (hsmall : factor l s ≤ 1) :
    Win (Z μ l s) p (((2 * (L+1+4*π*b)) ^ (1-θ) * ((A+1)*2) ^ θ) *
      (factor l s)^((1-θ)/2)) := by
  let C := L+1+4*π*b
  have hL : 0 < L := zero_lt_one.trans_le hr.large
  have hb : 0 < b := by obtain ⟨_,_,_,_,_,_,_,_,e,e',_⟩ := h; linarith
  have hc : 0 < C := by unfold C; positivity
  have hcl : L ≤ C := by unfold C; linarith [(by positivity : 0 < 4*π*b)]
  have he' : 0 < factor l s := by unfold factor; split <;> positivity
  have htwo : Win (Z μ l s) 2 (2*C * Real.sqrt (factor l s)) := by
    refine win_two (window (fun f t => Z μ l s t f)
      (A:=C*factor l s) (B:=L) (by positivity) hL.le (by positivity) ?_ ?_)
    · rw [mul_pow (2*C),Real.sq_sqrt he'.le]
      have h₁ := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ C^2 * factor l s)
      have h₂ := mul_le_mul_of_nonneg_left hcl (by positivity : 0 ≤ C * factor l s)
      nlinarith [show 0 ≤ C^2 * factor l s by positivity]
    intro f hf
    refine ⟨fun t ht => (model_Z μ l s t).estimate (by positivity)
      (mult_drop ha h hr l hs ht) hf,?_⟩
    intro x hx y hy hxy
    refine (((model_Z μ l s y).sub (model_Z μ l s x)).estimate
      (mul_nonneg hL.le (sub_nonneg.mpr hxy)) ?_ hf).2
    intro ξ
    rw [Pi.sub_apply,mult,mult,← mul_sub,sub_sub_sub_cancel_right,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutM_one l s ξ)).trans
      (hr.variation ξ x y hx.1 hxy hy.2)
  have hw := interp hi hu hup hp₂ ht ht' he (by positivity) (by positivity)
    htwo (win_start hu hA hwin l s)
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*C) (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul he'.le,show 1/2*(1-θ)=(1-θ)/2 by ring,mul_right_comm] at hw
  exact hw

def U (l : Bool) (x : ℝ) (f : Fn d) := if l then H x f else f - H x f
def V (μ : Measure (Point d)) (k : ℤ) (t : ℚ) (f : Fn d) :=
  av μ (r k * (t:ℝ)) f - H (τ 1 k) f
def W (μ : Measure (Point d)) (l : Bool) (s : ℝ) (k : ℤ) (t : ℚ) (f : Fn d) :=
  V μ k t (U l (τ s k) f)

theorem Nice.U' (hf : Nice f) (l : Bool) (s : ℝ) : Nice (U l s f) := by
  unfold U
  split
  · exact hf.heat _
  · exact hf.sub (hf.heat _)

theorem Nice.V' (hf : Nice f) (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    (k : ℤ) (t : ℚ) : Nice (V μ k t f) :=
  (hf.av μ _).sub (hf.heat _)

theorem Nice.W' (hf : Nice f) (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    (l : Bool) (s : ℝ) (k : ℤ) (t : ℚ) : Nice (W μ l s k t f) :=
  (hf.U' _ _).V' μ k t

def lift (f : Fn d) (k : ℤ) (x : Point d) : ℂ := f (r k • x)

theorem lift_av (μ : Measure (Point d)) (f : Fn d) (k : ℤ) (t : ℝ) :
    Av μ t (lift f k) = lift (av μ (r k * t) f) k := by
  funext x
  simp only [Av,avg,lift,av,smul_sub,smul_smul,integral_complex_ofReal]

theorem lift_P (f : Fn d) (k : ℤ) (s : ℝ) : P s (lift f k) = lift (H (τ s k) f) k := by
  have h : Real.sqrt (τ s k) = r k * Real.sqrt s := by
    rw [τ, mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (rp _).le]
  rw [P,lift_av,H,h]

theorem lift_sub (f g : Fn d) (k : ℤ) : lift (f-g) k = lift f k - lift g k := by
  ext1; simp [lift]

theorem lift_W (μ : Measure (Point d)) (f : Fn d) (k : ℤ) (t : ℚ) (l : Bool) (s : ℝ) :
    Z μ l s t (lift f k) = lift (W μ l s k t f) k := by
  have e : cutter l s (lift f k) = lift (U l (τ s k) f) k := by
    cases l <;> simp [cutter,U,lift_P,lift_sub]
  rw [Z,e,lift_av,lift_P,W,V,lift_sub]

def jac (d : ℕ) (k : ℤ) (p : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal |((r k) ^ Module.finrank ℝ (Point d))⁻¹|) ^ (1 / ENNReal.ofReal p).toReal

theorem lift_norm (hf : Nice f) (k : ℤ) (p : ℝ) :
    eLpNorm (lift f k) (ENNReal.ofReal p) volume = jac d k p * eLpNorm f (ENNReal.ofReal p) volume := by
  let c (x : Point d) := (f x : ℂ)
  have he : MeasurableEmbedding (fun y : Point d => r k • y) :=
    (LinearEquiv.smulOfNeZero ℝ (Point d) (r k) (rp k).ne').toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  change eLpNorm (c ∘ fun y => r k • y) _ _ = _
  rw [← he.eLpNorm_map_measure, Measure.map_addHaar_smul _ (rp k).ne',
      eLpNorm_smul_measure_of_ne_zero (by have := rp k; positivity)]
  have heq : eLpNorm c (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume := by
    apply eLpNorm_congr_norm_ae (Complex.continuous_ofReal.measurable.comp hf.meas).aestronglyMeasurable hf.meas.aestronglyMeasurable
    filter_upwards with x
    exact Complex.norm_real _
  rw [heq]
  rfl

theorem scale_win (hp : 1 < p) (h : Win (Z μ l s) p A) (ha : 0 ≤ A)
    (ht : InWin T) (k : ℤ) (hf : Nice f) :
    ∃ g : Fn d, Nice g ∧ N p g ≤ A * N p f ∧ ∀ t ∈ T, ∀ x, |W μ l s k t f x| ≤ g x := by
  obtain ⟨v,hv,ev,hd,_,hmin⟩ := union_N hp.le T (fun t => W μ l s k t f)
    (fun t _ => hf.W' μ l s k t)
  refine ⟨v,hv,?_,hd⟩
  have hr := rp k
  have hj : jac d k p ≠ 0 := by unfold jac; positivity
  have hj' : jac d k p ≠ ⊤ := by unfold jac; finiteness
  have hfn : MemLp (lift f k) (ENNReal.ofReal p) volume := by
    rw [memLp_iff,lift_norm hf]
    exact ENNReal.mul_lt_top hj'.lt_top (hf.mem hp.le).eLpNorm_lt_top
  obtain ⟨g,hn,hdom⟩ := h T ht _ hfn
  have hvn : MemLp (lift v k) (ENNReal.ofReal p) volume := by
    rw [memLp_iff,lift_norm hv]
    exact ENNReal.mul_lt_top hj'.lt_top (hv.mem hp.le).eLpNorm_lt_top
  have hh : eLpNorm (lift v k) (ENNReal.ofReal p) volume ≤ eLpNorm g (ENNReal.ofReal p) volume := by
    apply eLpNorm_mono_eNorm_ae hvn.aestronglyMeasurable
    filter_upwards [hdom] with x hx
    by_cases htop : g x = ⊤
    · change _ ≤ g x; rw [htop]; exact le_top
    change ‖(v (r k • x) : ℂ)‖ₑ ≤ g x
    rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      exact ev _), ENNReal.ofReal_le_iff_le_toReal htop]
    refine hmin _ _ ENNReal.toReal_nonneg ?_
    intro t ht
    have hu := hx t ht
    rw [lift_W,lift,← ofReal_norm,Complex.norm_real,ENNReal.ofReal_le_iff_le_toReal htop] at hu
    exact hu
  have hw := hh.trans hn
  rw [lift_norm hv,lift_norm hf,mul_left_comm (ENNReal.ofReal A),
    ENNReal.mul_le_mul_iff_right hj hj'] at hw
  have hw' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hf.mem hp.le).eLpNorm_ne_top) hw
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at hw'
  exact hw'

end PilotLean.D.Global
end
