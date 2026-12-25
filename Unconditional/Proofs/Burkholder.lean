module

public import Unconditional.Proofs.ProductAverages

@[expose] public section

/-! Bellman function and its supporting inequality. -/

noncomputable section
namespace PilotLean.C.Bell
open MeasureTheory Unconditional Unconditional.Noise Unconditional.Martingale Set
open scoped ENNReal RealInnerProductSpace

variable {p t : ℝ}

def tangent (p t : ℝ) := t^(p-1) - 1 - (p-1)*(t-1)
def short (p t : ℝ) := p*(p-1)/2*(t-1)^2 + p*(t-1) + 1 - t^p
def long (p t : ℝ) := p/2*(t-1)*(t^(p-1)+1) - (t^p-1)

theorem tan_pos (hp : 2 ≤ p) (ht : 0 ≤ t) : 0 ≤ tangent p t := by
  have H := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ t-1)
    (by linarith : 1 ≤ p-1)
  rw [show 1+(t-1) = t by ring] at H
  unfold tangent
  linarith

theorem tan_neg (hp : 1 < p) (hp' : p ≤ 2) (ht : 0 ≤ t) : tangent p t ≤ 0 := by
  have H := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ t-1)
    (by linarith : 0 ≤ p-1) (by linarith : p-1 ≤ 1)
  rw [show 1+(t-1) = t by ring] at H
  unfold tangent
  linarith

theorem short_deriv (hp : 1 < p) (x : ℝ) :
    HasDerivAt (short p) (-(p*tangent p x)) x := by
  have hx := (hasDerivAt_id' x).sub_const 1
  convert (((((hx.pow 2).const_mul (p*(p-1)/2)).add (hx.const_mul p)).add_const 1).sub
    (Real.hasDerivAt_rpow_const (Or.inr hp.le))) using 1
  · rfl
  unfold tangent
  ring

theorem long_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (long p) (p/2 * x^(p-1) * tangent p x⁻¹) x := by
  have hd := (hasDerivAt_id' x).sub_const 1
  have hu := Real.hasDerivAt_rpow_const (p := p-1) (Or.inl hx.ne')
  have hv := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
  convert (((hd.const_mul (p/2)).mul (hu.add_const 1)).sub (hv.sub_const 1)) using 1
  · rfl
  rw [tangent, Real.inv_rpow hx.le, Real.rpow_sub_one hx.ne' (p-1)]
  have he := Real.rpow_pos_of_pos hx (p-1)
  field_simp
  ring

theorem short_sign (hp : 1 < p) {c : ℝ} (hc : ∀ x : ℝ, 0 ≤ x → 0 ≤ c * tangent p x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ c * short p t := by
  have hd (x : ℝ) := (short_deriv hp x).const_mul c
  have H : AntitoneOn (fun u => c * short p u) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x).deriv]
    linarith [mul_nonneg (zero_lt_one.trans hp).le (hc x (interior_subset hx))]
  simpa [short] using H (show t ∈ Ici (0:ℝ) from ht) (mem_Ici.mpr zero_le_one) ht'

theorem long_sign (hp : 1 < p) {c : ℝ} (hc : ∀ x : ℝ, 0 ≤ x → 0 ≤ c * tangent p x)
    (ht : 1 ≤ t) : 0 ≤ c * long p t := by
  have hd (x : ℝ) (hx : x ∈ Ici (1:ℝ)) :=
    (long_deriv (p:=p) (zero_lt_one.trans_le hx)).const_mul c
  have H : MonotoneOn (fun u => c * long p u) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans_le (show 1 ≤ x from interior_subset hx)
    rw [(hd x (interior_subset hx)).deriv]
    linarith [mul_nonneg (by positivity : 0 ≤ p/2 * x^(p-1)) (hc x⁻¹ (by positivity))]
  simpa [long] using H (mem_Ici.mpr le_rfl) (show t ∈ Ici (1:ℝ) from ht) ht

variable {a b A B X Y : ℝ}

theorem frac_bound (ha : 0 ≤ a) (hA : 0 ≤ A) (hx : X ≤ a*(A-a)) : X/a ≤ A-a := by
  rcases ha.eq_or_lt with h|h
  · subst a; simpa
  · exact (div_le_iff₀ h).mpr (by linarith)

theorem high (hp : 2 ≤ p) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : Y ≤ b*(B-b)) (h : 2*(X-Y) ≤ A^2-B^2-a^2+b^2) (he : B ≤ A+1) :
    ((A+B) - p*A)*(A+B)^(p-1) ≤
      1-p*a - p*(p-1)*(X-Y) - p*(p-2)*(Y/b) := by
  have hp0 : 1 < p := by linarith
  have hu := frac_bound hb hB hy
  have hv : 0 ≤ p * tangent p (A+B) := mul_nonneg (by linarith) (tan_pos hp (by linarith))
  have hh : 2*(X-Y) ≤ (A+B)*(2*A-(A+B)) + 1 - 2*a := by
    nlinarith [congrArg (fun r : ℝ => r*(b-a)) hs]
  have hw := mul_le_mul_of_nonneg_left hh (show 0 ≤ p*(p-1) by
    exact mul_nonneg (by linarith) (by linarith))
  have hz := mul_le_mul_of_nonneg_left hu (show 0 ≤ p*(p-2) by
    exact mul_nonneg (by linarith) (by linarith))
  have hg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1*tangent p x := by simpa using tan_pos hp hx
  rcases le_total (A+B) 1 with hl | hl
  · have H := short_sign hp0 hg (add_nonneg hA hB) hl
    have H' := mul_nonneg hv hA
    rw [short, show (A+B)^p = (A+B)^(p-1) * (A+B) from by
      rw [← Real.rpow_add_one' (add_nonneg hA hB) (by linarith : p-1+1 ≠ 0), sub_add_cancel]] at H
    unfold tangent at H'
    linarith only [H,H',hw,hz,congrArg (fun r : ℝ => p*(p-2)*r) hs]
  · have H := long_sign hp0 hg hl
    have H' := mul_nonneg hv (show 0 ≤ A - (A+B-1)/2 by linarith)
    rw [long, show (A+B)^p = (A+B)^(p-1) * (A+B) from by
      rw [← Real.rpow_add_one' (add_nonneg hA hB) (by linarith : p-1+1 ≠ 0), sub_add_cancel]] at H
    unfold tangent at H'
    linarith only [H,H',hw,hz,congrArg (fun r : ℝ => p*(p-2)*r) hs]

set_option maxHeartbeats 600000 in
theorem low (hp : 1 < p) (hp' : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : X ≤ a*(A-a)) (hy : -(b*(B+b)) ≤ Y) (h : 2*(X-Y) ≤ A^2-B^2-a^2+b^2) :
    ((p-1)*(A+B) - p*A)*(A+B)^(p-1) ≤
      p-1-p*a - p*(p-1)*(X-Y) + p*(p-2)*(X/a) := by
  have hu := frac_bound ha hA hx
  have hv : p * tangent p (A+B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (by linarith) (tan_neg hp hp' (by linarith))
  have hh : 2*(X-Y) ≤ (A+B)*(2*A-(A+B)) + 1 - 2*a := by
    nlinarith [congrArg (fun r : ℝ => r*(b-a)) hs]
  have hpn := show 0 ≤ p*(p-1) from mul_nonneg (by linarith) (by linarith)
  have hw := mul_le_mul_of_nonneg_left hh hpn
  have hz := mul_le_mul_of_nonpos_left hu (show p*(p-2) ≤ 0 from
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have hg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (-1)*tangent p x := by simpa using tan_neg hp hp' hx
  have ht : (A+B)^p = (A+B)^(p-1) * (A+B) := by
    rw [← Real.rpow_add_one' (add_nonneg hA hB) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  rcases le_total (A+B) 1 with hl | hl
  · have H := short_sign hp hg (add_nonneg hA hB) hl
    have H' := mul_nonpos_of_nonpos_of_nonneg hv hB
    rw [short, ht] at H
    unfold tangent at H'
    linarith only [H,H',hw,hz]
  · have H := long_sign hp hg hl
    rw [long, ht] at H
    rcases le_total A ((A+B+1)/2) with hf | hf
    · have H' := mul_nonpos_of_nonpos_of_nonneg hv (sub_nonneg.mpr hf)
      unfold tangent at H'
      linarith only [H,H',hw,hz]
    · have hhh : 2*(X-Y) ≤ (A+B)*(2*A-(A+B)) + 1 - 2*a -
          (2*A-(A+B)-1)*(A+B-1) := by
        nlinarith [mul_nonneg hb (show 0 ≤ 2*A-(A+B)-1 by linarith),
          congrArg (fun r : ℝ => r*A) hs,congrArg (fun r : ℝ => r*a) hs,
          congrArg (fun r : ℝ => r*b) hs]
      have hww := mul_le_mul_of_nonneg_left hhh hpn
      have hh' : 0 ≤ (A+B)^(p-1)-1 := sub_nonneg.mpr (Real.one_le_rpow hl (by linarith))
      have H' := mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) hh') (sub_nonneg.mpr hf)
      linarith only [H,H',hww,hz]

def m (p : ℝ) := min 1 (p-1)
def U (p a b : ℝ) := (m p*(a+b) - p*a)*(a+b)^(p-1)

theorem m_pos (hp : 1 < p) : 0 < m p := lt_min zero_lt_one (by linarith)

theorem U_scale (p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) : U p (t*a) (t*b) = t^p * U p a b := by
  rw [U,U, ← mul_add, Real.mul_rpow ht.le (add_nonneg ha hb), Real.rpow_sub_one ht.ne']
  field_simp

theorem U_nonpos (hp : 1 < p) (hb : 0 ≤ b) (hab : b ≤ a) : U p a b ≤ 0 := by
  have ha := hb.trans hab
  have hm : 2*m p ≤ p := by
    have h1 : m p ≤ 1 := min_le_left _ _
    have h2 : m p ≤ p-1 := min_le_right _ _
    linarith
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hab (m_pos hp).le]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem unit_support (hp : 1 < p) (x : E) (y : F) (hr : ‖x‖+‖y‖ = 1) :
    ∃ c d : ℝ, ∀ (u : E) (v : F), ‖v-y‖ ≤ ‖u-x‖ →
      U p ‖u‖ ‖v‖ ≤ U p ‖x‖ ‖y‖ + c*⟪x,u-x⟫ + d*⟪y,v-y⟫ := by
  have HS (u : E) (v : F) (h : ‖v-y‖ ≤ ‖u-x‖) :
      2*(⟪x,u-x⟫-⟪y,v-y⟫) ≤ ‖u‖^2-‖v‖^2-‖x‖^2+‖y‖^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm y v,real_inner_comm x u] at hh
    rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    linarith
  rcases le_total 2 p with h|h
  · refine ⟨-(p*(p-1)),p*(p-1)- p*(p-2)/‖y‖,?_⟩
    intro u v huv
    have he : ‖v‖ ≤ ‖u‖+1 := by linarith [norm_le_norm_sub_add v y, norm_sub_le u x]
    have hy : ⟪y,v-y⟫ ≤ ‖y‖*(‖v‖-‖y‖) := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq]
      linarith [(abs_le.mp (abs_real_inner_le_norm y v)).2]
    have H := high h (norm_nonneg x) (norm_nonneg y) hr (norm_nonneg u) (norm_nonneg v)
      hy (HS u v huv) he
    simp only [U,m,min_eq_left (show 1 ≤ p-1 by linarith),hr,one_mul,Real.one_rpow,mul_one]
    simp only [div_eq_mul_inv] at H ⊢
    linarith
  · refine ⟨-(p*(p-1))+p*(p-2)/‖x‖,p*(p-1),?_⟩
    intro u v huv
    have hy : -(‖y‖*(‖v‖+‖y‖)) ≤ ⟪y,v-y⟫ := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq]
      linarith [(abs_le.mp (abs_real_inner_le_norm y v)).1]
    have hx : ⟪x,u-x⟫ ≤ ‖x‖*(‖u‖-‖x‖) := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq]
      linarith [(abs_le.mp (abs_real_inner_le_norm x u)).2]
    have H := low hp h (norm_nonneg x) (norm_nonneg y) hr (norm_nonneg u) (norm_nonneg v)
      hx hy (HS u v huv)
    simp only [U,m,min_eq_right (show p-1 ≤ 1 by linarith),hr,Real.one_rpow,mul_one]
    simp only [div_eq_mul_inv] at H ⊢
    linarith only [H]

theorem support (hp : 1 < p) (x : E) (y : F) :
    ∃ (L : E →L[ℝ] ℝ) (M : F →L[ℝ] ℝ), ∀ (u : E) (v : F), ‖v-y‖ ≤ ‖u-x‖ →
      U p ‖u‖ ‖v‖ ≤ U p ‖x‖ ‖y‖ + L (u-x) + M (v-y) := by
  rcases (add_nonneg (norm_nonneg x) (norm_nonneg y)).eq_or_lt with h|h
  · have hx : x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x,norm_nonneg y])
    have hy : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x,norm_nonneg y])
    subst x y
    refine ⟨0,0,fun u v huv => ?_⟩
    simp only [sub_zero] at huv
    have H := U_nonpos hp (norm_nonneg v) huv
    simpa [U] using H
  let t := (‖x‖+‖y‖)⁻¹
  have ht : 0 < t := inv_pos.mpr h
  have hxy : ‖t • x‖+‖t • y‖ = 1 := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← mul_add]
    exact inv_mul_cancel₀ h.ne'
  obtain ⟨c,d,H⟩ := unit_support hp _ _ hxy
  refine ⟨((c*t*t)/(t^p)) • (innerSL ℝ x),((d*t*t)/(t^p)) • (innerSL ℝ y),?_⟩
  intro u v huv
  have h := H (t • u) (t • v) (by
    simp only [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left huv (norm_nonneg _))
  simp only [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    U_scale p (norm_nonneg _) (norm_nonneg _) ht,real_inner_smul_left,real_inner_smul_right] at h
  change _ ≤ U p ‖x‖ ‖y‖ + c*t*t/t^p * ⟪x,u-x⟫ + d*t*t/t^p * ⟪y,v-y⟫
  have ht' := Real.rpow_pos_of_pos ht p
  field_simp
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [CompleteSpace E] [CompleteSpace F]

theorem fibre [IsProbabilityMeasure μ] (hp : 1 < p) {f : Ω → E} {g : Ω → F}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hu : Integrable (fun z => U p ‖f z‖ ‖g z‖) μ)
    (x : E) (y : F) (hx : (∫ z, f z ∂μ) = x) (hy : (∫ z, g z ∂μ) = y)
    (h : ∀ᵐ z ∂μ, ‖g z-y‖ ≤ ‖f z-x‖) :
    (∫ z, U p ‖f z‖ ‖g z‖ ∂μ) ≤ U p ‖x‖ ‖y‖ := by
  obtain ⟨L,M,H⟩ := support hp x y
  have hi := hf.sub (integrable_const x)
  have hj := hg.sub (integrable_const y)
  have hl := L.integrable_comp hi
  have hm := M.integrable_comp hj
  refine (integral_mono_ae hu (((integrable_const (U p ‖x‖ ‖y‖)).add hl).add hm)
    (h.mono fun z hz => H _ _ hz)).trans_eq ?_
  erw [integral_add ((integrable_const (U p ‖x‖ ‖y‖)).add hl) hm,integral_add (integrable_const (U p ‖x‖ ‖y‖)) hl,
    L.integral_comp_comm hi,M.integral_comp_comm hj,integral_sub hf (integrable_const _),
    integral_sub hg (integrable_const _)]
  simp [hx,hy]

def coef (p : ℝ) := 2*p*(2*p/m p)^p
def constant (p : ℝ) := (coef p / m p)^(1/p)

theorem constant_pos (hp : 1 < p) : 0 < constant p := by
  have hm := m_pos hp
  have hp0 : 0 < p := by linarith
  unfold constant coef
  positivity

theorem upper (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |U p a b| ≤ p*(a+b)^p := by
  have hm := m_pos hp
  have hm1 : m p ≤ 1 := min_le_left _ _
  have hx : (a+b)^p = (a+b)^(p-1) * (a+b) := by
    rw [← Real.rpow_add_one' (add_nonneg ha hb) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  rw [U,abs_mul,abs_of_nonneg (Real.rpow_nonneg (add_nonneg ha hb) (p-1)),hx,
    mul_comm ((a+b)^(p-1)),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

theorem lower (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    m p*b^p ≤ 2*U p a b + coef p * a^p := by
  have hm := m_pos hp
  have hp0 : 0 < p := by linarith
  have hx : (a+b)^p = (a+b)^(p-1) * (a+b) := by
    rw [← Real.rpow_add_one' (add_nonneg ha hb) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb (by linarith : b ≤ a+b) hp0.le)
    hm.le).trans ?_
  have haux : 2*p*a*(a+b)^(p-1) ≤ m p * (a+b)^p + coef p * a^p := by
    rcases le_total (2*p*a) (m p * (a+b)) with h|h
    · refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (a+b)^(p-1))).trans ?_
      rw [hx,mul_assoc,mul_comm (a+b)]
      exact le_add_of_nonneg_right (by unfold coef; positivity)
    · have h' : (a+b) ≤ 2*p/m p * a := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hm]
        linarith
      have hh := Real.rpow_le_rpow (add_nonneg ha hb) h' hp0.le
      rw [Real.mul_rpow (by positivity) ha] at hh
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [coef,mul_assoc (2*p) ((2*p/m p)^p)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*p))
      rw [hx,mul_comm ((a+b)^(p-1)),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by positivity)
  rw [hx] at haux ⊢
  unfold U
  linarith only [haux]

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

omit [CompleteSpace E] [CompleteSpace F] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [Fact (1 ≤ r)] in
set_option maxHeartbeats 600000 in
theorem U_int (hp : 1 < p) (hr : r = ENNReal.ofReal p) (f : Lp E r μ) (g : Lp F r μ) :
    Integrable (fun z => U p ‖f z‖ ‖g z‖) μ := by
  have hct : Continuous (fun z : ℝ × ℝ => U p z.1 z.2) := by
    unfold U
    exact ((continuous_const.mul (continuous_fst.add continuous_snd)).sub
      (continuous_const.mul continuous_fst)).mul
      ((continuous_fst.add continuous_snd).rpow_const (fun _ => Or.inr (by linarith)))
  have hp0 : 0 < p := by linarith
  have H := ((Lp.memLp f).norm.add (Lp.memLp g).norm).integrable_norm_rpow
    (by rw [hr]; positivity) (by rw [hr]; finiteness)
  rw [show r.toReal = p by rw [hr,ENNReal.toReal_ofReal hp0.le]] at H
  refine (H.const_mul p).mono' (hct.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable f).norm.prodMk (Lp.aestronglyMeasurable g).norm)) ?_
  filter_upwards with z
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg
    (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact upper hp (norm_nonneg _) (norm_nonneg _)

omit [CompleteSpace E] [InnerProductSpace ℝ E] [Fact (1 ≤ r)] in
theorem moment (hp : 1 < p) (hr : r = ENNReal.ofReal p) (f : Lp E r μ) :
    Integrable (fun z => ‖f z‖^p) μ ∧ (∫ z, ‖f z‖^p ∂μ) = ‖f‖^p := by
  have hp0 : 0 < p := by linarith
  have hr0 : r ≠ 0 := by rw [hr]; positivity
  have hrt : r ≠ ⊤ := by rw [hr]; finiteness
  have he : r.toReal = p := by rw [hr,ENNReal.toReal_ofReal hp0.le]
  constructor
  · simpa only [he] using (Lp.memLp f).integrable_norm_rpow hr0 hrt
  · have hh : 0 ≤ ∫ z, ‖f z‖^p ∂μ := integral_nonneg (fun _ => by positivity)
    rw [Lp.norm_def,(Lp.memLp f).eLpNorm_eq_integral_rpow_norm hr0 hrt,he,
      ENNReal.toReal_ofReal (by positivity),Real.rpow_inv_rpow hh hp0.ne']

def Pot (p : ℝ) (f : Lp E r μ) (g : Lp F r μ) := ∫ z, U p ‖f z‖ ‖g z‖ ∂μ

omit [CompleteSpace E] [CompleteSpace F] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem bound (hp : 1 < p) (hr : r = ENNReal.ofReal p) {f : Lp E r μ} {g : Lp F r μ}
    (h : Pot p f g ≤ 0) : ‖g‖ ≤ constant p * ‖f‖ := by
  have hp0 : 0 < p := by linarith
  have hm := m_pos hp
  obtain ⟨hi,he⟩ := moment hp hr f
  obtain ⟨hj,hj'⟩ := moment hp hr g
  have hu := U_int hp hr f g
  have H := integral_mono (hj.const_mul (m p)) ((hu.const_mul 2).add (hi.const_mul (coef p)))
    (fun z => lower hp (norm_nonneg _) (norm_nonneg _))
  simp only [Pi.add_apply] at H
  rw [integral_add (hu.const_mul 2) (hi.const_mul (coef p)), integral_const_mul,
    integral_const_mul,integral_const_mul,he,hj'] at H
  unfold Pot at h
  have hb : 0 ≤ coef p/m p := by unfold coef; positivity
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (constant_pos hp).le (norm_nonneg _)) hp0).mp
  rw [Real.mul_rpow (constant_pos hp).le (norm_nonneg _),constant,one_div,
    Real.rpow_inv_rpow hb hp0.ne',div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {T : Ω × Z → Ω}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem slice_integrable (hr : r = ENNReal.ofReal p) (hT : MeasurePreserving T (μ.prod ν) μ)
    (f : Lp E r μ) :
    ∀ᵐ a ∂μ, Integrable (fun z => f (T (a,z))) ν := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hrt : r ≠ ⊤ := by rw [hr]; finiteness
  have hf := (Lp.memLp f).comp_measurePreserving hT
  have hi := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    hr0 hrt hf.aestronglyMeasurable |>.mp hf
  have hm := hf.aestronglyMeasurable.eNorm.pow_const r.toReal
  rw [lintegral_prod _ hm] at hi
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, ae_lt_top' hm.lintegral_prod_right' hi.ne] with a ha hb
  have hf' : MemLp (fun z => f (T (a,z))) r ν :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr0 hrt ha).mpr hb
  exact hf'.integrable Fact.out

def Projects (T : Ω × Z → Ω) (ν : Measure Z) (f f' : Lp E r μ) :=
  ⇑f' =ᵐ[μ] (fun x => ∫ z, f (T (x,z)) ∂ν) ∧
  ∀ᵐ w ∂μ.prod ν, f' (T w) = f' w.1

set_option maxHeartbeats 650000 in
theorem step [SFinite μ] (hp : 1 < p) (hr : r = ENNReal.ofReal p)
    (hT : MeasurePreserving T (μ.prod ν) μ)
    {f f' : Lp E r μ} {g g' : Lp F r μ}
    (hf : Projects T ν f f') (hg : Projects T ν g g')
    (h : ∀ᵐ x ∂μ, ‖g x - g' x‖ ≤ ‖f x - f' x‖) :
    Pot p f g ≤ Pot p f' g' := by
  have H := U_int hp hr f g
  have H' : Integrable (fun w => U p ‖f (T w)‖ ‖g (T w)‖) (μ.prod ν) :=
    hT.integrable_comp_of_integrable H
  have he : Pot p f g = ∫ x, ∫ z, U p ‖f (T (x,z))‖ ‖g (T (x,z))‖ ∂ν ∂μ := by
    rw [← integral_prod (fun w => U p ‖f (T w)‖ ‖g (T w)‖) H']
    have hu := H.aestronglyMeasurable
    have Hm : AEStronglyMeasurable (fun x => U p ‖f x‖ ‖g x‖) ((μ.prod ν).map T) := by
      rw [hT.map_eq]; exact hu
    exact (by rw [hT.map_eq]; rfl : Pot p f g =
      ∫ x, U p ‖f x‖ ‖g x‖ ∂((μ.prod ν).map T)).trans (integral_map hT.measurable.aemeasurable Hm)
  rw [he]
  refine integral_mono_ae H'.integral_prod_left (U_int hp hr f' g') ?_
  have hi : ∀ᵐ w ∂μ.prod ν, ‖g (T w) - g' w.1‖ ≤ ‖f (T w) - f' w.1‖ := by
    filter_upwards [hf.2,hg.2,hT.quasiMeasurePreserving.ae h] with w hw hw' hw''
    rwa [hw,hw'] at hw''
  filter_upwards [hf.1,hg.1,slice_integrable hr hT f,slice_integrable hr hT g,
    H'.prod_right_ae,Measure.ae_ae_of_ae_prod hi] with x hx hy hi hj hu hz
  exact fibre hp hi hj hu _ _ hx.symm hy.symm hz

end PilotLean.C.Bell
end
