module

public import Unconditional.Proofs.Marchaud
public import Unconditional.Proofs.Carbery
public import Unconditional.Proofs.HeatPowers
public import Unconditional.Proofs.HeatResponse

@[expose] public section

/-! High frequencies in the fractional derivative estimate. -/

open MeasureTheory Set Unconditional PilotLean.Phase
open scoped ENNReal
noncomputable section
namespace PilotLean.A.High
open MeasureTheory Set Unconditional Unconditional.Reduction Filter PilotLean.A.Fraction
open scoped FourierTransform SchwartzMap ENNReal Real Topology RealInnerProductSpace
variable {α β a b u s q M : ℝ} {d n : ℕ} {ν : Measure (Point d)} {j : ℕ}
open PilotLean.B.Heat (lp_two two_bound heat_mul op_test)
open PilotLean.D.Local (diff shift_gamma diff_int measurable_diff)
def energy (ξ : Point d) : ℝ := ∑ i, ξ i ^ 2
theorem energy_nn (ξ : Point d) : 0 ≤ energy ξ := by unfold energy; positivity
def smooth (h : ℝ) (ξ : Point d) : ℂ := ↑(Real.exp (-h * energy ξ))

theorem smooth_le (hs : 0 < s) (ξ : Point d) : ‖smooth s ξ‖ ≤ 1 := by
  have h := energy_nn ξ
  rw [smooth,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h

theorem scalar (hh : 0 ≤ u) {x : ℝ} (hx : 0 ≤ x) :
    (∫ s in Ioi (0 : ℝ), (diff (1/2) u s : ℂ) * ↑(Real.exp (-s*x))) * ↑(Real.sqrt x) =
      (Real.Gamma (1/2) : ℂ) * (1 - ↑(Real.exp (-u*x))) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp
  have h := shift_gamma (by norm_num : (0 : ℝ) < 1/2) (show 0 < (x : ℂ).re from hx) hh
  simp_rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le,Complex.ofReal_exp,
    show ∀ y : ℝ, -y*x = -(x*y) by intro y; ring,Complex.ofReal_neg,Complex.ofReal_mul]
  exact h

theorem phase_one (ν : Measure (Point d)) (ξ : Point d) :
    dilatedPhase ν 1 ξ = ∫ x, Complex.exp (↑(-2 * Real.pi * dot x ξ) * Complex.I) ∂ν := by simp [dilatedPhase]

theorem reg_one (ν : Measure (Point d)) (j : ℕ) (ξ : Point d) :
    firstOrder ν j ξ = ↑(Real.sqrt (energy ξ)) * reg ν j 1 ξ := by
  have he (x : Point d) : dot (((1:ℝ)/2^j) • x) ξ = dot x (((1:ℝ)/2^j) • ξ) := by
    unfold dot
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [firstOrder,reg,phase_one,dilatedPhase]
  simp_rw [he]
  rw [score_fourier (by norm_num : (0:ℝ) < 1)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, energy]
  rw [show -π * (((1:ℝ)/2^j)^2 * ∑ i, ξ i^2) / 1^2 =
    -π * (∑ i, ξ i^2)/ ((2:ℝ)^j)^2 by field_simp,Complex.ofReal_mul]
  ring

theorem integral_gap (ν : Measure (Point d)) (j : ℕ) (s : ℝ) (ξ : Point d) :
    (∫ u in Ioi (0:ℝ), diff (1/2) (s^2) u • (firstOrder ν j ξ * smooth u ξ)) =
      (Real.Gamma (1/2)) • (reg ν j 1 ξ * (1-smooth (s^2) ξ)) := by
  have hh (u : ℝ) : diff (1/2) (s^2) u • (firstOrder ν j ξ * smooth u ξ) =
      ((diff (1/2) (s^2) u : ℂ) * ↑(Real.exp (-u*energy ξ))) * ↑(Real.sqrt (energy ξ)) * reg ν j 1 ξ := by
    rw [reg_one,Complex.real_smul,smooth]
    ring
  simp_rw [hh]
  rw [integral_mul_const,integral_mul_const,scalar (sq_nonneg _) (energy_nn ξ),Complex.real_smul,smooth]
  ring

variable {r θ L : ℝ}

theorem interp (hi : RieszThorinSymbols) (hr : 1 < r) (hrq : r < q) (hq : q < 2)
    (ht : 0 < θ) (ht' : θ < 1) (he : 1/q = (1-θ)/2 + θ/r)
    {U : MultiplierOp d (lpIndex r)} {V : MultiplierOp d (lpIndex 2)} {W : MultiplierOp d (lpIndex q)}
    (hu : HasSymbol U m) (hv : HasSymbol V m) (hw : HasSymbol W m) :
    ‖W‖ ≤ ‖V‖^(1-θ) * ‖U‖^θ := by
  have H : ∀ (a : ℝ≥0∞) [Fact (1 ≤ a)], a = 2 →
      ∀ V : MultiplierOp d a, HasSymbol V m →
        ‖W‖ ≤ ‖V‖ ^ (1-θ) * ‖U‖ ^ θ := by
    intro b _ hb T hT
    subst b
    exact hi q r θ hr hrq hq ht ht' he d m W U T hw hu hT
  exact H _ lp_two _ hv

theorem first_exists (hc : CowlingHeat) (hq : 1 < q)
    (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j : ℕ) :
    ∃ T : MultiplierOp d (lpIndex q), HasSymbol T (firstOrder ν j) := by
  let R := (2 : ℝ)^j
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨_,_,h⟩ := hc q hq
  obtain ⟨T,_,ht⟩ := h d (lpIndex q) (lpIndex_eq hq.le) (R^2)⁻¹ (by positivity)
  have ha : 1 < lpIndex q := by rw [lpIndex_eq hq.le]; exact ENNReal.one_lt_ofReal.mpr hq
  have ha' : lpIndex q < ⊤ := by rw [lpIndex_eq hq.le]; exact ENNReal.ofReal_lt_top
  obtain ⟨S,_,hs⟩ := young_fourier d _ ha ha' _ _ (ht.real_smul R) _ ν id measurable_id
  refine ⟨S,?_⟩
  convert hs using 1
  funext ξ
  have e : (R^2)⁻¹ * (∑ j, ξ j ^ 2) = (∑ j, ξ j ^ 2) / R^2 := by rw [div_eq_inv_mul]
  rw [firstOrder,e, Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sqrt_sq hR.le, ← mul_div_assoc, ← Complex.ofReal_mul]
  change ((↑(Real.sqrt (∑ k, ξ k ^ 2) * Real.exp (-π*(∑ k, ξ k ^ 2)/R^2)) : ℂ) * _) = _
  congr 2
  field_simp

theorem first_bound (h : LinearInputs) (hr : 1 < r) (hrq : r < q) (hq : q < 2)
    (ht : 0 < θ) (ht' : θ < 1) (he : 1/q = (1-θ)/2 + θ/r)
    [IsProbabilityMeasure ν] {U : MultiplierOp d (lpIndex r)}
    (hu : HasSymbol U (firstOrder ν j)) (hl : 1 ≤ L)
    (hm : ∀ ξ, ‖firstOrder ν j ξ‖ ≤ L) :
    ∃ W : MultiplierOp d (lpIndex q), HasSymbol W (firstOrder ν j) ∧ ‖W‖ ≤ L * (1+‖U‖) := by
  obtain ⟨V,hv⟩ := first_exists h.cowling (by norm_num : (1:ℝ) < 2) ν j
  obtain ⟨W,hw⟩ := first_exists h.cowling (hr.trans hrq) ν j
  have hl' : 0 ≤ L := zero_le_one.trans hl
  refine ⟨W,hw,(interp h.interpolation hr hrq hq ht ht' he hu hv hw).trans ?_⟩
  have hV := two_bound hl' hm hv
  have hL : ‖V‖^(1-θ) ≤ L := (Real.rpow_le_rpow (norm_nonneg _) hV (by linarith : 0 ≤ 1-θ)).trans
    (Real.rpow_le_self_of_one_le hl (by linarith))
  have hU : ‖U‖^θ ≤ 1+‖U‖ := (Real.rpow_le_rpow (norm_nonneg _) (by linarith : ‖U‖ ≤ 1+‖U‖) ht.le).trans
    (Real.rpow_le_self_of_one_le (by linarith [norm_nonneg U]) ht'.le)
  exact mul_le_mul hL hU (by positivity) hl'

theorem weaker {m : Point d → ℂ} {A B : ℝ} (h : testBound m q A) (hab : A ≤ B) :
    testBound m q B :=
  fun f => (h f).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hab) bot_le)

theorem phase_meas (ν : Measure (Point d)) [IsProbabilityMeasure ν] (t : ℝ) :
    Measurable (dilatedPhase ν t) := by
  let F (z : Point d × Point d) := Complex.exp (↑(-2 * π * dot (t • z.2) z.1) * Complex.I)
  have hc : Continuous F := by unfold F dot; fun_prop
  exact (hc.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

def factor := 4 / Real.Gamma (1/2)

theorem factor_pos : 0 < factor := by
  have := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/2)
  unfold factor
  positivity

theorem gap_at_one (hq : 1 < q) [IsProbabilityMeasure ν] {W : MultiplierOp d (lpIndex q)}
    (hw : HasSymbol W (firstOrder ν j)) (hl : 1 ≤ L)
    (hm : ∀ ξ, ‖firstOrder ν j ξ‖ ≤ L) (hs : 0 < s) :
    testBound (fun ξ => reg ν j 1 ξ * (1-smooth (s^2) ξ)) q (factor * s * ‖W‖) := by
  have ha : 1 < lpIndex q := by rw [lpIndex_eq hq.le]; exact ENNReal.one_lt_ofReal.mpr hq
  have ha' : lpIndex q < ⊤ := by rw [lpIndex_eq hq.le]; exact ENNReal.ofReal_lt_top
  let m := fun u ξ => firstOrder ν j ξ * smooth u ξ
  have hme : Measurable (firstOrder ν j) := by
    simp_rw [funext (reg_one ν j)]
    exact (show Measurable (fun ξ : Point d => (↑(Real.sqrt (energy ξ)) : ℂ)) by
      unfold energy; fun_prop).mul ((phase_meas ν 1).mul (phase_meas _ _))
  have hm' : Measurable (Function.uncurry m) :=
    (hme.comp measurable_snd).mul (show Measurable (fun z : ℝ × Point d => smooth z.1 z.2) by
      unfold smooth energy; fun_prop)
  have hn (u : ℝ) (hu : 0 < u) (ξ : Point d) : ‖m u ξ‖ ≤ L := by
    rw [show m u ξ = _ from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (smooth_le hu ξ)).trans (hm ξ)
  have hg (u : ℝ) (hu : 0 < u) (ξ : Euclid d) : ‖m u (fun i => ξ i)‖ ≤ L * (1 + ‖ξ‖) :=
    (hn u hu _).trans (le_mul_of_one_le_right (by linarith) (by linarith [norm_nonneg ξ]))
  have h (u : ℝ) (hu : 0 < u) : testBound (m u) q ‖W‖ := by
    obtain ⟨S,hS,hU⟩ := heat_mul ha ha' hw hu
    exact op_test hq (norm_nonneg _) (hn u hu) hU hS
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have hp := Real.Gamma_pos_of_pos hhalf
  obtain ⟨hi,hb⟩ := diff_int hhalf (by norm_num) (sq_nonneg s)
  rw [← Real.sqrt_eq_rpow,Real.sqrt_sq hs.le] at hb
  have h' := March.test_smul (PilotLean.A.Transfer.transfer hq hm' hg (measurable_diff _ _) hi h) (inv_pos.mpr hp).le
  have e : (fun ξ => (Real.Gamma (1/2))⁻¹ • ∫ u in Ioi (0:ℝ), diff (1/2) (s^2) u • m u ξ) =
      fun ξ => reg ν j 1 ξ * (1-smooth (s^2) ξ) := by
    funext ξ
    simp only [m, integral_gap, inv_smul_smul₀ hp.ne']
  rw [e, ← mul_assoc] at h'
  refine weaker h' (mul_le_mul_of_nonneg_right ?_ (norm_nonneg W))
  exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hp).le).trans_eq (by unfold factor; ring)

theorem scale_reg (ν : Measure (Point d)) (j : ℕ) (u : ℝ) (ξ : Point d) :
    reg ν j 1 (u • ξ) = reg ν j u ξ := by
  have H (t : ℝ) (x : Point d) : dot (t • x) (u • ξ) = dot ((t*u) • x) ξ := by
    unfold dot
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  simp only [reg,dilatedPhase,H,one_mul,mul_comm ((2:ℝ)^j)⁻¹ u,div_eq_mul_inv]

theorem scale_smooth (hu : 1 ≤ u) (s : ℝ) (ξ : Point d) :
    smooth ((s/u)^2) (u • ξ) = smooth (s^2) ξ := by
  have hu' : 0 < u := by linarith
  simp only [smooth,energy,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  congr 2
  field_simp

theorem gap (hq : 1 < q) [IsProbabilityMeasure ν] {W : MultiplierOp d (lpIndex q)}
    (hw : HasSymbol W (firstOrder ν j)) (hl : 1 ≤ L)
    (hm : ∀ ξ, ‖firstOrder ν j ξ‖ ≤ L) (hs : 0 < s) (hu : 1 ≤ u) :
    testBound (fun ξ => reg ν j u ξ * (1-smooth (s^2) ξ)) q (factor * s * ‖W‖) := by
  have hu' : 0 < u := by linarith
  have h := PilotLean.B.Transfer.scale_bound hu'.ne' (gap_at_one hq hw hl hm (div_pos hs hu'))
  simp_rw [scale_reg,scale_smooth hu] at h
  have hf := factor_pos
  exact weaker h (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_self hs.le hu) hf.le)
    (norm_nonneg _))

open March

theorem delta_le (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j n : ℕ) (u : ℝ) (hs : 0 < s)
    (ξ : Point d) : ‖delta ν j s u n ξ‖ ≤ 2^n := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := delta_int ν j n u hs ξ
  refine (integral_mono hi.norm (integrable_const ((2:ℝ)^n)) ?_).trans_eq (by simp)
  intro p
  dsimp only
  rw [norm_mul,exp_norm,one_mul,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (dlt_le (arg_re _ _ _).symm.le hs) _

def OK (m : Point d → ℂ) := Measurable m ∧ ∃ C : ℝ, ∀ ξ, ‖m ξ‖ ≤ C

theorem OK.mul {m n : Point d → ℂ} (hm : OK m) (hn : OK n) : OK (fun ξ => m ξ * n ξ) := by
  obtain ⟨hm,C,hC⟩ := hm
  obtain ⟨hn,D,hD⟩ := hn
  exact ⟨hm.mul hn, C*D, fun ξ => (norm_mul _ _).le.trans
    (mul_le_mul (hC ξ) (hD ξ) (norm_nonneg _) ((norm_nonneg _).trans (hC ξ)))⟩

theorem OK.neg {m : Point d → ℂ} (hm : OK m) : OK (fun ξ => -m ξ) := by
  obtain ⟨hm,C,hC⟩ := hm
  exact ⟨hm.neg, C, fun ξ => (norm_neg _).le.trans (hC ξ)⟩

theorem OK.int {m : Point d → ℂ} (hm : OK m) (f : 𝓢(Euclid d, ℂ)) :
    Integrable (Heat.weight m f) := by
  obtain ⟨hm,C,hC⟩ := hm
  refine ((𝓕 f).integrable.norm.const_mul C).mono' ?_ ?_
  · have H := hm.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable
    exact (H.mul (𝓕 f).continuous.measurable).aestronglyMeasurable
  · exact ae_of_all _ fun ξ => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

theorem test_add {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hq : 1 < q)
    {m n : Point d → ℂ} (hm : OK m) (hn : OK n)
    (h : testBound m q A) (h' : testBound n q B) : testBound (fun ξ => m ξ + n ξ) q (A+B) := by
  intro f
  change eLpNorm (Heat.response (fun ξ => m ξ + n ξ) f) _ _ ≤ _
  have he : Heat.weight (fun ξ => m ξ + n ξ) f = Heat.weight m f + Heat.weight n f := by
    funext ξ
    simp only [Heat.weight,add_mul,Pi.add_apply]
  rw [Heat.response,he,ENNReal.ofReal_add ha hb,add_mul]
  have he' : 𝓕⁻ (Heat.weight m f + Heat.weight n f) = Heat.response m f + Heat.response n f :=
    VectorFourier.fourierIntegral_add (e := Real.fourierChar) (L := -innerₗ (Euclid d))
      Real.continuous_fourierChar continuous_inner.neg (hm.int f) (hn.int f)
  rw [he']
  exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq.le)).trans (add_le_add (h f) (h' f))

theorem test_neg {A : ℝ} {m : Point d → ℂ} (h : testBound m q A) : testBound (fun ξ => -m ξ) q A := by
  intro f
  have he : PilotLean.B.Transfer.op (fun ξ => -m ξ) f = (-1:ℝ) • PilotLean.B.Transfer.op m f := by
    funext x
    simp only [PilotLean.B.Transfer.op,Real.fourierInv_eq',Pi.smul_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun ξ => ?_
    simp
  change eLpNorm (PilotLean.B.Transfer.op (fun ξ => -m ξ) f) _ _ ≤ _
  rw [he,eLpNorm_const_smul,eNorm_neg,eNorm_one,one_mul]
  exact h f

set_option maxHeartbeats 900000 in
theorem delta_ok (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j n : ℕ) (u : ℝ) (hs : 0 < s) :
    OK (delta ν j s u n) :=
  by
    have H : Measurable (fun ξ : Point d => (s,ξ)) := measurable_const.prodMk measurable_id
    refine ⟨?_, 2^n, delta_le ν j n u hs⟩
    change Measurable ((Function.uncurry (fun r => delta ν j r u n)) ∘ (fun ξ : Point d => (s,ξ)))
    exact (delta_meas ν j n u).comp H

theorem smooth_ok (d : ℕ) (hs : 0 < s) : OK (smooth (d:=d) s) :=
  ⟨by unfold smooth energy; fun_prop, 1, smooth_le hs⟩

theorem gap_ok (d : ℕ) (hs : 0 < s) : OK (fun ξ : Point d => 1-smooth s ξ) :=
  ⟨measurable_const.sub (smooth_ok d hs).1, 2, fun ξ =>
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [smooth_le hs ξ])⟩

theorem high_delta (hq : 1 < q) [IsProbabilityMeasure ν] {W : MultiplierOp d (lpIndex q)}
    (hw : HasSymbol W (firstOrder ν j)) (hl : 1 ≤ L)
    (hm : ∀ ξ, ‖firstOrder ν j ξ‖ ≤ L) (hs : 0 < s) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (hu : 1 ≤ u) :
    testBound (fun ξ => delta ν j s u n ξ * (1-smooth (t^2) ξ)) q (2^n * (factor * t * ‖W‖)) := by
  induction n generalizing u with
  | zero =>
    rw [delta_zero,pow_zero,one_mul]
    exact gap hq hw hl hm ht hu
  | succ n ih =>
    have h₁ := (delta_ok ν j n u hs).mul (gap_ok d (show 0 < t^2 by positivity))
    have h₂ := (delta_ok ν j n (u+s) hs).mul (gap_ok d (show 0 < t^2 by positivity))
    have hf := factor_pos
    rw [delta_step ν j n u hs,pow_succ' (2:ℝ) n,mul_assoc (2:ℝ),two_mul]
    have hp : 0 ≤ (2:ℝ)^n * (factor * t * ‖W‖) := by positivity
    convert test_add hp hp hq h₁ h₂.neg (ih hu) (test_neg (ih (u:=u+s) (by linarith))) using 1
    funext ξ
    rw [Pi.sub_apply,sub_mul, sub_eq_add_neg]

end PilotLean.A.High

end
