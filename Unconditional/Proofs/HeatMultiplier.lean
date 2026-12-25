module

public import Unconditional.Proofs.HeatPowers
public import Unconditional.Proofs.HeatResponse
public import Unconditional.Proofs.HeatKernel
public import Unconditional.Proofs.FractionalRegularity
public import Unconditional.Proofs.MultiplierTransfer
public import Unconditional.Proofs.SymbolInterpolation

@[expose] public section

/-! A direct proof of the heat multiplier bound without general functional calculus. -/

noncomputable section
namespace PilotLean.D.Heat
open MeasureTheory Unconditional Unconditional.Reduction Set
open scoped ENNReal SchwartzMap FourierTransform
variable {p q θ : ℝ}
theorem params (hp : 1 < p) :
    ∃ (q θ : ℝ) (n : ℕ), 1 < q ∧ 0 < θ ∧ θ < 1 ∧ 1/p = (1-θ)/2 + θ/q ∧
      0 < n ∧ 1 ≤ (1-θ) * n := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hi : 1/p < 1 := (div_lt_one hp0).mpr hp
  have hi' : 0 < 1/p := by positivity
  let δ := min (1/p) (1-1/p)
  have hd : 0 < δ := lt_min hi' (by linarith)
  have hd' : δ ≤ 1/p := min_le_left _ _
  have hd'' : δ ≤ 1-1/p := min_le_right _ _
  have hθ : 0 < 1-δ := by linarith
  have hdv : 0 < 1/p - δ/2 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  refine ⟨(1-δ)/(1/p - δ/2),1-δ,n,(one_lt_div hdv).mpr (by linarith),hθ,
    by linarith,?_,?_,?_⟩
  · rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hθ.ne']
    ring
  · exact_mod_cast (show (0:ℝ) < 1/δ by positivity).trans hn
  · rw [sub_sub_cancel,mul_comm]
    exact ((div_lt_iff₀ hd).mp hn).le

def cost (θ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ((min 1 (n * s)) ^ (1-θ) * (2:ℝ) ^ θ)^n

theorem cost_pos (θ : ℝ) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    0 < cost θ n s := by unfold cost; positivity

theorem cost_small {n : ℕ} (hn : 0 < n) (ht : θ < 1) (ha : 1 ≤ (1-θ)*n)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    cost θ n s ≤ ((n : ℝ)^(1-θ) * (2:ℝ)^θ)^n * s := by
  have hu : (min (1:ℝ) (n*s)) ^ (1-θ) ≤ ((n:ℝ)*s) ^ (1-θ) :=
    Real.rpow_le_rpow (by positivity) (min_le_right _ _) (by linarith)
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ (2:ℝ)^θ)) n).trans ?_
  rw [Real.mul_rpow (by positivity) hs.le, mul_right_comm, mul_pow, ← Real.rpow_mul_natCast hs.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hs.le hs' ha) (by positivity)

theorem cost_large {n : ℕ} (ht : θ < 1) {s : ℝ} (hs : 0 < s) :
    cost θ n s ≤ ((2:ℝ)^θ)^n := by
  have hu : (min (1:ℝ) (n*s)) ^ (1-θ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (min_le_left _ _) (by linarith)
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) hu) _

theorem cost_meas (θ : ℝ) (n : ℕ) : Measurable (cost θ n) := by
  unfold cost
  fun_prop

def wt (θ : ℝ) (n : ℕ) (c s : ℝ) := c * s ^ (-(3:ℝ)/2) * cost θ n s

theorem wt_meas (θ : ℝ) (n : ℕ) (c : ℝ) : Measurable (wt θ n c) := by
  unfold wt cost
  fun_prop

theorem wt_int {n : ℕ} (hn : 0 < n) (ht : θ < 1) (ha : 1 ≤ (1-θ)*n) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (wt θ n c) (Ioi 0) := by
  have he : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ioi, mem_Ioc, mem_union]; constructor
    · exact fun h => (le_or_gt x 1).imp_left fun hx => ⟨h,hx⟩
    · rintro (h|h)
      · exact h.1
      · exact lt_trans zero_lt_one h
  rw [he, integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun s : ℝ => s ^ (-(3:ℝ)/2+1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    let J := ((n : ℝ)^(1-θ) * (2:ℝ)^θ)^n
    refine (hi.const_mul (c*J)).mono' (wt_meas θ n c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    have hpos := cost_pos θ hn hs0
    rw [wt,Real.norm_eq_abs,abs_of_pos (by positivity),Real.rpow_add_one hs0.ne']
    refine (mul_le_mul_of_nonneg_left (cost_small hn ht ha hs0 hs.2) (by positivity)).trans_eq ?_
    unfold J
    ring
  · have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ)/2 < -1) zero_lt_one
    refine (hi.const_mul (c*((2:ℝ)^θ)^n)).mono' (wt_meas θ n c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hpos := cost_pos θ hn hs0
    rw [wt,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (cost_large ht hs0) (by positivity)).trans_eq ?_
    ring

theorem integrate {n : ℕ} (hn : 0 < n) (ht : θ < 1) (ha : 1 ≤ (1-θ)*n) {c : ℝ} (hc : 0 < c)
    {d : ℕ} (hp : 1 < p) (F : ℝ → Euclid d → ℂ) (hm : Measurable (Function.uncurry F))
    (B : ℝ≥0∞) (hb : ∀ s : ℝ, 0 < s →
      eLpNorm (F s) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (cost θ n s) * B) :
    eLpNorm (fun x => ∫ s in Ioi (0:ℝ), (c*s^(-(3:ℝ)/2)) • F s x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((∫ s in Ioi (0:ℝ), |wt θ n c s|) + 1) * B := by
  let G (x : Euclid d) (s : ℝ) := (cost θ n s)⁻¹ • F s x
  have mg : Measurable (Function.uncurry G) :=
    ((cost_meas θ n).comp measurable_snd).inv.smul (hm.comp measurable_swap)
  have he (x : Euclid d) : (∫ s in Ioi (0:ℝ), (c*s^(-(3:ℝ)/2)) • F s x) =
      ∫ s in Ioi (0:ℝ), wt θ n c s • G x s := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro s hs
    change _ = wt θ n c s • G x s
    dsimp only [wt,G]
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ (cost_pos θ hn hs).ne',mul_one]
  simp_rw [he]
  refine (PilotLean.B.Transfer.weighted hp.le (wt_meas θ n c) (wt_int hn ht ha hc) mg ?_).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) bot_le)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := cost_pos θ hn hs
  change eLpNorm ((cost θ n s)⁻¹ • F s) _ _ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h), ENNReal.ofReal_inv_of_pos h]
  refine (mul_le_mul_of_nonneg_left (hb s hs) bot_le).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

end PilotLean.D.Heat
end
noncomputable section
namespace PilotLean.D.Heat
open MeasureTheory Unconditional Unconditional.Reduction Set
open scoped ENNReal SchwartzMap FourierTransform

theorem uniform : ∀ p : ℝ, 1 < p → ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) (t : ℝ), 0 < t →
    Unconditional.Reduction.testBound (fun ξ : Point d =>
      ↑(Real.sqrt (t * ∑ j, ξ j ^ 2) * Real.exp (-Real.pi * (t * ∑ j, ξ j ^ 2)))) p B := by
  intro p hp
  obtain ⟨q,θ,n,hq,ht,ht',he,hn,ha⟩ := params hp
  obtain ⟨c,hc,hr⟩ := PilotLean.C.Heat.represent n hn
  refine ⟨(∫ s in Ioi (0:ℝ), |wt θ n c s|) + 1,
    add_pos_of_nonneg_of_pos (integral_nonneg (fun _ => abs_nonneg _)) zero_lt_one,?_⟩
  intro d t ht0 f
  change eLpNorm (𝓕⁻ (fun ξ : Euclid d =>
    (↑(Real.sqrt (heatEnergy t ξ) * Real.exp (-Real.pi * heatEnergy t ξ)) : ℂ) *
    𝓕 (f : Euclid d → ℂ) ξ)) (ENNReal.ofReal p) volume ≤ _
  rw [hr d t ht0 f]
  refine integrate hn ht' ha hc hp (PilotLean.C.Heat.slice n t f) (PilotLean.C.Heat.slice_meas n t f) _ ?_
  intro s hs
  exact PilotLean.B.Heat.power hp hq ht ht' he (Interpolation.interpolate_all hp hq ht ht' he)
    n hn d t s ht0 hs f

theorem cowling : Unconditional.CowlingHeat :=
  PilotLean.A.Heat.build PilotLean.C.fractional uniform

end PilotLean.D.Heat
end
