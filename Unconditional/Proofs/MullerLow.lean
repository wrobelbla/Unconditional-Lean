module

public import Unconditional.Proofs.MullerHigh

@[expose] public section

/-! Moments and the low-frequency contribution. -/

open MeasureTheory Set Unconditional PilotLean.Phase
open scoped ENNReal
noncomputable section
-- Moments
namespace PilotLean.A.Moment
open MeasureTheory Set Unconditional Unconditional.Reduction Filter ProbabilityTheory
open scoped FourierTransform SchwartzMap ENNReal Real Topology
variable {a b s : ℝ} {d n : ℕ} {ν : Measure (Point d)} {ξ : Point d}

def cap (ξ : Point d) (s : ℝ) := {x : Point d | s ≤ dot x ξ}
def tail (ν : Measure (Point d)) (ξ : Point d) (s : ℝ) := ν.real {x | s ≤ |dot x ξ|}

theorem dot_flip (x ξ : Point d) : dot (-x) ξ = dot x (-ξ) := by
  simp [dot]
theorem dot_neg (x ξ : Point d) : dot x (-ξ) = -dot x ξ := by
  simp [dot]

theorem flip (hsym : Symmetric a b ν) (ξ : Point d) (s : ℝ) :
    ν (cap (-ξ) s) = ν (cap ξ s) := by
  obtain ⟨K,hK,_,_,hn,_,rfl,_⟩ := hsym
  have he : cap (-ξ) s ∩ K = (fun x => -x) ⁻¹' (cap ξ s ∩ K) := by
    ext x
    simp only [mem_inter_iff,cap,mem_ofPred_eq,mem_preimage,dot_flip]
    exact and_congr_right (fun _ => ⟨hn _, fun h => by simpa using hn _ h⟩)
  rw [Measure.restrict_apply' hK.measurableSet,he,Measure.restrict_apply' hK.measurableSet]
  exact (Measure.measurePreserving_neg volume).measure_preimage
    ((isClosed_le continuous_const (show Continuous (fun x : Point d => dot x ξ) by
      unfold dot; fun_prop)).measurableSet.inter hK.measurableSet).nullMeasurableSet

theorem cap_zero (hsym : Symmetric a b ν) (ξ : Point d) : 1 ≤ 2 * ν (cap ξ 0) := by
  have := Fraction.prob hsym
  have he : cap ξ 0 ∪ cap (-ξ) 0 = univ := eq_univ_of_forall fun x => by
    simp only [mem_union,cap,mem_ofPred_eq,dot_neg,neg_nonneg]
    exact le_total _ _
  have hh := measure_union_le (μ:=ν) (cap ξ 0) (cap (-ξ) 0)
  rwa [he,measure_univ,flip hsym,← two_mul] at hh

theorem cap_double (hsym : Symmetric a b ν) (ξ : Point d) (s : ℝ) :
    ν (cap ξ (2*s)) ≤ 2 * (ν (cap ξ s))^2 := by
  refine (le_mul_of_one_le_left bot_le (cap_zero hsym ξ)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bot_le
  obtain ⟨K,hK,hc,_,_,_,rfl,_⟩ := hsym
  simp only [Measure.restrict_apply' hK.measurableSet]
  have hk (t : ℝ) : IsCompact (cap ξ t ∩ K) :=
    hK.inter_left (isClosed_le continuous_const (by unfold dot; fun_prop))
  rcases (cap ξ 0 ∩ K).eq_empty_or_nonempty with h|h₁
  · simp [h]
  rcases (cap ξ (2*s) ∩ K).eq_empty_or_nonempty with h|h₂
  · simp [h]
  have hb := solved d _ _ (hk 0) h₁ (hk (2*s)) h₂ (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have he : volume (cap ξ 0 ∩ K) ^ (1/2:ℝ) * volume (cap ξ (2*s) ∩ K) ^ (1/2:ℝ)
      ≤ volume (cap ξ s ∩ K) := by
    refine hb.trans (measure_mono ?_)
    rintro z ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,rfl⟩
    refine ⟨?_,hc hx' hy' (by norm_num) (by norm_num) (by norm_num)⟩
    have H : dot ((1/2:ℝ) • x + (1/2:ℝ) • y) ξ = (1/2)*dot x ξ + (1/2)*dot y ξ := by
      simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change 0 ≤ dot x ξ at hx
    change 2*s ≤ dot y ξ at hy
    change s ≤ _
    rw [H]
    linarith
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,← ENNReal.rpow_mul_natCast,← ENNReal.rpow_mul_natCast] at hh
  norm_num at hh
  exact hh

theorem tail_double (hsym : Symmetric a b ν) (ξ : Point d) (s : ℝ) :
    tail ν ξ (2*s) ≤ 4 * (tail ν ξ s)^2 := by
  have := Fraction.prob hsym
  have he : {x | 2*s ≤ |dot x ξ|} = cap ξ (2*s) ∪ cap (-ξ) (2*s) := by
    ext x
    simp only [mem_union,cap,mem_ofPred_eq,dot_neg,le_abs]
  have hh : ν {x | 2*s ≤ |dot x ξ|} ≤ 4 * (ν {x | s ≤ |dot x ξ|})^2 := by
    rw [he]
    refine (measure_union_le _ _).trans ?_
    rw [flip hsym,← two_mul,show (4:ℝ≥0∞) = 2*2 by norm_num,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((cap_double hsym ξ s).trans ?_) bot_le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le
      (measure_mono (fun x hx => le_trans (show s ≤ dot x ξ from hx) (le_abs_self (dot x ξ)))) _) bot_le
  simpa only [tail,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (by finiteness) hh

def len (ξ : Point d) := Real.sqrt (∑ i, ξ i^2)
theorem len_nn (ξ : Point d) : 0 ≤ len ξ := Real.sqrt_nonneg _
theorem len_sq (ξ : Point d) : len ξ ^ 2 = ∑ i, ξ i^2 := Real.sq_sqrt (by positivity)

theorem tail_second (ha : 0 < a) (hsym : Symmetric a b ν) (ξ : Point d) (hs : 0 < s) :
    s^2 * tail ν ξ s ≤ (b*len ξ)^2 := by
  obtain ⟨K,hK,_,_,_,_,rfl,σ,hσ,hσ',hc⟩ := hsym
  have he : {x : Point d | s ≤ |dot x ξ|} = {x | s^2 ≤ (dot x ξ)^2} := by
    ext x; simp [← sq_le_sq₀ hs.le (abs_nonneg (dot x ξ)),sq_abs]
  rw [tail,he,mul_pow,len_sq]
  have hi : IntegrableOn (fun x => (dot x ξ)^2) K :=
    (show Continuous (fun x : Point d => (dot x ξ)^2) by unfold dot; fun_prop).continuousOn.integrableOn_compact hK
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi _).trans ?_
  rw [hc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hσ' _) (by positivity)

def rad (n : ℕ) (b : ℝ) := 8 * 2^n * b

theorem tail_decay (ha : 0 < a) (hb : 0 < b) (hsym : Symmetric a b ν)
    (n : ℕ) (ξ : Point d) (hs : 0 < s) (h : rad n b * len ξ ≤ s) :
    tail ν ξ (2*s) ≤ (2 * 2^n)⁻¹ * tail ν ξ s := by
  have h₀ : 0 ≤ tail ν ξ s := measureReal_nonneg
  have hx : 0 ≤ len ξ := len_nn _
  have hr : 1 ≤ (8:ℝ)*2^n := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]
  have he : s^2 * (8*2^n * tail ν ξ s) ≤ s^2 * 1 := by
    rw [mul_left_comm,mul_one]
    refine (mul_le_mul_of_nonneg_left (tail_second ha hsym ξ hs) (by positivity)).trans ?_
    have h' := pow_le_pow_left₀ (by unfold rad; positivity) h 2
    unfold rad at h'
    rw [mul_assoc,mul_pow] at h'
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)).trans h'
  have hu := le_of_mul_le_mul_left he (by positivity : 0 < s ^ 2)
  refine (tail_double hsym ξ s).trans ?_
  rw [sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h₀
  rw [← one_div,le_div_iff₀ (by positivity)]
  linarith

theorem body_int (hsym : Symmetric a b ν) (n : ℕ) (ξ : Point d) :
    Integrable (fun x => |dot x ξ| ^ n) ν := by
  obtain ⟨K,hK,_,_,_,_,rfl,_⟩ := hsym
  exact (show Continuous (fun x : Point d => |dot x ξ| ^ n) by
    unfold dot; fun_prop).continuousOn.integrableOn_compact hK

theorem body_moment (ha : 0 < a) (hb : 0 < b) (hsym : Symmetric a b ν)
    (hn : 0 < n) (ξ : Point d) :
    (∫ x, |dot x ξ| ^ n ∂ν) ≤ 2 * 2^n * (rad n b)^n * len ξ ^ n := by
  have := Fraction.prob hsym
  let R := rad n b * len ξ
  have hR : 0 ≤ R := mul_nonneg (by unfold rad; positivity) (len_nn _)
  let F (s : ℝ) := ν.real {x | s ≤ |dot x ξ| ^ n}
  have hh : (∫ x, |dot x ξ| ^ n ∂ν) = ∫ s in Ioi 0, F s :=
    (body_int hsym n ξ).integral_eq_integral_meas_le (ae_of_all _ fun _ => by positivity)
  have he (s : ℝ) (hs : 0 ≤ s) : F (s^n) = tail ν ξ s := by
    unfold F tail
    congr 1
    ext x
    simp only [mem_ofPred_eq,pow_le_pow_iff_left₀ hs (abs_nonneg _) hn.ne']
  have hle (s : ℝ) (hs : 0 < s) :
      F (s*2^n) ≤ (Ioc 0 (R^n)).indicator (fun _ => 1) s + (2 * 2^n)⁻¹ * F s := by
    rcases le_or_gt s (R^n) with h|h
    · rw [indicator_of_mem (show s ∈ Ioc 0 (R^n) from ⟨hs,h⟩)]
      exact (show F (s*2^n) ≤ 1 from measureReal_le_one).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) measureReal_nonneg))
    rw [indicator_of_notMem (show s ∉ Ioc 0 (R^n) from fun he => h.not_ge he.2),zero_add]
    let t := s ^ (n:ℝ)⁻¹
    have ht : 0 < t := by unfold t; positivity
    have ht' : t^n = s := Real.rpow_inv_natCast_pow hs.le hn.ne'
    have hRt : R ≤ t := (pow_le_pow_iff_left₀ hR ht.le hn.ne').mp (by rw [ht']; exact h.le)
    rw [← ht',mul_comm,← mul_pow,he _ (by positivity),he _ ht.le]
    exact tail_decay ha hb hsym n ξ ht hRt
  rw [hh, mul_assoc (2*2^n), ← mul_pow]
  by_cases h0 : (∫ s in Ioi 0, F s) = 0
  · rw [h0]
    change 0 ≤ _ * R^n
    positivity
  have hi : IntegrableOn F (Ioi 0) := Integrable.of_integral_ne_zero h0
  have hc : IntegrableOn (fun s : ℝ => (1:ℝ)) (Ioc 0 (R^n)) :=
    (integrableOn_const (by rw [Real.volume_Ioc]; finiteness))
  have hg := hc.integrable_indicator measurableSet_Ioc
  have h := integral_mono_of_nonneg
    (show 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s => F (s*2^n)) from ae_of_all _ fun _ => measureReal_nonneg)
    ((hg.integrableOn).add (hi.const_mul ((2 * 2^n)⁻¹))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hle s hs)
  · rw [integral_comp_mul_right_Ioi F 0 (by positivity : (0:ℝ) < 2^n),zero_mul,smul_eq_mul,
      integral_add' hg.integrableOn (hi.const_mul _),integral_const_mul,
      setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
      setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le (by positivity),sub_zero] at h
    change _ ≤ (2 * 2^n) * R^n
    field_simp at h
    linarith

theorem gauss_map (ξ : Point d) :
    (scoreMeasure d 1).map (fun x => dot x ξ) =
      (gaussianReal 0 heatVariance).map (fun x => len ξ*x) := by
  have hm : Measurable (fun x => dot x ξ) := by unfold dot; fun_prop
  have : IsProbabilityMeasure ((scoreMeasure d 1).map (fun x => dot x ξ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_mul,charFun_gaussianReal,charFun_apply_real,
    integral_map hm.aemeasurable (show Measurable (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) by
      fun_prop).aestronglyMeasurable]
  let r := t/(-2*π)
  have he (x : Point d) :
      (t:ℂ) * ↑(dot x ξ) = ↑(-2*π*dot x (r • ξ)) := by
    have H : dot x (r • ξ) = r * dot x ξ := by
      simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [H,← Complex.ofReal_mul,← mul_assoc,show -2 * π * r = t by unfold r; field_simp]
  simp_rw [he]
  rw [score_fourier (by norm_num : (0:ℝ) < 1),Complex.ofReal_exp]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,← len_sq,
    show (heatVariance : ℝ) = (2 * π)⁻¹ from rfl]
  congr 1
  unfold r
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

def gaussConst (n : ℕ) := ∫ x : ℝ, |x|^n ∂gaussianReal 0 heatVariance

theorem gauss_moment (ξ : Point d) (n : ℕ) :
    Integrable (fun x => |dot x ξ| ^ n) (scoreMeasure d 1) ∧
    (∫ x, |dot x ξ|^n ∂scoreMeasure d 1) = gaussConst n * len ξ ^ n := by
  have hi : Integrable (fun x : ℝ => |x|^n) (gaussianReal 0 heatVariance) :=
    integrable_pow_abs_of_mem_interior_integrableExpSet (X:=id)
      (by rw [integrableExpSet_id_gaussianReal,interior_univ]; trivial) n
  have hm : Measurable (fun x => dot x ξ) := by unfold dot; fun_prop
  have hm' : Measurable (fun x : ℝ => len ξ*x) := by fun_prop
  have hf : Measurable (fun x : ℝ => |x|^n) := by fun_prop
  constructor
  · have H : Integrable (fun x : ℝ => |x|^n) ((scoreMeasure d 1).map (fun x => dot x ξ)) := by
      rw [gauss_map,integrable_map_measure hf.aestronglyMeasurable hm'.aemeasurable]
      simpa only [Function.comp_def,abs_mul,mul_pow,abs_of_nonneg (len_nn ξ)] using hi.const_mul (len ξ^n)
    exact H.comp_measurable hm
  · have he := integral_map (μ:=scoreMeasure d 1) hm.aemeasurable hf.aestronglyMeasurable
    rw [gauss_map,integral_map hm'.aemeasurable hf.aestronglyMeasurable] at he
    rw [← he]
    simp only [abs_mul,mul_pow,abs_of_nonneg (len_nn ξ),integral_const_mul,gaussConst]
    ring

open Fraction

theorem arg_power (j n : ℕ) (ξ : Point d) (p : Pair d) :
    ‖arg j ξ p‖^n ≤ (4*π)^n * (|dot p.1 ξ|^n + |dot p.2 ξ|^n) := by
  have H : dot (vec j p) ξ = dot p.1 ξ + ((2:ℝ)^j)⁻¹ * dot p.2 ξ := by
    simp only [vec,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := (abs_add_le (dot p.1 ξ) (((2:ℝ)^j)⁻¹ * dot p.2 ξ)).trans
    (add_le_add le_rfl (show |((2:ℝ)^j)⁻¹ * dot p.2 ξ| ≤ |dot p.2 ξ| by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (2^j:ℝ)⁻¹)]
      exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))))
  have hb : ‖arg j ξ p‖ ≤ (4*π)*max |dot p.1 ξ| |dot p.2 ξ| := by
    rw [arg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < 2*π),H]
    rw [show (4:ℝ)*π= 2*π*2 by ring,mul_assoc (2*π) 2]
    rw [two_mul (max (abs (dot p.1 ξ)) (abs (dot p.2 ξ)))]
    exact mul_le_mul_of_nonneg_left (h.trans (add_le_add (le_max_left _ _) (le_max_right _ _))) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) hb n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (abs (dot p.1 ξ)) (abs (dot p.2 ξ)) with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

def momentC (n : ℕ) (b : ℝ) :=
  (4*π)^n * (2 * 2^n * (rad n b)^n + gaussConst n)

theorem moment_nonneg (n : ℕ) (hb : 0 < b) : 0 ≤ momentC n b := by
  have hh : 0 ≤ gaussConst n := integral_nonneg (fun _ => by positivity)
  unfold momentC rad
  positivity

theorem moment (ha : 0 < a) (hb : 0 < b) (hsym : Symmetric a b ν)
    (hn : 0 < n) (j : ℕ) (ξ : Point d) :
    Integrable (fun p => ‖arg j ξ p‖^n) (ν.prod (scoreMeasure d 1)) ∧
    (∫ p, ‖arg j ξ p‖^n ∂ν.prod (scoreMeasure d 1)) ≤ momentC n b * len ξ ^ n := by
  have := Fraction.prob hsym
  have hi := body_int hsym n ξ
  obtain ⟨hg,he⟩ := gauss_moment ξ n
  have hi' := hi.comp_fst (scoreMeasure d 1)
  have hg' := hg.comp_snd ν
  have H := (hi'.add hg').const_mul ((4 * π)^n)
  have hm : Integrable (fun p => ‖arg j ξ p‖^n) (ν.prod (scoreMeasure d 1)) := by
    refine H.mono' (show Continuous (fun p => ‖arg j ξ p‖^n) by unfold arg vec dot; fun_prop).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact arg_power j n ξ p
  refine ⟨hm,(integral_mono hm H (arg_power j n ξ)).trans ?_⟩
  rw [integral_const_mul,integral_add' hi' hg', integral_fun_fst (fun x => |dot x ξ| ^ n),integral_fun_snd (fun x => |dot x ξ| ^ n)]
  simp only [probReal_univ,one_smul,he]
  refine (mul_le_mul_of_nonneg_left (add_le_add (body_moment ha hb hsym hn ξ) le_rfl)
    (by positivity : 0 ≤ (4*π)^n)).trans_eq ?_
  unfold momentC
  ring

theorem pow_exp (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n * Real.exp (-(x^2)) ≤ (n:ℝ)^n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have he : x ≤ n * Real.exp (x^2/n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x^2/n)) hn0.le)
    rw [mul_add,mul_div_cancel₀ _ hn0.ne']
    nlinarith [sq_nonneg (x-1)]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  refine (pow_le_pow_left₀ hx he n).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ hn0.ne']

end PilotLean.A.Moment

-- Low
namespace PilotLean.A.Low
open PilotLean.B.Heat (heat_mul two_bound op_test)
open MeasureTheory Set Unconditional Unconditional.Reduction Filter PilotLean.A.Fraction
open PilotLean.A.Moment PilotLean.A.High PilotLean.A.March
open scoped FourierTransform SchwartzMap ENNReal Real Topology
variable {a b s t u p q r θ β : ℝ} {d n j : ℕ} {ν : Measure (Point d)}

theorem small (ha : 0 < a) (hb : 0 < b) (hsym : Symmetric a b ν)
    (hn : 0 < n) (j : ℕ) (u : ℝ) (hs : 0 < s) (ξ : Point d) :
    ‖delta ν j s u n ξ‖ ≤ (2*s)^n * (momentC n b * len ξ ^ n) := by
  have := prob hsym
  obtain ⟨hi,hb'⟩ := moment ha hb hsym hn j ξ
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (delta_int ν j n u hs ξ).norm (hi.const_mul ((2*s)^n)) ?_).trans ?_)
  rotate_left
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  intro x
  dsimp only
  rw [norm_mul,exp_norm,one_mul,norm_pow,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (dlt_le' (arg_re _ _ _).symm.le hs).trans_eq (by ring)

def lowC (n : ℕ) (b : ℝ) := 2^n * momentC n b * (n:ℝ)^n
theorem lowC_nn (n : ℕ) (hb : 0 < b) : 0 ≤ lowC n b := by
  have := moment_nonneg n hb
  unfold lowC
  positivity

theorem small_smooth (ha : 0 < a) (hb : 0 < b) (hsym : Symmetric a b ν)
    (hn : 0 < n) (j : ℕ) (u : ℝ) (hs : 0 < s) (ht : 0 < t) (ξ : Point d) :
    ‖delta ν j s u n ξ * smooth (t^2) ξ‖ ≤ lowC n b * (s/t)^n := by
  rw [norm_mul,smooth,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    energy,← len_sq,neg_mul,← mul_pow]
  refine (mul_le_mul_of_nonneg_right (small ha hb hsym hn j u hs ξ) (Real.exp_pos _).le).trans ?_
  have hL := len_nn ξ
  have hM := moment_nonneg n hb
  calc
    _ = (2^n * momentC n b * (s/t)^n) * ((t*len ξ)^n * Real.exp (-((t*len ξ)^2))) := by
      rw [mul_pow (2:ℝ),mul_pow t _ n,div_pow]; field_simp
    _ ≤ (2^n * momentC n b * (s/t)^n) * (n:ℝ)^n :=
      mul_le_mul_of_nonneg_left (pow_exp hn (by positivity)) (by positivity)
    _ = _ := by unfold lowC; ring

theorem reg_operator (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j : ℕ) (u : ℝ)
    (hp : 1 < p) :
    ∃ T : MultiplierOp d (lpIndex p), ‖T‖ ≤ 1 ∧ HasSymbol T (reg ν j u) := by
  have ha : 1 < lpIndex p := by rw [lpIndex_eq hp.le]; exact ENNReal.one_lt_ofReal.mpr hp
  have ha' : lpIndex p < ⊤ := by rw [lpIndex_eq hp.le]; exact ENNReal.ofReal_lt_top
  let I : MultiplierOp d (lpIndex p) := ContinuousLinearMap.id ℂ _
  have hi : HasSymbol I (fun _ => 1) := by
    intro f
    refine ⟨f, f.continuous, f.integrable, f.coeFn_toLp _ volume,
      ⟨_, fun x => f.norm_le_seminorm ℂ x⟩, ?_⟩
    filter_upwards with ξ
    simp only [one_mul, SchwartzMap.fourier_coe]
  obtain ⟨T,ht,hT⟩ := young_fourier d _ ha ha' _ _ hi _ ν (fun x => u • x) (by fun_prop)
  obtain ⟨W,hw,hW⟩ := young_fourier d _ ha ha' _ _ hT _ (scoreMeasure d 1)
    (fun x => (u/(2:ℝ)^j) • x) (by fun_prop)
  refine ⟨W,hw.trans (ht.trans (ContinuousLinearMap.norm_id_le (𝕜 := ℂ)
     (E := ProbConv.E d (lpIndex p)))),?_⟩
  simp only [one_mul] at hW
  exact hW

theorem delta_operator (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j n : ℕ) (u : ℝ)
    (hp : 1 < p) (hs : 0 < s) :
    ∃ T : MultiplierOp d (lpIndex p), ‖T‖ ≤ 2^n ∧ HasSymbol T (delta ν j s u n) := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,delta_zero]
    exact reg_operator ν j u hp
  | succ n ih =>
    obtain ⟨U,hu,hU⟩ := ih u
    obtain ⟨V,hv,hV⟩ := ih (u+s)
    refine ⟨U + (-1:ℝ) • V,?_,?_⟩
    · have h := (norm_add_le U ((-1:ℝ) • V)).trans (add_le_add le_rfl (norm_smul_le (-1:ℝ) V))
      rw [norm_neg,norm_one,one_mul] at h
      rw [pow_succ',two_mul]
      exact h.trans (add_le_add hu hv)
    · rw [delta_step ν j n u hs]
      convert hU.add (hV.real_smul (-1)) using 1
      funext ξ
      simp [sub_eq_add_neg]

theorem low_operator (ν : Measure (Point d)) [IsProbabilityMeasure ν] (j n : ℕ) (u : ℝ)
    (hp : 1 < p) (hs : 0 < s) (ht : 0 < t) :
    ∃ T : MultiplierOp d (lpIndex p), ‖T‖ ≤ 2^n ∧
      HasSymbol T (fun ξ => delta ν j s u n ξ * smooth (t^2) ξ) := by
  have ha : 1 < lpIndex p := by rw [lpIndex_eq hp.le]; exact ENNReal.one_lt_ofReal.mpr hp
  have ha' : lpIndex p < ⊤ := by rw [lpIndex_eq hp.le]; exact ENNReal.ofReal_lt_top
  obtain ⟨U,hu,hU⟩ := delta_operator ν j n u hp hs
  obtain ⟨W,hw,hW⟩ := heat_mul ha ha' hU (show 0 < t^2 by positivity)
  exact ⟨W,hw.trans hu,hW⟩

theorem power_le (hs : 0 < s) (hs' : s ≤ 1) (h : β ≤ (1-β)*n*(1-θ)) :
    ((s/s^β)^n) ^ (1-θ) ≤ s^β := by
  have he : s / s^β = s ^ (1-β) := by rw [Real.rpow_sub hs,Real.rpow_one]
  rw [he,← Real.rpow_mul_natCast hs.le,← Real.rpow_mul hs.le]
  exact Real.rpow_le_rpow_of_exponent_ge hs hs' h

def constL (b θ : ℝ) (n : ℕ) := lowC n b ^ (1-θ) * ((2:ℝ)^n)^θ
theorem constL_nn (hb : 0 < b) (θ : ℝ) (n : ℕ) : 0 ≤ constL b θ n := by
  have := lowC_nn n hb
  unfold constL
  positivity

theorem low (hi : RieszThorinSymbols) (hr : 1 < r) (hrq : r < q) (hq : q < 2)
    (hθ : 0 < θ) (hθ' : θ < 1) (he : 1/q = (1-θ)/2 + θ/r)
    (ha : 0 < a) (hb : 0 < b) (hsym : Symmetric a b ν)
    (hn : 0 < n) (j : ℕ) (u : ℝ) (hs : 0 < s) (hs' : s ≤ 1)
    (h : β ≤ (1-β)*n*(1-θ)) :
    testBound (fun ξ => delta ν j s u n ξ * smooth ((s^β)^2) ξ) q
      (s^β * constL b θ n) := by
  have := prob hsym
  have ht : 0 < s^β := by positivity
  obtain ⟨U,hU,hu⟩ := low_operator ν j n u hr hs ht
  obtain ⟨V,_,hv⟩ := low_operator ν j n u (by norm_num : (1:ℝ) < 2) hs ht
  obtain ⟨W,_,hw⟩ := low_operator ν j n u (hr.trans hrq) hs ht
  have hL := lowC_nn n hb
  have hM := constL_nn hb θ n
  have hm := small_smooth ha hb hsym hn j u hs ht
  have hV := two_bound (by positivity) hm hv
  refine op_test (hr.trans hrq) (by positivity) hm hw
    ((interp hi hr hrq hq hθ hθ' he hu hv hw).trans ?_)
  refine (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hV (by linarith : 0 ≤ 1-θ))
    (Real.rpow_le_rpow (norm_nonneg _) hU hθ.le) (by positivity) (by positivity)).trans ?_
  rw [Real.mul_rpow hL (by positivity)]
  unfold constL
  rw [mul_comm (lowC n b ^ (1-θ)),mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_le hs hs' h) hM

theorem parameters (hr : 1 < r) (hrq : r < q) (hq : q < 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 1/q = (1-θ)/2 + θ/r := by
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have h2 : 0 < 2-r := by linarith
  have hd := mul_pos hq0 h2
  refine ⟨r * (2-q) / (q * (2-r)), div_pos (mul_pos hr0 (sub_pos.mpr hq)) hd, ?_, ?_⟩
  · rw [div_lt_iff₀ hd]; linarith
  · field_simp
    ring

theorem order (hb : β < 1) (ht : θ < 1) :
    ∃ n : ℕ, β ≤ (1-β)*((n+1:ℕ):ℝ)*(1-θ) := by
  have hp := mul_pos (sub_pos.mpr hb) (sub_pos.mpr ht)
  obtain ⟨n,hn⟩ := exists_nat_gt (β / ((1-β)*(1-θ)))
  refine ⟨n,?_⟩
  rw [div_lt_iff₀ hp] at hn
  push_cast
  linarith

variable {L α : ℝ}

def fullC (n : ℕ) (b θ L : ℝ) := 2^n + constL b θ n + 2^n * factor * L

theorem fullC_pos (n : ℕ) (hb : 0 < b) (θ : ℝ) (hl : 1 ≤ L) : 0 < fullC n b θ L := by
  have hx : 0 < L := by linarith
  have hf := factor_pos
  have hk := constL_nn hb θ n
  unfold fullC
  positivity

theorem full (h : LinearInputs) (hr : 1 < r) (hrq : r < q) (hq : q < 2)
    (hθ : 0 < θ) (hθ' : θ < 1) (he : 1/q = (1-θ)/2 + θ/r)
    (ha : 0 < a) (hb : 0 < b) (hsym : Symmetric a b ν)
    (hβ : 0 < β) (hn : 0 < n) (hord : β ≤ (1-β)*n*(1-θ))
    {U : MultiplierOp d (lpIndex r)} (hu : HasSymbol U (firstOrder ν j))
    (hl : 1 ≤ L) (hm : ∀ ξ, ‖firstOrder ν j ξ‖ ≤ L)
    (hs : 0 < s) :
    testBound (delta ν j s 1 n) q (cutoff β s * (fullC n b θ L * (1+‖U‖))) := by
  have := prob hsym
  have hq1 := hr.trans hrq
  have hf := factor_pos
  have hL : 0 < L := by linarith
  have hc := constL_nn hb θ n
  have ht : 0 < s^β := by positivity
  rcases le_total s 1 with hs'|hs'
  · obtain ⟨W,hw,hW⟩ := first_bound h hr hrq hq hθ hθ' he hu hl hm
    have h₁ := low h.interpolation hr hrq hq hθ hθ' he ha hb hsym hn j 1 hs hs' hord
    have h₂ := high_delta hq1 hw hl hm hs ht n le_rfl
    have h₃ := delta_ok ν j n 1 hs
    have h₄ := test_add (by positivity) (by positivity) hq1 (h₃.mul (smooth_ok d (sq_pos_of_pos ht)))
      (h₃.mul (gap_ok d (sq_pos_of_pos ht))) h₁ h₂
    have hd : (fun ξ => delta ν j s 1 n ξ * smooth ((s^β)^2) ξ +
        delta ν j s 1 n ξ * (1-smooth ((s^β)^2) ξ)) = delta ν j s 1 n :=
      funext fun ξ => by ring
    rw [hd] at h₄
    rw [cutoff,min_eq_right (Real.rpow_le_one hs.le hs' hβ.le)]
    refine weaker h₄ ?_
    have hA := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (2:ℝ)^n * factor * s^β)
    have hB := le_mul_of_one_le_right (mul_nonneg ht.le hc) (by linarith [norm_nonneg U] : 1 ≤ 1+‖U‖)
    unfold fullC
    linarith only [hA,hB,show 0 ≤ (2:ℝ)^n*s^β*(1+‖U‖) by positivity]
  · obtain ⟨W,hW,hw⟩ := delta_operator ν j n 1 hq1 hs
    rw [cutoff,min_eq_left (Real.one_le_rpow hs' hβ.le),one_mul]
    refine weaker (op_test hq1 (by positivity) (delta_le ν j n 1 hs) hw hW) ?_
    exact le_trans (show (2:ℝ)^n ≤ fullC n b θ L by
      unfold fullC; linarith [show 0 ≤ (2:ℝ)^n*factor*L by positivity])
      (le_mul_of_one_le_right (fullC_pos n hb θ hl).le (by linarith [norm_nonneg U]))

def UniformFirst : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L : ℝ, 1 ≤ L ∧ ∀ (d : ℕ) (b : ℝ) (ν : Measure (Point d)),
    Symmetric a b ν → ∀ (j : ℕ) (ξ : Point d), ‖firstOrder ν j ξ‖ ≤ L

theorem muller_of_inputs (h : LinearInputs) (hL : UniformFirst) :
    Unconditional.Reduction.Muller := by
  intro a b r q α ha hb hr hrq hq hα hα'
  obtain ⟨L,hl,hL'⟩ := hL a ha
  obtain ⟨β,hab,hb'⟩ := exists_between hα'
  obtain ⟨θ,hθ,hθ',he⟩ := parameters hr hrq hq
  obtain ⟨n,hn⟩ := order hb' hθ'
  have hc := fullC_pos (n+1) hb θ hl
  have ht : 0 ≤ theoremCost α β n := mul_nonneg (inv_pos.mpr (normal_pos hα hα' n)).le
    (integral_nonneg (fun _ => abs_nonneg _))
  refine ⟨theoremCost α β n * fullC (n+1) b θ L + 1,by positivity,?_⟩
  intro d _ ν hsym j U hu
  have hd (s : ℝ) := full (s:=s) h hr hrq hq hθ hθ' he ha hb hsym (hα.trans hab) (Nat.succ_pos n) hn hu hl
    (hL' d b ν hsym j)
  refine weaker (from_delta hsym hα hab hb' (hr.trans hrq) (fun s hs => hd s hs)) ?_
  linarith [norm_nonneg U]

end PilotLean.A.Low
end
