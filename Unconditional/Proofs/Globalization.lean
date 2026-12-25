module

public import Unconditional.Proofs.WindowBootstrap

@[expose] public section

/-! Truncation, the passage to all radii and the global estimate. -/

noncomputable section
namespace PilotLean.D.Global
open PilotLean.Phase
open MeasureTheory Filter Unconditional Unconditional.Reduction Set
open scoped ENNReal Pointwise Topology
variable {d : ℕ} {p : ℝ} {μ : Measure (Point d)}

namespace ToMaximal
variable {K : Set (Point d)} {φ : Point d → ℂ}
theorem continuousAt_indicator_dilate_ae (hK : IsCompact K) (hC : Convex ℝ K) (g : Point d → ℂ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y ∂volume, ContinuousAt (fun r : ℝ => (r • K).indicator g y) t := by
  have hn : ∀ᵐ y ∂volume, y ∉ frontier K := by
    simpa [ae_iff] using hC.addHaar_frontier volume
  filter_upwards [(volume.quasiMeasurePreserving_smul (inv_ne_zero ht.ne')).ae hn] with y hy
  have hc : ContinuousAt (fun r : ℝ => r⁻¹ • y) t :=
    (continuousAt_id.inv₀ ht.ne').smul continuousAt_const
  by_cases hm : t⁻¹ • y ∈ K
  · have hi : t⁻¹ • y ∈ interior K :=
      by_contra fun h => hy ⟨subset_closure hm, h⟩
    refine (continuousAt_const (y := g y)).congr ?_
    filter_upwards [lt_mem_nhds ht, hc (mem_interior_iff_mem_nhds.mp hi)] with r hr hmem
    exact (Set.indicator_of_mem ((mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mpr hmem) g).symm
  · have hi : Kᶜ ∈ 𝓝 (t⁻¹ • y) :=
      hK.isClosed.isOpen_compl.mem_nhds hm
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [lt_mem_nhds ht, hc hi] with r hr hmem
    exact (Set.indicator_of_notMem
      (mt (mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mp hmem) g).symm

/-- Continuity of the integral on dilates, without a regularity requirement
on the integrand beyond local integrability. -/
theorem continuousAt_integral_dilate (hK : IsCompact K) (hC : Convex ℝ K) {g : Point d → ℂ} (hg : LocallyIntegrable g volume)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun r : ℝ => ∫ y in r • K, g y) t := by
  let K' := Icc (0 : ℝ) (t + 1) • K
  have hK' : IsCompact K' := isCompact_Icc.smul_set hK
  have hbound : Integrable (K'.indicator fun y => ‖g y‖) volume :=
    (integrable_indicator_iff hK'.measurableSet).mpr (hg.integrableOn_isCompact hK').norm
  have hci : ContinuousAt
      (fun r : ℝ => ∫ y, (r • K).indicator g y) t := by
    apply continuousAt_of_dominated _ _ hbound (continuousAt_indicator_dilate_ae hK hC g ht)
    · exact Eventually.of_forall fun r =>
        hg.aestronglyMeasurable.indicator (hK.smul r).measurableSet
    · filter_upwards [Icc_mem_nhds ht (show t < t + 1 by linarith)] with r hr
      filter_upwards with y
      by_cases hy : y ∈ r • K
      · have hy' : y ∈ K' := by
          obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp hy
          exact ⟨r, hr, z, hz, rfl⟩
        simp [hy, hy']
      · rw [indicator_of_notMem hy, norm_zero]
        exact indicator_nonneg (fun _ _ => norm_nonneg _) y
  exact hci.congr (Eventually.of_forall fun r =>
    integral_indicator (hK.smul r).measurableSet)

theorem continuous_radius (hK : IsCompact K) (hC : Convex ℝ K) (hp : 1 < p)
    (hf : MemLp φ (ENNReal.ofReal p) volume) (x : Point d) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => avg (volume.restrict K) φ s x) t := by
  have hg : LocallyIntegrable (fun y => φ (x - y)) volume :=
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).locallyIntegrable
      (ENNReal.one_le_ofReal.mpr hp.le)
  have hc : ContinuousAt (fun s : ℝ => (s ^ Module.finrank ℝ (Point d))⁻¹) t :=
    (continuousAt_id.pow _).inv₀ (pow_ne_zero _ ht.ne')
  apply (hc.smul (continuousAt_integral_dilate hK hC hg ht)).congr
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (volume.setIntegral_comp_smul_of_pos (fun y => φ (x-y)) K hs).symm

theorem maximal_eq (hK : IsCompact K) (hC : Convex ℝ K) (hp : 1 < p)
    (hf : MemLp φ (ENNReal.ofReal p) volume) (x : Point d) :
    maximal (volume.restrict K) φ x =
      ⨆ q : ℚ, ⨆ (_ : 0 < (q : ℝ)), ‖avg (volume.restrict K) φ q x‖ₑ :=
  maximal_eq_iSup_rat fun _ ht => continuous_radius hK hC hp hf x ht

theorem rational_split (q : ℚ) (hq : 0 < (q:ℝ)) :
    ∃ (k : ℤ) (t : ℚ), (t:ℝ) ∈ Icc (1:ℝ) 2 ∧ r k * (t:ℝ) = (q:ℝ) := by
  obtain ⟨k,hk,hk'⟩ := exists_mem_Ico_zpow hq (by norm_num : (1:ℝ) < 2)
  rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)] at hk'
  have hr : 0 < (2:ℝ)^k := by positivity
  refine ⟨k,q/(2:ℚ)^k,?_⟩
  rw [Rat.cast_div,Rat.cast_zpow,Rat.cast_ofNat,r]
  exact ⟨⟨(one_le_div hr).mpr hk,(div_le_iff₀ hr).mpr (by linarith)⟩,
    mul_div_cancel₀ _ hr.ne'⟩

def trunc (n : ℕ) (φ : Point d → ℂ) : Fn d :=
  (Metric.closedBall (0 : Point d) n).indicator (fun x => min ‖φ x‖ (n:ℝ))

theorem trunc_bound (n : ℕ) (φ : Point d → ℂ) (x : Point d) :
    0 ≤ trunc n φ x ∧ trunc n φ x ≤ ‖φ x‖ ∧ trunc n φ x ≤ n := by
  by_cases hx : x ∈ Metric.closedBall (0 : Point d) n
  · rw [trunc,indicator_of_mem hx]
    exact ⟨by positivity,min_le_left _ _,min_le_right _ _⟩
  · rw [trunc,indicator_of_notMem hx]
    exact ⟨le_rfl,norm_nonneg _,by positivity⟩

theorem trunc_nice (n : ℕ) (hm : Measurable φ) :
    Nice (trunc n φ) ∧ 0 ≤ trunc n φ := by
  have hc := isCompact_closedBall (0 : Point d) (n : ℝ)
  have ht : Measurable (trunc n φ) := (hm.norm.min (measurable_const (a:=(n:ℝ)))).indicator hc.measurableSet
  refine ⟨⟨ht,?_,n,fun x => by
    rw [abs_of_nonneg (trunc_bound n φ x).1]; exact (trunc_bound n φ x).2.2⟩,
    fun x => (trunc_bound n φ x).1⟩
  rw [trunc,integrable_indicator_iff hc.measurableSet]
  have hi : IntegrableOn (fun _ => (n:ℝ)) (Metric.closedBall (0:Point d) (n:ℝ)) volume :=
    integrableOn_const hc.measure_lt_top.ne
  refine hi.mono' (hm.norm.min (measurable_const (a:=(n:ℝ)))).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact min_le_right _ _

theorem trunc_lim (φ : Point d → ℂ) (x : Point d) :
    Tendsto (fun n => trunc n φ x) atTop (𝓝 ‖φ x‖) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖φ x‖),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x 0))] with n hn hn'
  rw [trunc,indicator_of_mem (Metric.mem_closedBall.mpr hn'),min_eq_left hn]

theorem av_lim (hK : IsCompact K) (hp : 1 < p) (hf : MemLp φ (ENNReal.ofReal p) volume)
    (hm : Measurable φ) (x : Point d) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => av (volume.restrict K) t (trunc n φ) x) atTop
      (𝓝 ((t ^ Module.finrank ℝ (Point d))⁻¹ *
        ∫ y in t • K, ‖φ (x-y)‖)) := by
  have he (n : ℕ) : av (volume.restrict K) t (trunc n φ) x =
      (t ^ Module.finrank ℝ (Point d))⁻¹ * ∫ y in t • K, trunc n φ (x-y) :=
    volume.setIntegral_comp_smul_of_pos (fun y => trunc n φ (x-y)) K ht
  simp_rw [he]
  refine tendsto_const_nhds.mul ?_
  have hi := (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).locallyIntegrable
      (ENNReal.one_le_ofReal.mpr hp.le)
  refine tendsto_integral_of_dominated_convergence (fun y => ‖φ (x-y)‖)
    (fun n => ((trunc_nice n hm).1.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (hi.integrableOn_isCompact (hK.smul t)).norm ?_ (ae_of_all _ fun _ => trunc_lim _ _)
  intro n
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (trunc_bound n φ (x-y)).1]
    exact (trunc_bound n φ (x-y)).2.1

abbrev J := ℕ × Finset ℤ × Finset ℚ

theorem truncations (hp : 1 < p) {C : ℝ} (hc : 0 < C)
    (h : ∀ (I : Finset ℤ) (T : Finset ℚ), (∀ t ∈ T, (t:ℝ) ∈ Set.Icc (1:ℝ) 2) →
      ∀ f : Fn d, Nice f → 0 ≤ f → ∃ g : Fn d, Nice g ∧ 0 ≤ g ∧ N p g ≤ C * N p f ∧
        ∀ k ∈ I, ∀ t ∈ T, ∀ x, |av μ (r k * (t:ℝ)) f x| ≤ g x)
    (hm : Measurable φ) (j : J) :
    ∃ g : Fn d, Measurable g ∧ eLpNorm g (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal p) volume ∧
      ∀ k ∈ j.2.1, ∀ t ∈ j.2.2, (t:ℝ) ∈ Icc (1:ℝ) 2 →
        ∀ x, |av μ (r k * (t:ℝ)) (trunc j.1 φ) x| ≤ g x := by
  classical
  obtain ⟨hn,hn'⟩ := trunc_nice j.1 hm
  obtain ⟨g,hg,_,hg',hdom⟩ := h j.2.1 (j.2.2.filter fun t => (t:ℝ) ∈ Icc (1:ℝ) 2)
    (fun _ ht => (Finset.mem_filter.mp ht).2) _ hn hn'
  refine ⟨g,hg.meas,?_,fun k hk t ht ht' => hdom k hk t (Finset.mem_filter.mpr ⟨ht,ht'⟩)⟩
  have h' := ENNReal.ofReal_le_ofReal hg'
  rw [ENNReal.ofReal_mul hc.le,N,N, ENNReal.ofReal_toReal (hg.mem hp.le).eLpNorm_lt_top.ne,
    ENNReal.ofReal_toReal (hn.mem hp.le).eLpNorm_lt_top.ne] at h'
  refine h'.trans (mul_le_mul_of_nonneg_left (eLpNorm_mono hn.meas.aestronglyMeasurable ?_) bot_le)
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (trunc_bound j.1 φ x).1]
  exact (trunc_bound j.1 φ x).2.1

theorem fst_top : Tendsto (fun j : J => j.1) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro n
  exact (eventually_ge_atTop ((n,∅,∅) : J)).mono fun _ h => h.1

theorem limit_dom (hK : IsCompact K) (hp : 1 < p) (hf : MemLp φ (ENNReal.ofReal p) volume)
    (hm : Measurable φ) (G : J → Fn d)
    (hdom : ∀ j : J, ∀ k ∈ j.2.1, ∀ t ∈ j.2.2, (t:ℝ) ∈ Icc (1:ℝ) 2 →
        ∀ x, |av (volume.restrict K) (r k * (t:ℝ)) (trunc j.1 φ) x| ≤ G j x)
    (x : Point d) (q : ℚ) (hq : 0 < (q:ℝ)) :
    ‖avg (volume.restrict K) φ q x‖ₑ ^ p ≤
      liminf (fun j : J => ‖G j x‖ₑ ^ p) atTop := by
  let L : ℝ := ((q:ℝ) ^ Module.finrank ℝ (Point d))⁻¹ * ∫ y in (q:ℝ) • K, ‖φ (x-y)‖
  have he : ‖avg (volume.restrict K) φ q x‖ₑ ≤ ENNReal.ofReal L := by
    rw [← ofReal_norm,avg,volume.setIntegral_comp_smul_of_pos (fun y => φ (x-y)) K hq,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (by positivity))
  let v (j : J) := av (volume.restrict K) q (trunc j.1 φ) x
  have hl : Tendsto v atTop (𝓝 L) := (av_lim hK hp hf hm x hq).comp fst_top
  have hp0 := zero_lt_one.trans hp
  have hv : Tendsto (fun j => (ENNReal.ofReal (v j)) ^ p) atTop (𝓝 ((ENNReal.ofReal L)^p)) :=
    ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (ENNReal.tendsto_ofReal hl)
  refine (ENNReal.rpow_le_rpow he hp0.le).trans ?_
  rw [← hv.liminf_eq]
  refine liminf_le_liminf ?_
  obtain ⟨k,t,ht,hkt⟩ := rational_split q hq
  filter_upwards [eventually_ge_atTop ((0,{k},{t}) : J)] with j hj
  have h := hdom j k (hj.2.1 (Finset.mem_singleton_self _)) t (hj.2.2 (Finset.mem_singleton_self _)) ht x
  rw [hkt] at h
  refine ENNReal.rpow_le_rpow ?_ hp0.le
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h.trans (le_abs_self _)))

theorem sup_power {ι : Sort*} (hp0 : 0 < p) (u : ι → ℝ≥0∞) : (⨆ i, u i)^p = ⨆ i, (u i)^p :=
  (ENNReal.orderIsoRpow p hp0).map_iSup u

theorem fatou (hK : IsCompact K) (hC : Convex ℝ K) (hp : 1 < p)
    (hf : MemLp φ (ENNReal.ofReal p) volume) (hm : Measurable φ)
    (G : J → Fn d) (hG : ∀ j, Measurable (G j)) {B : ℝ≥0∞}
    (hB : ∀ j, eLpNorm (G j) (ENNReal.ofReal p) volume ≤ B)
    (hdom : ∀ j : J, ∀ k ∈ j.2.1, ∀ t ∈ j.2.2, (t:ℝ) ∈ Icc (1:ℝ) 2 →
        ∀ x, |av (volume.restrict K) (r k * (t:ℝ)) (trunc j.1 φ) x| ≤ G j x) :
    AEStronglyMeasurable (maximal (volume.restrict K) φ) volume ∧
      eLpNorm (maximal (volume.restrict K) φ) (ENNReal.ofReal p) volume ≤ B := by
  have hp0 := zero_lt_one.trans hp
  have hm' : Measurable (maximal (volume.restrict K) φ) :=
    measurable_maximal_of_rat (fun x _ ht => continuous_radius hK hC hp hf x ht)
      (fun q _ => measurable_avg hm q)
  refine ⟨hm'.aestronglyMeasurable,?_⟩
  have hpow (j : J) : AEMeasurable (fun x => ‖G j x‖ₑ ^ p) volume :=
    (hG j).aestronglyMeasurable.eNorm.pow_const _
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [norm_pow_eq hp0 hm'.aestronglyMeasurable]
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hpow).trans
    (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_))))
  · refine lintegral_mono fun x => ?_
    change (maximal (volume.restrict K) φ x) ^ p ≤ _
    rw [maximal_eq hK hC hp hf]
    rw [sup_power hp0]
    refine iSup_le fun q => ?_
    rw [sup_power hp0]
    exact iSup_le fun hq => limit_dom hK hp hf hm G hdom x q hq
  · intro j
    rw [← norm_pow_eq hp0 (hG j).aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (hB j) hp0.le

theorem maximal_congr {ψ : Point d → ℂ} (h : φ =ᵐ[volume] ψ) :
    maximal (volume.restrict K) φ = maximal (volume.restrict K) ψ := by
  funext x
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  have h' := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp h
  rw [avg,avg,volume.setIntegral_comp_smul_of_pos (fun y => φ (x-y)) K ht,
    volume.setIntegral_comp_smul_of_pos (fun y => ψ (x-y)) K ht,
    integral_congr_ae (ae_restrict_of_ae h' :
      (fun y => φ (x-y)) =ᵐ[volume.restrict (t • K)] (fun y => ψ (x-y)))]

end ToMaximal

theorem finish {d : ℕ} {a b p C : ℝ} {μ : Measure (Point d)} (hs : Symmetric a b μ) (hp : 1 < p)
    (hc : 0 < C) (h : ∀ (I : Finset ℤ) (T : Finset ℚ), (∀ t ∈ T, (t:ℝ) ∈ Set.Icc (1:ℝ) 2) →
      ∀ f : Fn d, Nice f → 0 ≤ f → ∃ g : Fn d, Nice g ∧ 0 ≤ g ∧ N p g ≤ C * N p f ∧
        ∀ k ∈ I, ∀ t ∈ T, ∀ x, |av μ (r k * (t:ℝ)) f x| ≤ g x) :
    StrongBound p C μ := by
  obtain ⟨K,hK,hC,_,_,_,rfl,_⟩ := hs
  intro φ hf
  let ψ := hf.aestronglyMeasurable.mk φ
  have hψ : Measurable ψ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : φ =ᵐ[volume] ψ := hf.aestronglyMeasurable.ae_eq_mk
  rw [ToMaximal.maximal_congr he, eLpNorm_congr_ae he]
  choose G hG hB hdom using ToMaximal.truncations hp hc h hψ
  exact ToMaximal.fatou hK hC hp (hf.ae_eq he) hψ G hG hB hdom

theorem rates {θ : ℝ} (ht : θ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (l : Bool),
      let s := if l then (2:ℝ)^n else ((2:ℝ)^n)⁻¹
      0 < s ∧ factor l s ≤ 1 ∧ (factor l s)^((1-θ)/2) ≤ (ρ^3)^n := by
  let a := (Real.sqrt 2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := inv_lt_one_of_one_lt₀ (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2))
  let β := (1-θ)/2
  have hb : 0 < β := by unfold β; linarith
  refine ⟨a^(β/3),by positivity, Real.rpow_lt_one ha.le ha' (by positivity), ?_⟩
  intro n l s
  have he : factor l s = a^n := by
    have he : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
    cases l <;> simp [factor,s,a,Real.sqrt_inv,he,inv_pow]
  rw [he]
  refine ⟨by unfold s; split <;> positivity, pow_le_one₀ ha.le ha'.le, ?_⟩
  rw [← Real.rpow_mul_natCast ha.le, show β/3 * (↑(3:ℕ) : ℝ) = β by norm_num,
    Real.rpow_pow_comm ha.le]

theorem params {u p : ℝ} (hu : 1 < u) (hp : u < p) (hp' : p < 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 1/p = (1-θ)/2 + θ/u := by
  have hu₀ : 0 < u := by linarith
  have hp₀ : 0 < p := by linarith
  have hu₂ : 0 < 2-u := by linarith
  have hd := mul_pos hp₀ hu₂
  refine ⟨u*(2-p)/(p*(2-u)), div_pos (mul_pos hu₀ (sub_pos.mpr hp')) hd,?_,?_⟩
  · rw [div_lt_iff₀ hd]
    linarith
  · field_simp
    ring

theorem global_of_interpolation (hi : FiniteRieszThorin) : LocalToGlobal := by
  intro a b u p A ha hb hu hup hp₂ hA
  have hp := hu.trans hup
  obtain ⟨θ,hθ,hθ',he⟩ := params hu hup hp₂
  obtain ⟨ρ,hr,hr',hh⟩ := rates hθ'
  let L := max 2 (Real.sqrt (32*Real.pi) / a)
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let B := (2 * (L+1+4*Real.pi*b)) ^ (1-θ) * ((A+1)*2) ^ θ
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C,hC,H⟩ := bootstrap hp hp₂.le hB hr hr'
  refine ⟨C,hC,?_⟩
  intro d _ ν hs hw
  have hν := PilotLean.A.Fraction.prob hs
  have hrad : Radial ν L := radial PilotLean.A.solved ha hs
  have hv : GeoWin ν p B ρ := by
    intro n l
    obtain ⟨hs',hle,hd⟩ := hh n l
    have hu' := both hi ha hs hrad hu hup hp₂ hθ hθ' he hA hw l hs' hle
    intro T ht f hf
    obtain ⟨g,hn,hg⟩ := hu' T ht f hf
    refine ⟨g,hn.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le),hg⟩
    rw [← pow_mul,mul_comm (n:ℕ),pow_mul]
    exact mul_le_mul_of_nonneg_left hd hB.le
  exact finish hs hp hC (H d ν hν hv)

theorem globalize : Unconditional.Reduction.LocalToGlobal :=
  global_of_interpolation PilotLean.B.solved

end PilotLean.D.Global
end
