module

public import Unconditional.Proofs.BrunnMinkowski

@[expose] public section

/-!
# The pointwise Prékopa–Leindler inequality

Apply multiplicative Brunn–Minkowski in dimensions d + n to sets whose
vertical sections are cubes with side length (1 + log f(x) / n)₊.
The section is empty at a zero of f. We use completed Lebesgue
measurability and require no pointwise regularity of the functions.
-/
noncomputable section
namespace PaperCheck.PL
open MeasureTheory Set Real Unconditional Unconditional.CoordReduction Filter Topology
open scoped ENNReal

variable {d n : ℕ} {a b : ℝ}

private theorem compact_product {A B C : Set (Point d × Point n)} (hA : IsCompact A)
    (hB : IsCompact B) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (h : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    (volume.prod volume) A ^ a * (volume.prod volume) B ^ b ≤ (volume.prod volume) C := by
  let e : Fin d ⊕ Fin n ≃ Fin (d+n) := finSumFinEquiv
  have hc : Continuous (join e) := by
    apply continuous_pi
    intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i =>
      simp only [join_left]
      exact (continuous_apply i).comp continuous_fst
    | inr i =>
      simp only [join_right]
      exact (continuous_apply i).comp continuous_snd
  have he (S : Set (Point d × Point n)) :
      (volume.prod volume) S = volume (join e '' S) := by
    simpa only [(join e).injective.preimage_image] using
      (join_preserving e).measure_preimage_emb (join e).measurableEmbedding (join e '' S)
  rw [he A, he B, he C]
  refine (PilotLean.A.solved.compact _ _ (hA.image hc) (hB.image hc) a b ha hb hab).trans
    (measure_mono ?_)
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  refine ⟨_,h x hx y hy,?_⟩
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i <;> simp [join_left, join_right]

private theorem sup_pow {ι : Sort*} (ha : 0 < a) (f : ι → ℝ≥0∞) :
    (⨆ i, f i) ^ a = ⨆ i, (f i) ^ a := (ENNReal.orderIsoRpow a ha).map_iSup f

private theorem inner_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.InnerRegular] {S : Set X} (hs : NullMeasurableSet S μ)
    (ha : 0 < a) (u v : ℝ≥0∞)
    (h : ∀ K ⊆ S, IsCompact K → μ K ^ a * u ≤ v) : μ S ^ a * u ≤ v := by
  obtain ⟨T,ht,hm,he⟩ := hs.exists_measurable_subset_ae_eq
  rw [← measure_congr he, hm.measure_eq_iSup_isCompact μ]
  simp only [sup_pow ha, ENNReal.iSup_mul, iSup_le_iff]
  exact fun K hk hc => h K (hk.trans ht) hc

theorem product_bound {A B C : Set (Point d × Point n)}
    (hA : NullMeasurableSet A (volume.prod volume))
    (hB : NullMeasurableSet B (volume.prod volume))
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (h : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    (volume.prod volume) A ^ a * (volume.prod volume) B ^ b ≤ (volume.prod volume) C := by
  apply inner_bound hA ha
  intro K hk hK
  rw [mul_comm]
  apply inner_bound hB hb
  intro L hl hL
  rw [mul_comm]
  exact compact_product hK hL ha hb hab fun x hx y hy => h x (hk hx) y (hl hy)

def side (n : ℕ) (u : ℝ) : ℝ :=
  if 0 < u then 1 + log u / (↑(n+1 : ℕ) : ℝ) else -1

def liftSet (n : ℕ) (f : Point d → ℝ) : Set (Point d × Point (n+1)) :=
  {z | z.2 ∈ Icc 0 (fun _ => side n (f z.1))}

theorem side_meas (n : ℕ) : Measurable (side n) := by
  unfold side
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.add (Real.measurable_log.div_const _)) measurable_const

theorem lift_meas (n : ℕ) {f : Point d → ℝ} (hf : AEMeasurable f volume) :
    NullMeasurableSet (liftSet n f) (volume.prod volume) := by
  have he : liftSet n f = ⋂ i : Fin (n+1),
      {z : Point d × Point (n+1) | 0 ≤ z.2 i} ∩ {z | z.2 i ≤ side n (f z.1)} := by
    ext z
    simp only [liftSet, mem_ofPred, mem_Icc, mem_iInter, mem_inter_iff, Pi.le_def,
      Pi.zero_apply, forall_and]
  rw [he]
  apply NullMeasurableSet.iInter
  intro i
  have hm : Measurable (fun z : Point d × Point (n+1) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_le measurable_const hm).nullMeasurableSet.inter
    (nullMeasurableSet_le hm.aemeasurable ((side_meas n).comp_aemeasurable
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)))

theorem lift_volume (n : ℕ) {f : Point d → ℝ} (hf : AEMeasurable f volume) :
    (volume.prod volume) (liftSet n f) =
      ∫⁻ x, (ENNReal.ofReal (side n (f x))) ^ (n+1) := by
  rw [Measure.prod_apply₀ (lift_meas n hf)]
  apply lintegral_congr
  intro x
  change volume (Icc (0 : Point (n+1)) (fun _ => side n (f x))) = _
  simp [Real.volume_Icc_pi]

theorem side_le (n : ℕ) (u : ℝ) :
    (ENNReal.ofReal (side n u)) ^ (n+1) ≤ ENNReal.ofReal u := by
  by_cases hs : 0 ≤ side n u
  · have hu : 0 < u := by
      by_contra hn
      norm_num [side,hn] at hs
    rw [← ENNReal.ofReal_pow hs]
    rw [side,ite_eq_left hu] at hs ⊢
    have hn : (0 : ℝ) < ↑(n+1 : ℕ) := by positivity
    have hi : -(↑(n+1 : ℕ) : ℝ) ≤ log u := by
      have hh := (le_div_iff₀ hn).mp (show -1 ≤ log u / ↑(n+1 : ℕ) by linarith)
      linarith
    exact ENNReal.ofReal_le_ofReal ((Real.one_add_div_pow_le_exp hi).trans_eq (Real.exp_log hu))
  · simp [ENNReal.ofReal_of_nonpos (not_le.mp hs).le]

theorem side_limit (u : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (side n u) ^ (n+1)) atTop (𝓝 (ENNReal.ofReal u)) := by
  by_cases hu : 0 < u
  · have h := ENNReal.tendsto_ofReal
      ((Real.tendsto_one_add_div_pow_exp (log u)).comp (tendsto_add_atTop_nat 1))
    rw [Real.exp_log hu] at h
    apply h.congr'
    have hN : Tendsto (fun n : ℕ => (↑(n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    filter_upwards [hN.eventually (eventually_ge_atTop (-log u))] with n hn
    have hc : (0 : ℝ) < ↑(n+1 : ℕ) := by positivity
    have hpos : 0 ≤ 1 + log u / ↑(n+1 : ℕ) := by
      have hh : -1 ≤ log u / ↑(n+1 : ℕ) := (le_div_iff₀ hc).mpr (by linarith)
      linarith
    simp only [Function.comp_apply,side,ite_eq_left hu, ENNReal.ofReal_pow hpos]
  · simp [side,hu, ENNReal.ofReal_of_nonpos (not_lt.mp hu), ENNReal.ofReal_of_nonpos (by norm_num : (-1:ℝ) ≤ 0)]

theorem volume_limit {f : Point d → ℝ} (hf : AEMeasurable f volume) :
    Tendsto (fun n => (volume.prod volume) (liftSet n f)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x))) := by
  let F (n : ℕ) (x : Point d) := ENNReal.ofReal (side n (f x)) ^ (n+1)
  have hm (n : ℕ) : AEMeasurable (F n) volume :=
    (ENNReal.measurable_ofReal.comp_aemeasurable ((side_meas n).comp_aemeasurable hf)).pow_const _
  simp_rw [fun n => lift_volume n hf]
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine le_trans ?_ (lintegral_liminf_le' (u := atTop) hm)
    exact lintegral_mono fun x => (side_limit (f x)).liminf_eq.symm.le
  · exact limsup_le_of_le (h := Eventually.of_forall fun n => lintegral_mono fun x => side_le n (f x))

theorem lift_mix (n : ℕ) {f g h : Point d → ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (H : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    ∀ x ∈ liftSet n f, ∀ y ∈ liftSet n g, a • x + b • y ∈ liftSet n h := by
  rintro ⟨x,u⟩ ⟨hu,hu'⟩ ⟨y,v⟩ ⟨hv,hv'⟩
  have hf : 0 < f x := by
    by_contra hn
    have h₀ : (0 : ℝ) ≤ side n (f x) := (hu 0).trans (hu' 0)
    norm_num [side,hn] at h₀
  have hg : 0 < g y := by
    by_contra hn
    have h₀ : (0 : ℝ) ≤ side n (g y) := (hv 0).trans (hv' 0)
    norm_num [side,hn] at h₀
  have hpos := mul_pos (Real.rpow_pos_of_pos hf a) (Real.rpow_pos_of_pos hg b)
  have hlog := Real.log_le_log hpos (H x y)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hf, Real.log_rpow hg] at hlog
  refine ⟨fun i => add_nonneg (mul_nonneg ha.le (hu i)) (mul_nonneg hb.le (hv i)), ?_⟩
  intro i
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hu' i) ha.le)
    (mul_le_mul_of_nonneg_left (hv' i) hb.le)) ?_
  change a * side n (f x) + b * side n (g y) ≤ side n (h (a • x + b • y))
  simp only [side,ite_eq_left hf,ite_eq_left hg,ite_eq_left (hpos.trans_le (H x y))]
  rw [mul_add,mul_add,mul_one,mul_one,← mul_div_assoc,← mul_div_assoc,
      add_add_add_comm,hab,← add_div]
  exact add_le_add_right (div_le_div_of_nonneg_right hlog (by positivity)) _

/-- The extension to possibly infinite integrals with the pointwise hypothesis.
The convention 0 · ∞ = 0 is built into the extended nonnegative reals. -/
theorem extended {f g h : Point d → ℝ} (hf : AEMeasurable f volume)
    (hg : AEMeasurable g volume) (hh : AEMeasurable h volume)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (H : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ a * (∫⁻ x, ENNReal.ofReal (g x)) ^ b ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  by_cases hf₀ : (∫⁻ x, ENNReal.ofReal (f x)) ^ a = 0
  · rw [hf₀,zero_mul]; exact bot_le
  by_cases hg₀ : (∫⁻ x, ENNReal.ofReal (g x)) ^ b = 0
  · rw [hg₀,mul_zero]; exact bot_le
  have Hf := (ENNReal.continuous_rpow_const (y := a)).continuousAt.tendsto.comp (volume_limit hf)
  have Hg := (ENNReal.continuous_rpow_const (y := b)).continuousAt.tendsto.comp (volume_limit hg)
  exact le_of_tendsto_of_tendsto'
    (ENNReal.Tendsto.mul Hf (.inl hf₀) Hg (.inl hg₀)) (volume_limit hh)
    (fun n => product_bound (lift_meas n hf) (lift_meas n hg) ha hb hab
      (lift_mix n ha hb hab H))

end PaperCheck.PL

namespace PaperCheck
open MeasureTheory Unconditional
open scoped ENNReal

/-- Prékopa–Leindler for integrable nonnegative functions, with a pointwise
hypothesis for all x,y. -/
theorem prekopaLeindler {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    {f g h : Point d → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hh : Integrable h volume) (f₀ : ∀ x, 0 ≤ f x) (g₀ : ∀ x, 0 ≤ g x)
    (h₀ : ∀ x, 0 ≤ h x)
    (H : ∀ x y, f x ^ (1-θ) * g y ^ θ ≤ h ((1-θ) • x + θ • y)) :
    (∫ x, f x) ^ (1-θ) * (∫ y, g y) ^ θ ≤ ∫ z, h z := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h₀)).mp
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg f₀) _),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg f₀) (sub_nonneg.mpr hθ'.le),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg g₀) hθ.le,
    ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ f₀),
    ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ g₀),
    ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ h₀)]
  exact PL.extended hf.aemeasurable hg.aemeasurable hh.aemeasurable
    (sub_pos.mpr hθ') hθ (sub_add_cancel _ _) H

end PaperCheck
end

