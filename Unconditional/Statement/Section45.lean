module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Unconditional.Proofs.MainResults

@[expose] public section

/-! Standalone versions of the intermediate assertions in §§4–5.
The density argument for the long sections is independent of the maximal theorem. -/
noncomputable section
namespace Paper45
open Unconditional Unconditional.DoubleSum MeasureTheory Filter Finset
open scoped ENNReal Topology FourierTransform

/-- Lemma 4.1, including small R and step zero. -/
theorem lemma41 (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Index) (R u : ℝ), 0 < R → 0 ≤ u → N * u ≤ 1 →
      ∃ T : HilbertOp i, HasSymbol T (firstSymbol i.G N R u) ∧ ‖T‖ ≤ C * R * u ^ N := by
  obtain ⟨c,hc,hd⟩ := PilotLean.Check.fourier
  have hn : 0 < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  refine ⟨1 * (N.factorial : ℝ) * (Real.pi / c) ^ N, by positivity, ?_⟩
  intro i R u hR hu hNu
  have hex : ∃ T : HilbertOp i, HasSymbol T (firstSymbol i.G N R u) := by
    rcases hu.eq_or_lt with he|hu
    · subst u
      refine ⟨0, ?_⟩
      intro f
      refine ⟨0, continuous_const, integrable_zero _ _ _, Lp.coeFn_zero _ _ _, ⟨0, by simp⟩, ?_⟩
      cases N with
      | zero => omega
      | succ n =>
        filter_upwards with ξ
        simp [firstSymbol,dif_succ,Real.fourier_eq']
    obtain ⟨_,_,H⟩ := smoothed_estimate
      PilotLean.Check.linearInputs 2 (by norm_num)
    have H' (v : ℝ) : ∃ T : HilbertOp i, 0 ≤ v → v ≤ 1 →
        HasSymbol T (smoothedSymbol i R v) := by
      by_cases hv : 0 ≤ v ∧ v ≤ 1
      · obtain ⟨T,_,ht⟩ := H i 2 (by norm_num) R v hR hv.1 hv.2
        exact ⟨T,fun _ _ => ht⟩
      · exact ⟨0, fun h₁ h₂ => False.elim (hv ⟨h₁,h₂⟩)⟩
    choose T hT using H'
    exact ⟨_,finite_differences (i := i) hu hNu T hT⟩
  obtain ⟨T,hT⟩ := hex
  refine ⟨T,hT,first_operator_norm i.G N hR hu hNu zero_le_one hc
    (fun ξ => by simpa only [one_mul] using hd i.d i.hd i.G i.iso ξ) T ?_⟩
  intro f
  obtain ⟨g,hg,hi,he,_,hF⟩ := hT f
  exact ⟨g,hg,hi,he,hF⟩

/-- Lemma 4.2 for all q > 1. -/
theorem lemma42 (q : ℝ) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (R : ℝ), 0 < R →
      ∃ T : MultiplierOp d (lpIndex q), ‖T‖ ≤ C * R ∧ HasSymbol T (radial d R) := by
  obtain ⟨C,hC,H⟩ := radial_estimate PilotLean.D.Heat.cowling q hq
  exact ⟨C,hC,fun d => H d _ (lpIndex_eq hq.le)⟩

theorem theorem43 : FirstTheorem := PilotLean.Check.first
theorem theorem51 : BoundarySquare (fun q => 1 < q) := PilotLean.Check.full

private theorem estimates : DoubleSumInputs :=
  double_sum_inputs PilotLean.C.Bourgain.bourgain PilotLean.B.General.diagonal

/-- Lemma 5.2 with a uniform constant for all projections. -/
theorem lemma52 : ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (K : Body (n+1)) (k : Fin (n+1)),
    Isotropic K → ∀ h β : ℝ, 0 < h → h ≤ 1 → 0 ≤ β → β < 1 →
    volume.real {z ∈ K.base k | K.radius k z < h} ≤ 2 * D^2 * h ∧
    volume.real {x ∈ K.carrier | K.halfLength k x < h} ≤ 4 * D^2 * h^2 ∧
    IntegrableOn (fun z => min (K.radius k z) 1 ^ (-β)) (K.base k) ∧
    (∫ z in K.base k, min (K.radius k z) 1 ^ (-β)) ≤ D + 4 * D^2 * (β / (1 - β)) ∧
    IntegrableOn (fun z => (min (K.radius k z) 1)⁻¹) {z ∈ K.base k | h ≤ K.radius k z} ∧
    (∫ z in {z ∈ K.base k | h ≤ K.radius k z}, (min (K.radius k z) 1)⁻¹) ≤
      D + 4 * D^2 * Real.log (1/h) := by
  obtain ⟨D,hD,h⟩ := PilotLean.Check.geometry.base.distribution
  exact ⟨D,hD,fun _ K k hk _ _ => K.uniform_radius_bounds k D h PilotLean.Check.geometry.bm hk⟩

theorem lemma54 : BourgainLemmaSeven := bourgain_subset PilotLean.C.Bourgain.bourgain

theorem corollary55_smoothing (q : ℝ) (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 < A ∧ OtherSmoothBound q A :=
  smoothing_vector_bound estimates q hq

theorem corollary55_heat (q : ℝ) (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 < A ∧ LongColumnBound q A := by
  obtain ⟨_,hD,h⟩ := PilotLean.Check.geometry.base.distribution
  exact long_vector_bound hD h PilotLean.Check.geometry.bm estimates q hq

/-- The common-input version, with all coordinate smoothings. -/
theorem lemma56 (q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (K : Body d), Isotropic K →
    ∀ (s : Finset (Fin d)) (R t h : ℝ),
    1 ≤ R → 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
    ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal q) volume →
      let V := squareFn s (otherSmooth s t (derivativeColumn K R (shortCoeff K h) f))
      AEStronglyMeasurable V volume ∧
      eLpNorm V (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * (R*h)) * eLpNorm f (ENNReal.ofReal q) volume := by
  obtain ⟨D,hD,h⟩ := PilotLean.Check.geometry.base.distribution
  obtain ⟨A,hA,hL⟩ := corollary55_smoothing q hq
  have hc := scoreConstant_pos
  refine ⟨A * (2 * D * scoreConstant), by positivity, ?_⟩
  intro d K hk s R t a hR ht ht' ha ha' f hf
  let g := derivativeColumn K R (shortCoeff K a) f
  have hRp := zero_lt_one.trans_le hR
  obtain ⟨_,hV⟩ := short_derivative_bound s K hD h PilotLean.Check.geometry.bm hk hq hRp ha ha' hf
  have hg (i : Fin d) (_ : i ∈ s) : MemLp (g i) (ENNReal.ofReal q) volume := by
    obtain ⟨T,hT⟩ := compatible_derivative K R i (shortCoeff K a)
      (shortCoeff_bound K i D h PilotLean.Check.geometry.bm hk ha ha').1 q (by linarith)
    rw [← lpIndex_eq (by linarith : 1 ≤ q)] at hf ⊢
    exact (Lp.memLp (T (hf.toLp f))).ae_eq (hT _ _ hf.coeFn_toLp)
  obtain ⟨hm,hn⟩ := hL _ s t ht ht' g hg
  refine ⟨hm,hn.trans ((mul_le_mul_of_nonneg_left hV bot_le).trans_eq ?_)⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le, ← mul_assoc]

section Density

variable {d n : ℕ} {p : ℝ} {f : Point d → ℂ} {g : ℕ → Point d → ℂ}

/-- Convolution with a finite measure, including the zero measure. -/
private theorem compatibleFinite {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {z : Ω → Point d} (hz : Measurable z) :
    Compatible (fun f x => ∫ y, f (x - z y) ∂μ) := by
  by_cases hm : μ = 0
  · subst μ
    intro q _
    refine ⟨0,fun _ _ _ => ?_⟩
    simp only [zero_apply, integral_zero_measure]
    exact Lp.coeFn_zero _ _ _
  let M := μ Set.univ
  have hn : M ≠ 0 := Measure.measure_univ_ne_zero.mpr hm
  have ht : M ≠ ∞ := measure_ne_top _ _
  let ν := M⁻¹ • μ
  have hν : IsProbabilityMeasure ν :=
    ⟨by rw [show ν = _ from rfl, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn ht]⟩
  have he (f : Point d → ℂ) (x : Point d) :
      (∫ y, f (x - z y) ∂μ) = ∫ y, (M.toReal : ℂ) * f (x - z y) ∂ν := by
    rw [integral_const_mul, show ν = _ from rfl, integral_smul_measure, ENNReal.toReal_inv,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (ENNReal.toReal_pos hn ht).ne', Complex.ofReal_one, one_mul]
  simp_rw [he]
  exact Compatible.weighted ν z _ hz (integrable_const _)

private theorem compatibleBoundary (K : Body (n+1)) (i : Fin (n+1)) (h : ℝ) :
    Compatible (K.longBoundary i h) := by
  let μ := (volume.restrict (K.base i)).restrict {z | h ≤ K.radius i z}
  let : IsFiniteMeasure (volume.restrict (K.base i)) :=
    isFiniteMeasure_restrict.mpr (K.base_compact i).measure_lt_top.ne
  have hm (r : Point n → ℝ) (hr : Measurable r) :
      Measurable (fun z => Fin.insertNth (α := fun _ => ℝ) i (r z) z) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Fin.insertNth_apply_same] using hr
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Fin.insertNth_apply_succAbove]
      exact measurable_pi_apply _
  exact (compatibleFinite μ (hm _ (K.radius_measurable i).neg)).sub
    (compatibleFinite μ (hm _ (K.radius_measurable i)))

private theorem regularSequence (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∃ g : ℕ → Point d → ℂ, (∀ j, regular (g j)) ∧ (∀ j, MemLp (g j) (ENNReal.ofReal p) volume) ∧
    (∑' j, eLpNorm (f - g j) (ENNReal.ofReal p) volume) ≠ ∞ := by
  choose v hv hu using fun j : ℕ =>
    hf.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top
      (ε := (2 : ℝ≥0∞)⁻¹ ^ j) (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)))
  refine ⟨fun j => v j,fun j => ⟨(v j).continuous, ‖v j‖,(v j).norm_coe_le_norm⟩,hu,?_⟩
  exact ne_of_lt ((tsum_le_tsum hv).trans_lt (by rw [ENNReal.tsum_geometric_two]; simp))

private theorem compatibleMem {U : ScalarMap d} (h : Compatible U) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) : MemLp (U f) (ENNReal.ofReal p) volume := by
  obtain ⟨T,hT⟩ := h p hp
  rw [← lpIndex_eq hp.le] at hf ⊢
  exact (Lp.memLp (T (hf.toLp f))).ae_eq (hT _ _ hf.coeFn_toLp)

private theorem compatibleErrors {U : ScalarMap d} (h : Compatible U) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) volume)
    (hs : (∑' j, eLpNorm (f - g j) (ENNReal.ofReal p) volume) ≠ ∞) :
    (∑' j, eLpNorm (U f - U (g j)) (ENNReal.ofReal p) volume) ≠ ∞ := by
  obtain ⟨T,hT⟩ := h p hp
  rw [← lpIndex_eq hp.le] at hf hg hs ⊢
  have hn (j) : eLpNorm (U f - U (g j)) (lpIndex p) volume ≤
      ENNReal.ofReal ‖T‖ * eLpNorm (f - g j) (lpIndex p) volume := by
    have he := (Lp.coeFn_sub (T (hf.toLp f)) (T ((hg j).toLp _))).trans
      ((hT _ _ hf.coeFn_toLp).sub (hT _ _ (hg j).coeFn_toLp))
    rw [← eLpNorm_congr_ae he, ← Lp.eNorm_def, ← map_sub, ← MemLp.toLp_sub,
      ← Lp.eNorm_toLp (hf.sub (hg j)), ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (T.le_opNorm _)
  exact ne_of_lt ((tsum_le_tsum hn).trans_lt (by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.lt_top))

/-- A summable Lᵖ error gives one Lᵖ majorant and convergence off a null set. -/
private theorem envelope (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) volume)
    (hs : (∑' j, eLpNorm (f - g j) (ENNReal.ofReal p) volume) ≠ ∞) :
    ∃ G : Point d → ℝ, MemLp G (ENNReal.ofReal p) volume ∧
      ∀ᵐ x ∂volume, (∀ j, ‖g j x‖ ≤ G x) ∧ Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let v (j : ℕ) := (hf.sub (hg j)).norm.toLp _
  have hv : (∑' j, ‖v j‖ₑ) ≠ ∞ := by
    simp_rw [v, Lp.eNorm_toLp, eLpNorm_norm _ (hf.sub (hg _)).aestronglyMeasurable]
    exact hs
  refine ⟨_,hf.norm.add (Lp.memLp (∑' j, v j)),?_⟩
  filter_upwards [Lp.hasSum_coeFn_tsum hv, ae_all_iff.mpr (fun j => (hf.sub (hg j)).norm.coeFn_toLp)]
    with x hx he
  have heq : (fun j => v j x) = fun j => ‖f x - g j x‖ := funext he
  rw [heq] at hx
  constructor
  · intro j
    have hj := (hx.summable.le_tsum j (fun _ _ => norm_nonneg _)).trans_eq hx.tsum_eq
    change ‖g j x‖ ≤ ‖f x‖ + _
    exact (by simpa using norm_sub_le (f x) (f x - g j x) :
      ‖g j x‖ ≤ ‖f x‖ + ‖f x - g j x‖).trans (add_le_add le_rfl hj)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev (f x)] using hx.summable.tendsto_atTop_zero

private theorem powerInt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → ℂ} (hp : 0 < p) (hv : MemLp v (ENNReal.ofReal p) μ) :
    Integrable (fun y => ‖v y‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- Almost-everywhere convergence of averaged pth powers for a sequence with
summable errors. No absolute continuity of the averaging law is needed. -/
private theorem avgLimit {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {z : Ω → Point d} (hz : Measurable z) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) volume)
    (hs : (∑' j, eLpNorm (f - g j) (ENNReal.ofReal p) volume) ≠ ∞) :
    ∀ᵐ x ∂volume,
      Integrable (fun y => ‖f (x - z y)‖ ^ p) μ ∧
      (∀ j, Integrable (fun y => ‖g j (x - z y)‖ ^ p) μ) ∧
      Tendsto (fun j => ∫ y, ‖g j (x - z y)‖ ^ p ∂μ) atTop
        (𝓝 (∫ y, ‖f (x - z y)‖ ^ p ∂μ)) := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨G,hG,he⟩ := envelope hp hf hg hs
  have hm : QuasiMeasurePreserving (fun u : Point d × Ω => u.1 - z u.2)
      (volume.prod μ) volume := by
    refine QuasiMeasurePreserving.prod_of_left (measurable_fst.sub (hz.comp measurable_snd)).aemeasurable ?_
    exact ae_of_all _ fun y => by simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Point d)) (-(z y))).quasiMeasurePreserving
  have hint {v : Point d → ℂ} (hv : MemLp v (ENNReal.ofReal p) volume) :
      ∀ᵐ x ∂volume, Integrable (fun y => ‖v (x - z y)‖ ^ p) μ :=
    (memLp_slices_ae hp0 (random_translation (μ := μ) hp0 hv hz).1).mono
      (fun _ hx => powerInt hp0 hx)
  filter_upwards [hint hf,ae_all_iff.mpr (fun j => hint (hg j)),hint (hG.ofReal (K := ℂ)),
    Measure.ae_ae_of_ae_prod (hm.ae he)] with x hx hx' hI hE
  refine ⟨hx,hx',tendsto_integral_of_dominated_convergence _
    (fun j => (hx' j).aestronglyMeasurable) hI ?_ ?_⟩
  · intro j
    filter_upwards [hE] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),RCLike.norm_ofReal]
    exact Real.rpow_le_rpow (norm_nonneg _) ((hy.1 j).trans (le_abs_self _)) hp0.le
  · exact hE.mono fun _ hy => hy.2.norm.rpow_const (Or.inr hp0.le)

private theorem lineLaw {t : ℝ} (ht : 0 < t) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ v : ℝ → ℝ, (∫ y, v y ∂μ) = ∫ y, varphi t y * v y := by
  have he := integral_varphi ht
  have hi : Integrable (varphi t) := Integrable.of_integral_ne_zero (he ▸ one_ne_zero)
  refine ⟨volume.withDensity (fun x => ENNReal.ofReal (varphi t x)),⟨?_⟩,?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (varphi_nonneg ht)),he,ENNReal.ofReal_one]
  · intro v
    rw [integral_withDensity_eq_integral_toReal_smul (continuous_varphi t).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (varphi_nonneg ht _), smul_eq_mul]

/-- Lemma 5.3 with arbitrary Lʳ data. -/
theorem lemma53 : ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (K : Body (n+1)) (i : Fin (n+1)),
    Isotropic K → ∀ r h t : ℝ, 2 ≤ r → 0 < h → h ≤ 1 → 0 < t → t ≤ 1 →
    ∀ f : Point (n+1) → ℂ, MemLp f (ENNReal.ofReal r) volume →
    ∀ᵐ x ∂volume,
      (∫ y : ℝ, varphi t y * ‖K.longBoundary i h f (x - Body.axis i y)‖ ^ r) ≤
      (2 ^ r * sectionWeightFactor D r h) * (18 / t) *
        ∫ y : ℝ, varphi t y * ∫ u in K.carrier, ‖f (x - Body.axis i y - u)‖ ^ r := by
  obtain ⟨D,hD,H⟩ := PilotLean.Check.geometry.base.distribution
  refine ⟨D,hD,?_⟩
  intro n K i hk r h t hr hh hh' ht ht' f hf
  have hr' : 1 < r := by linarith
  obtain ⟨g,hg,hg',hs⟩ := regularSequence hf
  obtain ⟨μ,hμ,hline⟩ := lineLaw ht
  have ha : Measurable (Body.axis i) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Body.axis,Function.update_self]
      exact measurable_id
    · simp only [Body.axis,Function.update_of_ne hj]
      exact measurable_const
  have hb : Measurable (fun u : ℝ × Point (n+1) => Body.axis i u.1 + u.2) :=
    (ha.comp measurable_fst).add measurable_snd
  have hc := compatibleBoundary K i h
  have hL := avgLimit μ ha hr' (compatibleMem hc hr' hf)
    (fun j => compatibleMem hc hr' (hg' j)) (compatibleErrors hc hr' hf hg' hs)
  have hR := avgLimit (μ.prod K.uniform) hb hr' hf hg' hs
  filter_upwards [hL,hR] with x hx hy
  have he (v : Point (n+1) → ℂ)
      (hi : Integrable (fun u : ℝ × Point (n+1) => ‖v (x - (Body.axis i u.1 + u.2))‖ ^ r)
        (μ.prod K.uniform)) :
      (∫ u : ℝ × Point (n+1), ‖v (x - (Body.axis i u.1 + u.2))‖ ^ r ∂μ.prod K.uniform) =
        ∫ y : ℝ, varphi t y * ∫ u in K.carrier, ‖v (x - Body.axis i y - u)‖ ^ r := by
    rw [integral_prod _ hi,hline,Body.uniform,hk.1,inv_one,one_smul]
    simp_rw [sub_add_eq_sub_sub]
  rw [← hline,← he f hy.1]
  refine le_of_tendsto_of_tendsto hx.2.2 (tendsto_const_nhds.mul hy.2.2) (Eventually.of_forall ?_)
  intro j
  dsimp only
  rw [hline,he _ (hy.2.1 j)]
  obtain ⟨hg₁,B,hB⟩ := hg j
  exact le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)))
    (K.longBoundary_estimate i (g j) x D H PilotLean.Check.geometry.bm hk hg₁ hB hr hh hh' ht ht')

variable {s : Finset (Fin d)} {F : Column d} {V : ℕ → Column d}

private theorem squareMem (hF : InputsAt s p F) :
    MemLp (squareFn s F) (ENNReal.ofReal p) volume := by
  refine (memLp_finsetSum s (f := fun i x => ‖F i x‖) (fun i hi => (hF i hi).norm)).mono' ?_ ?_
  · exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s fun i hi => (hF i hi).aestronglyMeasurable.norm.pow 2)
  · refine ae_of_all _ fun x => ?_
    rw [squareFn, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => norm_nonneg _,
      sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

private theorem sizeLimit (hp : 1 < p) (hF : InputsAt s p F) (hV : ∀ j, InputsAt s p (V j))
    (hs : ∀ i ∈ s, (∑' j, eLpNorm (F i - V j i) (ENNReal.ofReal p) volume) ≠ ∞) :
    Tendsto (fun j => size s p (V j)) atTop (𝓝 (size s p F)) := by
  classical
  have hp0 := zero_lt_one.trans hp
  have he (i) (hi : i ∈ s) := envelope (g := fun j => V j i) hp
    (hF i hi) (fun j => hV j i hi) (hs i hi)
  choose! G hG hconv using he
  let W (x : Point d) := ∑ i ∈ s, G i x
  have hW : MemLp W (ENNReal.ofReal p) volume := memLp_finsetSum s hG
  have hI := hW.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hI
  have hlim : Tendsto (fun j => ∫ x, ‖squareFn s (V j) x‖ ^ p) atTop
      (𝓝 (∫ x, ‖squareFn s F x‖ ^ p)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun j => ((squareMem (hV j)).aestronglyMeasurable.norm.aemeasurable.pow_const p |>.aestronglyMeasurable)) hI ?_ ?_
    · intro j
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hconv] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      rw [squareFn, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine le_trans (b := ∑ i ∈ s, ‖V j i x‖) ?_
        ((sum_le_sum (fun i hi => (hx i hi).1 j)).trans (le_abs_self (W x)))
      exact Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => norm_nonneg _,
        sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
    · filter_upwards [(ae_ball_iff s.countable_toSet).mpr hconv] with x hx
      have hh : Tendsto (fun j => squareFn s (V j) x) atTop (𝓝 (squareFn s F x)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_finsetSum s (fun i hi => (hx i hi).2.norm.pow 2))
      exact hh.norm.rpow_const (Or.inr hp0.le)
  have heq (v : Column d) (hv : InputsAt s p v) :
      size s p v = ENNReal.ofReal ((∫ x, ‖squareFn s v x‖ ^ p) ^ p⁻¹) := by
    rw [size,(squareMem hv).eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  simp_rw [heq F hF,heq _ (hV _)]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hlim.rpow_const (Or.inr (inv_nonneg.mpr hp0.le)))

private theorem extendColumn {T : Column d → Column d} (hc : CompatibleColumn s T)
    (hp : 1 < p) {A : ℝ} (hb : ∀ v, InputsAt s p v → (∀ i ∈ s, regular (v i)) →
      size s p (T v) ≤ ENNReal.ofReal A * size s p v) : colBound s p A T := by
  classical
  intro v hv
  choose! w hw hm hs using fun i hi => regularSequence (hv i hi)
  let W (j : ℕ) : Column d := fun i => w i j
  have hW (j) : InputsAt s p (W j) := fun i hi => hm i hi j
  have hmem {u : Column d} (hu : InputsAt s p u) : InputsAt s p (T u) := by
    intro i hi
    obtain ⟨_,hU,he⟩ := hc i hi
    rw [he]
    exact compatibleMem hU hp (hu i hi)
  have herr (i) (hi : i ∈ s) :
      (∑' j, eLpNorm (T v i - T (W j) i) (ENNReal.ofReal p) volume) ≠ ∞ := by
    obtain ⟨_,hU,he⟩ := hc i hi
    simp_rw [he]
    exact compatibleErrors hU hp (hv i hi) (hm i hi) (hs i hi)
  refine ⟨(squareMem (hmem hv)).aestronglyMeasurable,?_⟩
  exact le_of_tendsto_of_tendsto (sizeLimit (V := fun j => T (W j)) hp (hmem hv)
      (fun j => hmem (hW j)) herr)
    (ENNReal.Tendsto.const_mul (sizeLimit hp hv hW hs) (Or.inr ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun j => hb (W j) (hW j) (fun i hi => hw i hi j))

/-- The diagonal family of long sections with no Gaussian factor. -/
def unsmoothed (K : Body (n+1)) (s : Finset (Fin (n+1))) (t h : ℝ)
    (f : Column (n+1)) := smooth s t (long K h f)

private theorem unsmoothedCompatible (K : Body (n+1)) (s : Finset (Fin (n+1)))
    {t : ℝ} (ht : 0 < t) (h : ℝ) : CompatibleColumn s (unsmoothed K s t h) :=
  fun i _ => ⟨_,(compatible_smoothing (s.erase i) ht).comp (compatibleBoundary K i h),fun _ => rfl⟩

private theorem longDyadic (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (K : Body (n+1)), Isotropic K →
    ∀ (s : Finset (Fin (n+1))) (t h : ℝ), 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
      colBound s (dy k) (B * Real.sqrt (t⁻¹ * Real.log (2/h))) (unsmoothed K s t h) := by
  obtain ⟨D,hD,H⟩ := PilotLean.Check.geometry.base.distribution
  obtain ⟨A,hA,hA'⟩ := estimates.bourgain k
  obtain ⟨B,hB,hB'⟩ := uniform_factor D hD k
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro n K hk s t h ht ht' hh hh'
  have hp : 1 < dy k := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (dy_ge k)
  apply extendColumn (unsmoothedCompatible K s ht h) hp
  intro g hgq hg
  have hlq : InputsAt s (dy k) (long K h g) :=
    fun i hi => compatibleMem (compatibleBoundary K i h) hp (hgq i hi)
  let C := B * Real.sqrt (t⁻¹ * Real.log (2/h))
  have hc : 0 ≤ C := mul_nonneg hB.le (Real.sqrt_nonneg _)
  have hn := (hA' _ s t ht ht' (long K h g) hlq (ENNReal.ofReal C * size s (dy k) g)
    (fun m hm hm' => moment_norm_bound H PilotLean.Check.geometry.bm estimates K hk s ht ht'
      hh hh' g hg hgq m hm hm' hc (hB' m hm hm' t h ht ht' hh hh'))).2
  rw [mul_assoc A, ENNReal.ofReal_mul hA.le, mul_assoc]
  exact hn

/-- The middle inequality in Corollary 5.5 for all finite q ≥ 2. -/
theorem corollary55 (q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (K : Body (n+1)), Isotropic K →
    ∀ (s : Finset (Fin (n+1))) (t h : ℝ), 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
      colBound s q (C * Real.sqrt (t⁻¹ * Real.log (2/h))) (unsmoothed K s t h) := by
  obtain ⟨k,hk⟩ := dy_above q
  obtain ⟨A,hA,hA'⟩ := longDyadic 0
  obtain ⟨B,_,hB'⟩ := longDyadic k
  refine ⟨max A B, lt_max_of_lt_left hA,?_⟩
  intro n K hK s t h ht ht' hh hh'
  have hu : 0 < Real.sqrt (t⁻¹ * Real.log (2/h)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos ((one_lt_div hh).mpr (by linarith))))
  apply interpolate_equal PilotLean.B.General.diagonal (unsmoothedCompatible K s ht h)
    (dy k) q hq hk _ (mul_pos (lt_max_of_lt_left hA) hu)
  · apply increase _ (mul_le_mul_of_nonneg_right (le_max_left A B) hu.le)
    simpa [dy] using hA' n K hK s t h ht ht' hh hh'
  · exact increase (hB' n K hK s t h ht ht' hh hh') (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le)

end Density
end Paper45
end
