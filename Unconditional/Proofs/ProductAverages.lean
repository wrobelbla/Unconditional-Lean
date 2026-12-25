module

public import Unconditional.Paper
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! Product averages for an arbitrary probability noise law. -/
noncomputable section
namespace PilotLean.C
open MeasureTheory Unconditional Unconditional.Noise Unconditional.Martingale
open scoped ENNReal

variable {d : ℕ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem add_preserving (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : Point d × Point d => z.1 + z.2) (space d ρ) volume := by
  have hf : MeasurePreserving Prod.fst (space d ρ) volume :=
    ⟨measurable_fst, by rw [space, Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact hf.comp (measurePreserving_add_prod _ _)

def U (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    HeatLp d p →ₗᵢ[ℝ] Y d ρ p :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (add_preserving d ρ)

theorem U_apply (f : HeatLp d p) :
    ⇑(U d ρ p f) =ᵐ[space d ρ] fun x => f (x.1 + x.2) :=
  Lp.coeFn_compMeasurePreserving f (add_preserving d ρ)

theorem U_norm (f : HeatLp d p) : ‖U d ρ p f‖ = ‖f‖ := (U d ρ p).norm_map f

section Average
variable {X Z W E : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure Z} [IsProbabilityMeasure ν] {η : Measure W}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : X × Z → W} {q : ℝ}

/-- Contraction in any Banach target by integration over the noise variable. -/
theorem avg_bound (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    {f : W → E} (hf : AEStronglyMeasurable f η) :
    eLpNorm (fun x => ∫ z, f (T (x,z)) ∂ν) (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal q) η := by
  have hp := zero_lt_one.trans hq
  have hm := hf.comp_measurePreserving hT
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  erw [norm_pow_eq hp hm.integral_prod_right', ← eLpNorm_comp_measurePreserving hf hT,
    norm_pow_slices hp hm]
  apply lintegral_mono_ae
  filter_upwards [hm.prodMk_left] with x hx
  apply ENNReal.rpow_le_rpow _ hp.le
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  erw [← eLpNorm_one_eq_lintegral_eNorm hx]
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hq.le)

theorem avg_mem (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) (f : Lp ℂ p η) :
    MemLp (fun x => ∫ z, f (T (x,z)) ∂ν) p μ := by
  subst p
  exact (avg_bound hT hq (Lp.aestronglyMeasurable f)).trans_lt (Lp.memLp f).eLpNorm_lt_top

theorem avg_integrable (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) (f : Lp ℂ p η) :
    ∀ᵐ x ∂μ, Integrable (fun z => f (T (x,z))) ν := by
  subst p
  filter_upwards [memLp_slices_ae (zero_lt_one.trans hq)
    ((Lp.memLp f).comp_measurePreserving hT)] with x hx
  exact hx.integrable (ENNReal.one_le_ofReal.mpr hq.le)

theorem avg_congr (hT : MeasurePreserving T (μ.prod ν) η) {f g : W → E}
    (h : f =ᵐ[η] g) :
    (fun x => ∫ z, f (T (x,z)) ∂ν) =ᵐ[μ] fun x => ∫ z, g (T (x,z)) ∂ν := by
  filter_upwards [Measure.ae_ae_of_ae_prod (hT.quasiMeasurePreserving.ae h)] with x hx
  exact integral_congr_ae hx

def average (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) : Lp ℂ p η →ₗ[ℝ] Lp ℂ p μ where
  toFun f := (avg_mem hT hq hp f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine ((avg_mem hT hq hp (f + g)).coeFn_toLp.trans
      (avg_congr hT (Lp.coeFn_add f g))).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(avg_mem hT hq hp f).coeFn_toLp, (avg_mem hT hq hp g).coeFn_toLp,
      avg_integrable hT hq hp f, avg_integrable hT hq hp g] with x hf hg hi hj
    simp only [Pi.add_apply, hf, hg]
    exact integral_add hi hj
  map_smul' c f := by
    apply Lp.ext
    refine ((avg_mem hT hq hp (c • f)).coeFn_toLp.trans
      (avg_congr hT (Lp.coeFn_smul c f))).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    filter_upwards [(avg_mem hT hq hp f).coeFn_toLp] with x hf
    simp only [Pi.smul_apply, hf, integral_smul]

theorem average_apply (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) (f : Lp ℂ p η) {g : W → ℂ} (hg : ⇑f =ᵐ[η] g) :
    ⇑(average hT hq hp f) =ᵐ[μ] fun x => ∫ z, g (T (x,z)) ∂ν :=
  (avg_mem hT hq hp f).coeFn_toLp.trans (avg_congr hT hg)

theorem avg_norm (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) (f : Lp ℂ p η) :
    ‖average hT hq hp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (average_apply hT hq hp f
    (Filter.EventuallyEq.refl _ _))]
  subst p
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (avg_bound hT hq (Lp.aestronglyMeasurable f))

variable {ι : Type*} [Fintype ι] [NormedSpace ℂ E] [CompleteSpace E]

omit [Fact (1 ≤ p)] [NormedSpace ℝ E] [CompleteSpace E] in
theorem sum_clm {A : Type*} [MeasurableSpace A] {α : Measure A}
    (L : ι → ℂ →L[ℂ] E) (g : ι → Lp ℂ p α) :
    ⇑(∑ i, (L i).compLp (g i)) =ᵐ[α] fun x => ∑ i, L i (g i x) := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h : ∀ᵐ x ∂α, ∀ i, (L i).compLp (g i) x = L i (g i x) :=
    ae_all_iff.mpr fun i => (L i).coeFn_compLp (g i)
  filter_upwards [h] with x hx
  simp only [Finset.sum_apply, hx]

theorem avg_sum (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) (L : ι → ℂ →L[ℂ] E) (g : ι → Lp ℂ p η) :
    ⇑(∑ i, (L i).compLp (average hT hq hp (g i))) =ᵐ[μ]
      fun x => ∫ z, (∑ i, (L i).compLp (g i)) (T (x,z)) ∂ν := by
  refine (sum_clm L (fun i => average hT hq hp (g i))).trans ?_
  refine Filter.EventuallyEq.trans ?_ (avg_congr hT (sum_clm L g)).symm
  have ha : ∀ᵐ x ∂μ, ∀ i, average hT hq hp (g i) x = ∫ z, g i (T (x,z)) ∂ν :=
    ae_all_iff.mpr fun i => average_apply hT hq hp (g i) (.refl _ _)
  have hi : ∀ᵐ x ∂μ, ∀ i, Integrable (fun z => g i (T (x,z))) ν :=
    ae_all_iff.mpr fun i => avg_integrable hT hq hp (g i)
  filter_upwards [ha, hi] with x hx hx'
  rw [integral_finsetSum _ (fun i _ => (L i).integrable_comp (hx' i))]
  exact Finset.sum_congr rfl fun i _ => by rw [hx, (L i).integral_comp_comm (hx' i)]

theorem avg_sum_norm (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) (L : ι → ℂ →L[ℂ] E) (g : ι → Lp ℂ p η) :
    ‖∑ i, (L i).compLp (average hT hq hp (g i))‖ ≤ ‖∑ i, (L i).compLp (g i)‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (avg_sum hT hq hp L g)]
  subst p
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne
    (avg_bound hT hq (Lp.aestronglyMeasurable _))

theorem vector_contraction (hT : MeasurePreserving T (μ.prod ν) η) (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) (s : Finset (Fin d)) (g : s → Lp ℂ p η) :
    vectorLpNorm s (fun i => average hT hq hp (g i)) ≤ vectorLpNorm s g :=
  avg_sum_norm hT hq hp (fun i : s =>
    ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))) g

end Average

variable {q : ℝ}

def S (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) : Y d ρ p →ₗ[ℝ] HeatLp d p :=
  average (measurePreserving_sub_prod volume (product d ρ)) hq hp

theorem S_apply (hq : 1 < q) (hp : p = ENNReal.ofReal q) (F : Y d ρ p)
    (g : Point d × Point d → ℂ) (hg : ⇑F =ᵐ[space d ρ] g) :
    ⇑(S d ρ hq hp F) =ᵐ[volume] fun x => ∫ z, g (x - z,z) ∂product d ρ :=
  average_apply (measurePreserving_sub_prod volume (product d ρ)) hq hp F hg

theorem S_norm (hq : 1 < q) (hp : p = ENNReal.ofReal q) (F : Y d ρ p) :
    ‖S d ρ hq hp F‖ ≤ ‖F‖ :=
  avg_norm (measurePreserving_sub_prod volume (product d ρ)) hq hp F

theorem S_vector (hq : 1 < q) (hp : p = ENNReal.ofReal q) (s : Finset (Fin d))
    (g : s → Y d ρ p) :
    vectorLpNorm s (fun i => S d ρ hq hp (g i)) ≤ vectorLpNorm s g :=
  vector_contraction (measurePreserving_sub_prod volume (product d ρ)) hq hp s g

theorem refresh_preserving (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : Finset (Fin d)) :
    MeasurePreserving (fun w : (Point d × Point d) × Point d =>
      (w.1.1, resample s w.1.2 w.2)) ((space d ρ).prod (product d ρ)) (space d ρ) :=
  ((MeasurePreserving.id (volume : Measure (Point d))).prod (resample_preserving ρ s)).comp
    (measurePreserving_prodAssoc _ _ _)

def P (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) (s : Finset (Fin d)) : Module.End ℝ (Y d ρ p) :=
  average (refresh_preserving ρ s) hq hp

theorem P_apply (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) : Resampling (P d ρ hq hp) :=
  fun s F _ hg => average_apply (refresh_preserving ρ s) hq hp F hg

theorem refresh_insert (i : Fin d) (s : Finset (Fin d)) (x z w : Point d) :
    resample (insert i s) x (resample s z w) =
      resample s (resample {i} x z) w := by
  funext j
  by_cases hj : j ∈ s
  · simp [resample, hj]
  · by_cases hi : j = i <;> simp [resample, hj, hi]

theorem P_insert (hq : 1 < q) (hp : p = ENNReal.ofReal q) (i : Fin d)
    (s : Finset (Fin d)) (F : Y d ρ p) :
    P d ρ hq hp (insert i s) F = P d ρ hq hp {i} (P d ρ hq hp s F) := by
  apply Lp.ext
  have ha := P_apply d ρ hq hp
  refine (ha (insert i s) F F (.refl _ _)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (ha {i} _ _ (ha s F F (.refl _ _))).symm
  filter_upwards [avg_integrable (refresh_preserving ρ (insert i s)) hq hp F] with x hx
  let f (z : Point d) := F (x.1, resample (insert i s) x.2 z)
  have hi : Integrable f (product d ρ) := hx
  have hm := resample_preserving ρ s
  have hh := hm.integrable_comp_of_integrable hi
  change (∫ z, f z ∂product d ρ) = _
  have he : (∫ z, f z ∂product d ρ) =
      ∫ zw, (f ∘ (fun z : Point d × Point d => resample s z.1 z.2)) zw
        ∂((product d ρ).prod (product d ρ)) := by
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hi.1)
  rw [he, integral_prod _ hh]
  simp only [Function.comp_apply, f, refresh_insert]

theorem P_projections (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hq : 1 < q)
    (hp : p = ENNReal.ofReal q) : Projections (P d ρ hq hp) := by
  constructor
  · apply LinearMap.ext
    intro F
    apply Lp.ext
    refine (P_apply d ρ hq hp ∅ F F (.refl _ _)).trans ?_
    have he (z w : Point d) : resample ∅ z w = z := by funext i; simp [resample]
    exact ae_of_all _ fun x => by simp [he]
  · intro i s
    apply LinearMap.ext
    exact P_insert hq hp i s

theorem solved : Unconditional.ProductAverages := by
  intro q hq p hp1 hp d ρ hρ
  exact ⟨P d ρ hq hp, (U d ρ p).toLinearMap, S d ρ hq hp, P_projections d ρ hq hp,
    P_apply d ρ hq hp, U_apply, S_apply hq hp, fun f => (U_norm f).le, S_vector hq hp⟩

end PilotLean.C

end
