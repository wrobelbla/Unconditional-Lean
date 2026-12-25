module

public import Unconditional.PiBoundKernel
public import Unconditional.VectorTransfer

@[expose] public section

/-! Coordinate Gaussian averaging is the compression of resampling independent
noise coordinates. This section separates the general product-space facts
from the special variance and noise law used in the paper. -/
noncomputable section
namespace Unconditional
open Finset MeasureTheory ProbabilityTheory Martingale
open scoped ENNReal NNReal

def noiseDifference (ρ : Measure ℝ) : Measure ℝ :=
  (ρ.prod ρ).map (fun z => z.1 - z.2)

private theorem half_variance (v : ℝ≥0) :
    noiseDifference (gaussianReal 0 (v/2)) = gaussianReal 0 v := by
  let ρ := gaussianReal 0 (v/2)
  have hm : Measurable (fun z : ℝ × ℝ => z.1 - z.2) := measurable_fst.sub measurable_snd
  have : IsProbabilityMeasure (noiseDifference ρ) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  have he : charFun (noiseDifference ρ) t = charFun ρ t * charFun ρ (-t) := by
    have hc : Continuous (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) := by fun_prop
    rw [noiseDifference, charFun_apply_real, integral_map hm.aemeasurable
      hc.aestronglyMeasurable, charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
    congr 1
    funext z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, show ρ = gaussianReal 0 (v/2) from rfl, charFun_gaussianReal, charFun_gaussianReal,
    charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem heat_noise_difference :
    noiseDifference (gaussianReal 0 (heatVariance/2)) = scoreLine 1 := by
  rw [half_variance]
  simp only [scoreLine, inv_one, one_pow]
  exact congrArg (gaussianReal 0) (one_mul heatVariance).symm

namespace Noise
variable {d : ℕ}

def product (d : ℕ) (ρ : Measure ℝ) : Measure (Point d) := Measure.pi fun _ : Fin d => ρ

instance product_probability (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (product d ρ) := by unfold product; infer_instance

abbrev space (d : ℕ) (ρ : Measure ℝ) := (volume : Measure (Point d)).prod (product d ρ)
abbrev Y (d : ℕ) (ρ : Measure ℝ) (p : ℝ≥0∞) := Lp ℂ p (space d ρ)

def masked (s : Finset (Fin d)) (z : Point d) : Point d := fun i =>
  if i ∈ s then z i else 0

def resample (s : Finset (Fin d)) (z z' : Point d) : Point d := fun i =>
  if i ∈ s then z' i else z i

theorem masked_measurable (s : Finset (Fin d)) : Measurable (masked s) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ s
  · simp only [masked, ite_eq_left hi]
    exact measurable_pi_apply i
  · simp only [masked, ite_eq_right hi]
    exact measurable_const

theorem pair_map {ρ ν : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (k : Fin d → ℝ × ℝ → ℝ)
    (hk : ∀ i, MeasurePreserving (k i) (ρ.prod ρ) ν) :
    MeasurePreserving (fun z : Point d × Point d => fun i => k i (z.1 i, z.2 i))
      ((product d ρ).prod (product d ρ)) (product d ν) := by
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => ρ) (fun _ => ρ)).symm
  have hp := measurePreserving_pi (α := fun _ : Fin d => ℝ × ℝ) (β := fun _ => ℝ)
    (fun _ => ρ.prod ρ) (fun _ => ν) (f := k) hk
  exact hp.comp he

theorem difference_preserving (d : ℕ) :
    let μ := product d (gaussianReal 0 (heatVariance/2))
    MeasurePreserving (fun z : Point d × Point d => z.1 - z.2)
      (μ.prod μ) (scoreMeasure d 1) :=
  pair_map (fun _ z => z.1 - z.2) (fun _ => ⟨measurable_fst.sub measurable_snd,
    heat_noise_difference⟩)

theorem resample_preserving (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : Finset (Fin d)) :
    MeasurePreserving (fun z : Point d × Point d => resample s z.1 z.2)
      ((product d ρ).prod (product d ρ)) (product d ρ) := by
  apply pair_map (fun i z => if i ∈ s then z.2 else z.1)
  intro i
  by_cases hi : i ∈ s
  · simp only [ite_eq_left hi]
    exact ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  · simp only [ite_eq_right hi]
    exact ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩

theorem heat_pair {μ : Measure (Point d)} [IsProbabilityMeasure μ]
    {k : Point d × Point d → Point d} (hk : MeasurePreserving k (μ.prod μ) (scoreMeasure d 1))
    (s : Finset (Fin d)) {q : ℝ} (hq : 1 < q)
    (f : HeatLp d (ENNReal.ofReal q)) :
    heatOn s f =ᵐ[volume] fun x => ∫ z, ∫ w, f (x - masked s (k (z,w))) ∂μ ∂μ := by
  have hp := zero_lt_one.trans hq
  have hs := memLp_slices_ae hp (random_translation (μ := μ.prod μ) hp (Lp.memLp f)
    ((masked_measurable s).comp hk.measurable)).1
  filter_upwards [hs] with x hx
  have hm : StronglyMeasurable (fun y => f (x - masked s y)) :=
    (Lp.stronglyMeasurable f).comp_measurable
    ((show Measurable (fun _ : Point d => x) from measurable_const).sub (masked_measurable s))
  change (∫ y, f (x - masked s y) ∂scoreMeasure d 1) = _
  rw [← hk.map_eq, integral_map hk.measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_prod _ (hx.integrable (ENNReal.one_le_ofReal.mpr hq.le))

theorem heat_congr (s : Finset (Fin d)) {f g : Point d → ℂ} (h : f =ᵐ[volume] g) :
    heatOn s f =ᵐ[volume] heatOn s g := by
  have hm : QuasiMeasurePreserving (fun z : Point d × Point d => z.1 - masked s z.2)
      (volume.prod (scoreMeasure d 1)) volume := by
    refine QuasiMeasurePreserving.prod_of_left
      (measurable_fst.sub ((masked_measurable s).comp measurable_snd)).aemeasurable ?_
    refine ae_of_all _ fun y => ?_
    simpa only [sub_eq_add_neg] using!
      (measurePreserving_add_right (volume : Measure (Point d)) (-(masked s y))).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hm.ae h)] with x hx
  exact integral_congr_ae hx

theorem heat_repeat (s : Finset (Fin d)) (i : Fin d) (hi : i ∉ s)
    {q : ℝ} (hq : 1 < q) (f : HeatLp d (ENNReal.ofReal q)) :
    heatOn (insert i s) f =ᵐ[volume] heatOn {i} (heatOn s f) := by
  have he (x z w : Point d) :
      x - masked (insert i s) (resample s z w) =
        x - masked {i} z - masked s w := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [masked, resample, hi]
    · by_cases hk : j ∈ s <;> simp [masked, resample, hk, hj]
  have hp := heat_pair (resample_preserving (scoreLine 1) s) (insert i s) hq f
  simp_rw [he] at hp
  exact hp

/-- Integration in the selected coordinates, leaving the space variable fixed. -/
def Resampling {ρ : Measure ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : Finset (Fin d) → Module.End ℝ (Y d ρ p)) : Prop :=
  ∀ s (F : Y d ρ p) (g : Point d × Point d → ℂ),
    ⇑F =ᵐ[space d ρ] g → ⇑(P s F) =ᵐ[space d ρ] fun x =>
      ∫ w, g (x.1, resample s x.2 w) ∂product d ρ

end Noise
open Noise

/-- Elementary facts on the product of Lebesgue space and a finite
product of independent noise variables of arbitrary common law. The
maps are pullback by translation, integration after inverse translation,
and conditional expectation obtained by coordinate resampling. -/
def ProductAverages : Prop :=
  ∀ q : ℝ, 1 < q → ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p = ENNReal.ofReal q →
  ∀ (d : ℕ) (ρ : Measure ℝ), IsProbabilityMeasure ρ →
  ∃ (P : Finset (Fin d) → Module.End ℝ (Y d ρ p))
      (U : HeatLp d p →ₗ[ℝ] Y d ρ p) (S : Y d ρ p →ₗ[ℝ] HeatLp d p),
    Projections P ∧ Resampling P ∧
    (∀ f, ⇑(U f) =ᵐ[space d ρ] fun x => f (x.1 + x.2)) ∧
    (∀ (F : Y d ρ p) (g : Point d × Point d → ℂ), ⇑F =ᵐ[space d ρ] g →
      ⇑(S F) =ᵐ[volume] fun x => ∫ z, g (x - z, z) ∂product d ρ) ∧
    (∀ f, ‖U f‖ ≤ ‖f‖) ∧
    (∀ (s : Finset (Fin d)) (g : s → Y d ρ p), vectorLpNorm s (fun i => S (g i)) ≤
      vectorLpNorm s g)

/-- Stein's inequality and the martingale difference bound on towers
of conditional expectations acting by coordinate resampling. -/
def ProductMartingales : Prop :=
  ∀ q : ℝ, 1 < q → ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p = ENNReal.ofReal q →
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (d : ℕ) (ρ : Measure ℝ), IsProbabilityMeasure ρ →
    ∀ P : Finset (Fin d) → Module.End ℝ (Y d ρ p), Resampling P →
      ∀ s : Finset (Fin d), SteinEstimate P s (vectorLpNorm s) A ∧
        DifferenceEstimate P s (vectorLpNorm s) B

set_option maxHeartbeats 1300000 in
theorem rota_starr_of_product (h : ProductAverages) (hm : ProductMartingales) :
    RotaStarrInputs := by
  intro q hq
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨A,B,hA,hB,ht⟩ := hm q hq p rfl
  refine ⟨A,B,hA,hB,?_⟩
  intro d
  let ρ := gaussianReal 0 (heatVariance/2)
  have hρ : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  obtain ⟨P,U,S,hP,hE,hU,hS,hn,hn'⟩ := h q hq p rfl d ρ hρ
  let H (s : Finset (Fin d)) := S.comp ((P s).comp U)
  have hh (s : Finset (Fin d)) (f : HeatLp d p) :
      ⇑(H s f) =ᵐ[volume] heatOn s f := by
    have hu := hE s (U f) _ (hU f)
    have hs := hS (P s (U f)) _ hu
    have he (x z w : Point d) :
        x - z + resample s z w = x - masked s (z - w) := by
      funext i
      by_cases hi : i ∈ s <;> simp [masked, resample, hi]
      abel
    refine hs.trans ?_
    have hp := heat_pair (difference_preserving d) s hq f
    simp_rw [← he] at hp
    exact hp.symm
  refine ⟨Point d × Point d, inferInstance, space d ρ, H, P, U, S, ?_,
    ⟨?_, ?_, hP, fun _ _ => rfl, hn⟩, ?_⟩
  · intro s f hf
    exact (hh s _).trans (heat_congr s hf.coeFn_toLp)
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    refine (hh ∅ f).trans ?_
    change heatOn ∅ f =ᵐ[volume] f
    have he (z : Point d) : (fun i => if i ∈ (∅ : Finset (Fin d)) then z i else 0) = 0 := by
      ext i
      simp
    refine ae_of_all _ fun x => ?_
    simp only [heatOn, he, sub_zero]
    simp
  · intro i s hi
    apply LinearMap.ext
    intro f
    apply Lp.ext
    have hei : @Insert.insert (Fin d) (Finset (Fin d))
        (@Finset.instInsert (Fin d) (fun a b => LinearOrder.toDecidableEq a b)) i s =
        insert i s := by
      exact congrArg (fun I : DecidableEq (Fin d) =>
        @Insert.insert (Fin d) (Finset (Fin d)) (@Finset.instInsert (Fin d) I) i s)
        (Subsingleton.elim _ _)
    rw [hei]
    exact ((hh _ f).trans (heat_repeat s i hi hq f)).trans
      ((hh {i} (H s f)).trans (heat_congr {i} (hh s f))).symm
  · intro s
    exact ⟨hn' s, ht d ρ hρ P hE s⟩

end Unconditional
