module

public import Unconditional.DoubleSum
public import Unconditional.ColumnYoung
public import Unconditional.LambdaKernel

@[expose] public section

/-! Common Riesz–Thorin input for diagonal families on finite
Hilbert-valued Lᵖ spaces. The only operators used to instantiate it are
weighted translations, their compositions and differences. All of them
are realized on Lᵖ with consistency on all representatives. -/
noncomputable section
namespace Unconditional.DoubleSum
open MeasureTheory ColumnCalc
open scoped ENNReal ComplexConjugate

variable {d : ℕ}

abbrev ScalarMap (d : ℕ) := (Point d → ℂ) → Point d → ℂ

/-- U induces a continuous complex-linear operator on each finite Lᵖ,
p > 1, with the same action on representatives at every exponent. -/
def Compatible (U : ScalarMap d) : Prop :=
  ∀ q : ℝ, 1 < q → ∃ L : ColumnCalc.End d q, ∀ (f : X d q) (g : Point d → ℂ),
    (f : Point d → ℂ) =ᵐ[volume] g → (L f : Point d → ℂ) =ᵐ[volume] U g

def CompatibleColumn (s : Finset (Fin d)) (T : Column d → Column d) : Prop :=
  ∀ i ∈ s, ∃ U : ScalarMap d, Compatible U ∧ ∀ f, T f i = U (f i)

/-- The Riesz–Thorin inequality for finite diagonal families, with
arbitrary endpoint exponents and constants. -/
def DiagonalRieszThorin : Prop :=
  ∀ {d : ℕ} (s : Finset (Fin d)) (T : Column d → Column d), CompatibleColumn s T →
  ∀ p₀ p₁ q θ : ℝ, 1 < p₀ → p₀ < q → q < p₁ → 0 < θ → θ < 1 →
    1 / q = (1-θ) / p₀ + θ / p₁ →
    ∀ A B : ℝ, 0 < A → 0 < B → colBound s p₀ A T → colBound s p₁ B T →
      colBound s q (A ^ (1-θ) * B ^ θ) T

variable {U V : ScalarMap d}

theorem Compatible.sub (hu : Compatible U) (hv : Compatible V) :
    Compatible (fun g => U g - V g) := by
  intro q hq
  obtain ⟨L,hL⟩ := hu q hq
  obtain ⟨K,hK⟩ := hv q hq
  refine ⟨L-K, ?_⟩
  intro f g h
  rw [sub_apply]
  exact (Lp.coeFn_sub _ _).trans ((hL f g h).sub (hK f g h))

theorem Compatible.comp (hu : Compatible U) (hv : Compatible V) :
    Compatible (fun g => U (V g)) := by
  intro q hq
  obtain ⟨L,hL⟩ := hu q hq
  obtain ⟨K,hK⟩ := hv q hq
  exact ⟨L.comp K, fun f g h => hL (K f) _ (hK f g h)⟩

theorem Compatible.weighted {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : Ω → Point d) (b : Ω → ℂ)
    (hz : Measurable z) (hb : Integrable b μ) :
    Compatible (fun f x => ∫ y, b y * f (x - z y) ∂μ) :=
  fun _ hq => weighted_young hq μ z b hz hb

theorem compatible_smoothing (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t) :
    Compatible (smoothOther s t) := by
  obtain ⟨μ,hμ,h,_⟩ := smoothOther_probability s ht
  let : IsProbabilityMeasure μ := hμ
  have he : smoothOther s t = (fun f x => ∫ y, (1 : ℂ) * f (x - id y) ∂μ) := by
    funext f x
    simp only [one_mul,id_eq,h]
  rw [he]
  exact Compatible.weighted μ id _ measurable_id (integrable_const _)

theorem compatible_derivative (K : Body d) (R : ℝ) (i : Fin d) (b : Column d)
    (hb : MemLp (b i) 2 K.uniform) :
    Compatible (fun g => derivativeColumn K R b g i) := by
  let μ := K.uniform.prod (scoreMeasure d R)
  have hc : MemLp (coeffProd b (score R) i) 2 μ := by
    obtain ⟨hl,_,_⟩ := coeffProd_orthogonal (μ := K.uniform) (ν := scoreMeasure d R)
      {i} b (score R) (fun j hj => by simpa only [Finset.mem_singleton.mp hj] using hb)
      (fun j _ => score_memLp R j) (fun _ _ _ _ hij => score_orthogonal R hij)
    exact hl i (Finset.mem_singleton_self _)
  have hc' : MemLp (fun z => conj (coeffProd b (score R) i z)) 2 μ :=
    hc.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by simp)
  exact Compatible.weighted μ (fun z => z.1 + z.2) _
    (measurable_fst.add measurable_snd) (hc'.integrable (by norm_num))

theorem compatible_diagonal (s : Finset (Fin d)) (K : Body d) (R : ℝ)
    {t : ℝ} (ht : 0 < t) (b : Column d) (hb : ∀ i, MemLp (b i) 2 K.uniform) :
    CompatibleColumn s (diagonalColumn s K R t b) := by
  intro i _
  exact ⟨_,(compatible_smoothing (s.erase i) ht).comp (compatible_derivative K R i b (hb i)),
    fun _ => rfl⟩

theorem compatible_long (s : Finset (Fin d)) (K : Body d) (R : ℝ)
    {t : ℝ} (ht : 0 < t) (h : ℝ) :
    CompatibleColumn s (longColumn s K R t h) := by
  intro i hi
  obtain ⟨U,hu,hu'⟩ := compatible_diagonal s K R ht (fun _ _ => 1)
    (fun _ => memLp_const _) i hi
  obtain ⟨V,hv,hv'⟩ := compatible_diagonal s K R ht (shortCoeff K h)
    (fun j => (memLp_const (1:ℂ)).indicator
      (measurableSet_lt (K.halfLength_measurable j) measurable_const).nullMeasurableSet) i hi
  refine ⟨_,hu.sub hv, ?_⟩
  intro f
  simp only [longColumn, fullColumn, Pi.sub_apply, hu', hv']

theorem interpolate_equal (H : DiagonalRieszThorin) {s : Finset (Fin d)}
    {T : Column d → Column d} (hc : CompatibleColumn s T) :
    Interpolation s T := by
  intro p q hq hqp A hA h₂ hp
  rcases hq.eq_or_lt with he|hlt
  · exact he ▸ h₂
  rcases hqp.eq_or_lt with he|hlt'
  · exact he.symm ▸ hp
  have hq' : 0 < q := by linarith
  let θ := (1/2 - 1/q) / (1/2 - 1/p)
  have ht : 0 < (1:ℝ)/2 - 1/p := sub_pos.mpr
    (one_div_lt_one_div_of_lt (by norm_num) (hlt.trans hlt'))
  have hθ : 0 < θ := div_pos (sub_pos.mpr
    (one_div_lt_one_div_of_lt (by norm_num) hlt)) ht
  have hu : θ < 1 := (div_lt_one ht).mpr
    (sub_lt_sub_left (one_div_lt_one_div_of_lt hq' hlt') _)
  have he : 1/q = (1-θ)/2 + θ/p := by
    have hh : θ * (1/2 - 1/p) = 1/2 - 1/q := div_mul_cancel₀ _ ht.ne'
    rw [div_eq_mul_inv θ p]
    rw [one_div] at hh
    simp only [div_eq_mul_inv, one_mul] at hh ⊢
    linarith only [hh]
  have hi := H s T hc 2 p q θ (by norm_num) hlt hlt' hθ hu he A A hA hA h₂ hp
  rwa [← Real.rpow_add hA,sub_add_cancel,Real.rpow_one] at hi

theorem interpolate_smooth (H : DiagonalRieszThorin) :
    ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
      Interpolation s (smooth s t) := by
  intro d s t ht _
  apply interpolate_equal H
  exact fun i _ => ⟨_,compatible_smoothing (s.erase i) ht,fun _ => rfl⟩

theorem interpolate_long (H : DiagonalRieszThorin) :
    ∀ (d : ℕ) (K : Body d), Isotropic K → ∀ (s : Finset (Fin d))
      (R t h : ℝ), 1 ≤ R → 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
      Interpolation s (longColumn s K R t h) :=
  fun _ K _ s R _ h _ ht _ _ _ => interpolate_equal H (compatible_long s K R ht h)

end Unconditional.DoubleSum
