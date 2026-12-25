module

public import Unconditional.ColumnYoung
public import Unconditional.Dyadic

@[expose] public section

/-! Interpolation for the dyadic increments from a body-independent
Riesz–Thorin principle with finite ℓ∞ target. Each component is realized
by composing two bounded translation averages. -/
noncomputable section
namespace Unconditional
open MeasureTheory Filter ColumnCalc
open scoped ENNReal

variable {d : ℕ} {ι : Type} {p q : ℝ}

/-- The extensions agree on the intersection of their domains. -/
def AgreeOnIntersection (A : ι → ColumnCalc.End d p) (B : ι → ColumnCalc.End d q) : Prop :=
  ∀ j (f : X d p) (g : X d q), (f : Point d → ℂ) =ᵐ[volume] g →
    (A j f : Point d → ℂ) =ᵐ[volume] B j g

/-- The target norm is the Lᵖ norm of the finite ℓ∞ norm. -/
def FiniteSupNormBound [Fintype ι] (A : ι → ColumnCalc.End d p) (K : ℝ) : Prop :=
  ∀ f : X d p, eLpNorm (fun x => fun j => A j f x) (lpIndex p) volume ≤
    ENNReal.ofReal K * eLpNorm f (lpIndex p) volume

/-- Riesz–Thorin in the case of a finite ℓ∞-valued output. The operators
are arbitrary, with pairwise compatibility on intersections. -/
def FiniteRieszThorin : Prop :=
  ∀ (d : ℕ) (ι : Type) [Fintype ι] (p q θ : ℝ), 1 < q → q < p → p < 2 →
    0 < θ → θ < 1 → 1 / p = (1-θ) / 2 + θ / q →
    ∀ (U : ι → ColumnCalc.End d 2) (V : ι → ColumnCalc.End d q)
      (W : ι → ColumnCalc.End d p), AgreeOnIntersection U V →
      AgreeOnIntersection U W → AgreeOnIntersection V W →
      ∀ A B : ℝ, 0 < A → 0 < B → FiniteSupNormBound U A → FiniteSupNormBound V B →
        FiniteSupNormBound W (A ^ (1-θ) * B ^ θ)

private theorem translation_op (hp : 1 < p) (μ : Measure (Point d))
    [IsProbabilityMeasure μ] (t : ℝ) :
    ∃ U : ColumnCalc.End d p,
      ∀ (f : X d p) (g : Point d → ℂ), (f : Point d → ℂ) =ᵐ[volume] g →
      (U f : Point d → ℂ) =ᵐ[volume] avg μ g t := by
  obtain ⟨U, hU⟩ := weighted_young hp μ (fun y => t • y) (fun _ => 1)
    (by fun_prop) (integrable_const _)
  refine ⟨U, fun f g hfg => ?_⟩
  simpa only [one_mul, avg] using! hU f g hfg

private theorem scale_op (hp : 1 < p) (i : Index) (n : ℕ) (t : ℝ) :
    ∃ U : ColumnCalc.End i.d p,
      ∀ (f : X i.d p) (g : Point i.d → ℂ), (f : Point i.d → ℂ) =ᵐ[volume] g →
      (U f : Point i.d → ℂ) =ᵐ[volume] heatScale i n g t := by
  obtain ⟨U, hU⟩ := translation_op hp i.G.uniform t
  obtain ⟨V, hV⟩ := translation_op hp (scoreMeasure i.d 1) (t / 2 ^ n)
  exact ⟨V.comp U, fun f g hfg => hV (U f) _ (hU f g hfg)⟩

theorem increment_op (hp : 1 < p) (i : Index) (n : ℕ) (t : ℝ) :
    ∃ U : ColumnCalc.End i.d p,
      ∀ (f : X i.d p) (g : Point i.d → ℂ), (f : Point i.d → ℂ) =ᵐ[volume] g →
      (U f : Point i.d → ℂ) =ᵐ[volume] heatIncrement i n g t := by
  cases n with
  | zero => exact scale_op hp i 0 t
  | succ n =>
    obtain ⟨U, hU⟩ := scale_op hp i (n+1) t
    obtain ⟨V, hV⟩ := scale_op hp i n t
    refine ⟨U-V, fun f g hfg => ?_⟩
    exact (Lp.coeFn_sub (U f) (V f)).trans ((hU f g hfg).sub (hV f g hfg))

private def Identifies (L : ∀ i : Index, ℕ → ScaleFamily i) {i : Index} (n : ℕ) {S : Finset ℚ}
    (U : Radii S → ColumnCalc.End i.d p) : Prop :=
  ∀ (r : Radii S) (f : X i.d p) (g : Point i.d → ℂ), (f : Point i.d → ℂ) =ᵐ[volume] g →
      (U r f : Point i.d → ℂ) =ᵐ[volume] L i n g (r.val : ℝ)

private theorem identifies_agree {L : ∀ i : Index, ℕ → ScaleFamily i} {i : Index} {n : ℕ} {S : Finset ℚ}
    {U : Radii S → ColumnCalc.End i.d p} {V : Radii S → ColumnCalc.End i.d q}
    (hU : Identifies L (i := i) n U) (hV : Identifies L (i := i) n V) :
    AgreeOnIntersection U V := by
  intro r f g he
  exact (hU r f g he).trans (hV r g g EventuallyEq.rfl).symm

private theorem pi_of_scale {L : ∀ i : Index, ℕ → ScaleFamily i} {i : Index} {n : ℕ} {S : Finset ℚ} [Fintype (Radii S)]
    {U : Radii S → ColumnCalc.End i.d p} {K : ℝ} (hp : 1 < p)
    (hU : Identifies L (i := i) n U)
    (h : ScaleBound i (L i n) p K) : FiniteSupNormBound U K := by
  intro f
  have hf : MemLp (f : Point i.d → ℂ) (ENNReal.ofReal p) volume := by
    rw [← lpIndex_eq hp.le]
    exact Lp.memLp _
  obtain ⟨g, _, hn, hg⟩ := h _ hf S
  have he : ∀ᵐ x ∂volume, ∀ r : Radii S,
      U r f x = L i n f (r.val : ℝ) x :=
    ae_all_iff.mpr (fun r => hU r f f EventuallyEq.rfl)
  have he' : eLpNorm (fun x => fun j => U j f x) (lpIndex p) volume ≤
      eLpNorm g (lpIndex p) volume := by
    apply eLpNorm_mono_ae ((Measurable.of_eval fun j =>
      (Lp.stronglyMeasurable (U j f)).measurable).aestronglyMeasurable)
    filter_upwards [he, hg] with x hx hx'
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro r
    change ‖U r f x‖ ≤ ‖g x‖
    rw [hx, Real.norm_eq_abs]
    exact (hx' r).trans (le_abs_self _)
  refine he'.trans ?_
  conv_lhs => arg 2; rw [lpIndex_eq hp.le]
  conv_rhs => arg 2; arg 2; rw [lpIndex_eq hp.le]
  exact hn

private theorem radii_finite (S : Finset ℚ) : Finite (Radii S) :=
  Finite.of_injective (fun r : Radii S => (⟨r.val,r.property.1⟩ : S))
    (fun _ _ h => Subtype.ext (congrArg (fun r : S => r.val) h))

theorem scale_family_interpolation (h : FiniteRieszThorin)
    (L : ∀ i : Index, ℕ → ScaleFamily i)
    (realize : ∀ {p : ℝ}, 1 < p → ∀ (i : Index) (n : ℕ) (t : ℝ),
      ∃ U : ColumnCalc.End i.d p, ∀ (f : X i.d p) (g : Point i.d → ℂ),
        (f : Point i.d → ℂ) =ᵐ[volume] g → (U f : Point i.d → ℂ) =ᵐ[volume] L i n g t) :
    ∀ p q θ : ℝ, 1 < q → q < p → p < 2 → 0 < θ → θ < 1 →
      1 / p = (1 - θ) / 2 + θ / q → ∀ (i : Index) (j : ℕ) (A B : ℝ),
      0 < A → 0 < B → ScaleBound i (L i j) 2 A → ScaleBound i (L i j) q B →
      ScaleBound i (L i j) p (A ^ (1-θ) * B ^ θ) := by
  intro p q θ hq hqp hp₂ hθ hθ' heq i n A B hA hB h₂ h₁ f hf S
  have hp := hq.trans hqp
  let : Finite (Radii S) := radii_finite S
  let : Fintype (Radii S) := Fintype.ofFinite _
  choose U hU using fun r : Radii S => realize (p := 2) (by norm_num) i n (r.val : ℝ)
  choose V hV using fun r : Radii S => realize hq i n (r.val : ℝ)
  choose W hW using fun r : Radii S => realize hp i n (r.val : ℝ)
  have hU' : Identifies L (i := i) n U := hU
  have hV' : Identifies L (i := i) n V := hV
  have hW' : Identifies L (i := i) n W := hW
  have hw := h i.d (Radii S) p q θ hq hqp hp₂ hθ hθ' heq U V W
    (identifies_agree hU' hV') (identifies_agree hU' hW') (identifies_agree hV' hW')
    A B hA hB (pi_of_scale (by norm_num) hU' h₂) (pi_of_scale hq hV' h₁)
  have hf' : MemLp f (lpIndex p) volume := by rw [lpIndex_eq hp.le]; exact hf
  let F := hf'.toLp f
  let G := fun x => fun r => W r F x
  have hm : Measurable G := Measurable.of_eval fun r => (Lp.stronglyMeasurable _).measurable
  refine ⟨fun x => ‖G x‖, hm.norm.aestronglyMeasurable, ?_, ?_⟩
  · rw [eLpNorm_norm G hm.aestronglyMeasurable, ← lpIndex_eq hp.le, ← eLpNorm_congr_ae hf'.coeFn_toLp]
    exact hw F
  · have he : ∀ᵐ x ∂volume, ∀ r : Radii S,
        W r F x = L i n f (r.val : ℝ) x :=
      ae_all_iff.mpr (fun r => hW r F f hf'.coeFn_toLp)
    filter_upwards [he] with x hx
    intro r
    rw [← hx r]
    exact norm_le_pi_norm (G x) r

theorem scale_interpolation (h : FiniteRieszThorin) : ScaleInterpolation :=
  scale_family_interpolation h heatIncrement increment_op

end Unconditional
