module

public import Unconditional.Square
public import Unconditional.Martingale

@[expose] public section

/-!
# Proposition 2.3 for coordinate Gaussian convolutions

The difference of the two actual heat kernels defines each coordinate.
The input for this argument is the simultaneous Rota–Starr dilation with
the two martingale inequalities, all in Bochner Lᵖ. We identify the result
with the pointwise square function used in Sections 5 and 6.
-/
noncomputable section
namespace Unconditional
open Finset MeasureTheory Martingale
open scoped ENNReal

variable {d : ℕ}

def heatOn (s : Finset (Fin d)) (f : Point d → ℂ) (x : Point d) : ℂ :=
  ∫ z, f (x - (fun i => if i ∈ s then z i else 0)) ∂(scoreMeasure d 1)

def piColumn (s : Finset (Fin d)) (f : Point d → ℂ) : Column d :=
  fun i => heatOn (s.erase i) f - heatOn s f

def PiBound (q C : ℝ) : Prop :=
  ∀ (d : ℕ) (s : Finset (Fin d)) (f : Point d → ℂ), MemLp f (ENNReal.ofReal q) volume →
  (∀ i ∈ s, MemLp (piColumn s f i) (ENNReal.ofReal q) volume) ∧
  AEStronglyMeasurable (squareFn s (piColumn s f)) volume ∧
  eLpNorm (squareFn s (piColumn s f)) (ENNReal.ofReal q) volume ≤
    ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume

abbrev HeatLp (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (Point d))

/-- The factorisation theorem is used simultaneously for all coordinate
subsets. The Stein and martingale hypotheses concern towers of conditional
expectations on the dilation space, with constants uniform in that space. -/
def RotaStarrInputs : Prop :=
  ∀ q : ℝ, ∀ hq : 1 < q,
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  let p := ENNReal.ofReal q
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ d : ℕ,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (H : Finset (Fin d) → Module.End ℝ (HeatLp d p))
      (P : Finset (Fin d) → Module.End ℝ (Lp ℂ p ν))
      (U : HeatLp d p →ₗ[ℝ] Lp ℂ p ν) (S : Lp ℂ p ν →ₗ[ℝ] HeatLp d p),
      (∀ s (f : Point d → ℂ) (hf : MemLp f p volume),
        ⇑(H s (hf.toLp f)) =ᵐ[volume] heatOn s f) ∧
      Dilation H P U S ∧ ∀ s : Finset (Fin d),
      (∀ g : s → Lp ℂ p ν, vectorLpNorm s (fun i => S (g i)) ≤ vectorLpNorm s g) ∧
      SteinEstimate P s (vectorLpNorm s) A ∧ DifferenceEstimate P s (vectorLpNorm s) B

private theorem finiteLpSum {α ι V : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] {p : ℝ≥0∞} (I : Finset ι) (G : ι → Lp V p μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ I, G i) x = ∑ i ∈ I, G i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty, Pi.zero_apply] using! (Lp.coeFn_zero V p μ)
  | @insert i t hi ih =>
    filter_upwards [ih, Lp.coeFn_add (G i) (∑ j ∈ t, G j)] with x hx h
    rw [sum_insert hi, h, Pi.add_apply, hx, sum_insert hi]

private theorem coordinateSum {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (j : ι) :
    (∑ i, (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single i (1 : ℂ))) (a i)) j = a j := by
  change (EuclideanSpace.proj j : EuclideanSpace ℂ ι →L[ℂ] ℂ)
    (∑ i, (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single i (1 : ℂ))) (a i)) = a j
  rw [map_sum]
  change ∑ i, (a i • EuclideanSpace.single i (1 : ℂ)) j = a j
  simp [PiLp.smul_apply, PiLp.single_apply]

private theorem bundled_norm {ι : Type} [LinearOrder ι] {X : Type}
    [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ι) (a : s → Lp ℂ p μ) :
    let v := ∑ i : s, (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single i (1 : ℂ))).compLp (a i)
    ∀ᵐ x ∂μ, ∀ j : s, v x j = a j x := by
  intro v
  let T (i : s) := ContinuousLinearMap.toSpanSingleton ℂ
    (EuclideanSpace.single i (1 : ℂ))
  have hc : ∀ᵐ x ∂μ, ∀ i : s, ((T i).compLp (a i)) x = T i (a i x) :=
    ae_all_iff.mpr fun i => (T i).coeFn_compLp (a i)
  filter_upwards [finiteLpSum univ (fun i => (T i).compLp (a i)), hc] with x hx h₁
  intro j
  change (∑ i : s, (T i).compLp (a i)) x j = _
  rw [hx, sum_congr rfl (fun i _ => h₁ i)]
  exact coordinateSum (fun i => a i x) j

private theorem bundled_eLpNorm {ι : Type} [LinearOrder ι] {X : Type}
    [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ι) (a : s → Lp ℂ p μ) (b : X → ℝ)
    (hb : ∀ᵐ x ∂μ, b x = Real.sqrt (∑ i : s, ‖a i x‖ ^ 2)) :
    AEStronglyMeasurable b μ ∧ eLpNorm b p μ = ENNReal.ofReal (vectorLpNorm s a) := by
  let v := ∑ i : s, (ContinuousLinearMap.toSpanSingleton ℂ
    (EuclideanSpace.single i (1 : ℂ))).compLp (a i)
  have he : (fun x => ‖v x‖) =ᵐ[μ] b := by
    filter_upwards [bundled_norm s a, hb] with x hx hx'
    rw [EuclideanSpace.norm_eq, hx']
    exact congrArg Real.sqrt (sum_congr rfl fun i _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hx i))
  refine ⟨(Lp.memLp v).aestronglyMeasurable.norm.congr he, ?_⟩
  rw [← eLpNorm_congr_ae he, eLpNorm_norm _ (Lp.memLp v).aestronglyMeasurable]
  change eLpNorm v p μ = ENNReal.ofReal ‖v‖
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)]

theorem squareFn_of_lp_column {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset (Fin d)) (a : s → HeatLp d p) (f : Column d)
    (ha : ∀ i : s, ⇑(a i) =ᵐ[volume] f i.val) :
    AEStronglyMeasurable (squareFn s f) volume ∧
    eLpNorm (squareFn s f) p volume = ENNReal.ofReal (vectorLpNorm s a) := by
  apply bundled_eLpNorm s a
  filter_upwards [ae_all_iff.mpr ha] with x hx
  rw [squareFn, ← Finset.sum_attach s, ← univ_eq_attach]
  exact congrArg Real.sqrt (sum_congr rfl fun i _ =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) (hx i).symm)

set_option maxHeartbeats 1100000 in
theorem pi_bound (h : RotaStarrInputs) : ∀ q : ℝ, 1 < q → ∃ C : ℝ, 0 < C ∧ PiBound q C := by
  intro q hq
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨A, B, hA, hB, h⟩ := h q hq
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro d s f hf
  obtain ⟨Ω, m, ν, H, P, U, S, hH, hd, hm⟩ := h d
  obtain ⟨hs, hstein, hmart⟩ := hm s
  let g := hf.toLp f
  let a := fun i : s => splitOp H s i.val g
  have ha (i : s) : ⇑(a i) =ᵐ[volume] piColumn s f i.val := by
    dsimp only [a, g, piColumn]
    rw [splitOp_eq_sub hd.heat_insert i.property, LinearMap.sub_apply]
    have hei : @Finset.erase (Fin d) (fun a b => LinearOrder.toDecidableEq a b) s i.val =
        s.erase i.val := by
      exact congrArg (fun I : DecidableEq (Fin d) => @Finset.erase (Fin d) I s i.val)
        (Subsingleton.elim _ _)
    rw [hei]
    exact (Lp.coeFn_sub (H (s.erase i.val) (hf.toLp f)) (H s (hf.toLp f))).trans
      ((hH (s.erase i.val) f hf).sub (hH s f hf))
  obtain ⟨hm', he⟩ := squareFn_of_lp_column s a (piColumn s f) ha
  refine ⟨fun i hi => (Lp.memLp (a ⟨i,hi⟩)).ae_eq (ha ⟨i,hi⟩), hm', ?_⟩
  rw [he]
  have hx := splitting_square_lp hd s hs hA.le hB.le hstein hmart g
  refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
  dsimp only [g]
  rw [ENNReal.ofReal_mul (mul_pos hA hB).le, Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]

end Unconditional
