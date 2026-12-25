module

public import Unconditional.Square
public import Unconditional.Randomization

@[expose] public section

/-! Diagonal transfer for the Gaussian columns in §5.
An explicit average of sign conjugates extracts the diagonal, before any
coordinate smoothing. The second application is then exactly the first
inequality of Corollary 5.5. -/
noncomputable section
namespace Unconditional
open Finset MeasureTheory
open scoped ENNReal ComplexConjugate

variable {d : ℕ}

def otherSmooth (s : Finset (Fin d)) (t : ℝ) (f : Column d) : Column d :=
  fun i => smoothOther (s.erase i) t (f i)

def OtherSmoothBound (q A : ℝ) : Prop :=
  ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
    colBound s q A (fun f i => smoothOther (s.erase i) t (f i))

def LongColumnBound (q A : ℝ) : Prop :=
  ∀ (d : ℕ) (G : Body d), Isotropic G → ∀ (s : Finset (Fin d)) (R t h : ℝ),
    1 ≤ R → 0 < t → t ≤ 1 → 0 < h → h ≤ 1 →
    colBound s q (A * Real.sqrt (t⁻¹ * Real.log (2/h))) (longColumn s G R t h)

def signCombination (s : Finset (Fin d)) (f : Column d) (ε : Fin d → Bool) : Point d → ℂ :=
  ∑ j ∈ s, radSign ε j • f j

/-- Integrated upper Khintchine inequality in first moment form. -/
def SignBound (q C : ℝ) : Prop :=
  ∀ (d : ℕ) (s : Finset (Fin d)) (f : Column d),
    (∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) →
      (∑ ε : Fin d → Bool, eLpNorm (signCombination s f ε) (ENNReal.ofReal q) volume) ≤
        (Fintype.card (Fin d → Bool) : ℝ≥0∞) * ENNReal.ofReal C *
          eLpNorm (squareFn s f) (ENNReal.ofReal q) volume

private theorem sign_mem {q : ℝ} {s : Finset (Fin d)} {f : Column d}
    (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) (ε : Fin d → Bool) :
    MemLp (signCombination s f ε) (ENNReal.ofReal q) volume := by
  exact (memLp_finsetSum' s (f := fun i => radSign ε i • f i)
      (fun i hi => (hf i hi).const_smul _))

private theorem sign_extract (s : Finset (Fin d)) (f : Column d) {i : Fin d}
    (hi : i ∈ s) (x : Point d) :
    (∑ ε : Fin d → Bool, radSign ε i * signCombination s f ε x) =
      (Fintype.card (Fin d → Bool) : ℂ) * f i x := by
  simp only [signCombination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← mul_assoc]
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · have hs (ε : Fin d → Bool) : radSign ε i * radSign ε i = 1 := by
      cases h : ε i <;> simp [radSign, h]
    simp [hs]
  · intro j _ hji
    rw [← sum_mul, radSign_cancel hji.symm, zero_mul]

private theorem coord_meas (G : Body d) (R : ℝ) (b : Column d) {i : Fin d}
    (hb : MemLp (coeffProd b (score R) i) 2 (G.uniform.prod (scoreMeasure d R)))
    {q : ℝ} (hq : 0 < q) {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    AEStronglyMeasurable (derivativeColumn G R b f i) volume := by
  have hu : Measurable (fun ω : Point d × Point d => ω.1 + ω.2) :=
    measurable_fst.add measurable_snd
  have hF := (random_translation (μ := G.uniform.prod (scoreMeasure d R)) hq hf hu).1.aestronglyMeasurable
  have hu' : AEStronglyMeasurable (fun z : Point d × Point d × Point d =>
      conj (coeffProd b (score R) i z.2)) (volume.prod (G.uniform.prod (scoreMeasure d R))) :=
    Complex.continuous_conj.comp_aestronglyMeasurable hb.aestronglyMeasurable.comp_snd
  exact (hu'.mul hF).integral_prod_right'

private theorem scalar_le_square (s : Finset (Fin d)) (f : Column d) {i : Fin d}
    (hi : i ∈ s) (x : Point d) : ‖f i x‖ ≤ squareFn s f x := by
  have h := Real.sqrt_le_sqrt (single_le_sum
    (f := fun j => ‖f j x‖ ^ 2) (fun _ _ => sq_nonneg _) hi)
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

private theorem coord_integrable (G : Body d) (R : ℝ) (b : Column d) {i : Fin d}
    (hb : MemLp (coeffProd b (score R) i) 2 (G.uniform.prod (scoreMeasure d R)))
    {q : ℝ} (hq : 2 ≤ q) {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    ∀ᵐ x ∂volume, Integrable (fun ω => conj (coeffProd b (score R) i ω) *
      f (x - (ω.1 + ω.2))) (G.uniform.prod (scoreMeasure d R)) := by
  have hu : Measurable (fun ω : Point d × Point d => ω.1 + ω.2) :=
    measurable_fst.add measurable_snd
  have hp0 : 0 < q := by linarith
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  have hF := (random_translation (μ := G.uniform.prod (scoreMeasure d R)) hp0 hf hu).1
  have hc : MemLp (fun ω => conj (coeffProd b (score R) i ω)) 2
      (G.uniform.prod (scoreMeasure d R)) :=
    hb.mono (Complex.continuous_conj.comp_aestronglyMeasurable hb.aestronglyMeasurable)
      (ae_of_all _ fun _ => by simp)
  filter_upwards [memLp_slices_ae hp0 hF] with x hx
  exact hc.integrable_mul (hx.mono_exponent hp')

private theorem integral_extract (G : Body d) (R : ℝ) (b : Column d) {i : Fin d}
    (hb : MemLp (coeffProd b (score R) i) 2 (G.uniform.prod (scoreMeasure d R)))
    {q : ℝ} (hq : 2 ≤ q) {s : Finset (Fin d)} (hi : i ∈ s) {f : Column d}
    (hf : ∀ j ∈ s, MemLp (f j) (ENNReal.ofReal q) volume) :
    ∀ᵐ x ∂volume, (∑ ε : Fin d → Bool, radSign ε i *
      derivativeColumn G R b (signCombination s f ε) i x) =
      (Fintype.card (Fin d → Bool) : ℂ) * derivativeColumn G R b (f i) i x := by
  filter_upwards [ae_all_iff.mpr (fun ε =>
    coord_integrable G R b hb hq (sign_mem hf ε))] with x hx
  let g := fun (ε : Fin d → Bool) (ω : Point d × Point d) =>
    radSign ε i * (conj (coeffProd b (score R) i ω) *
      signCombination s f ε (x - (ω.1 + ω.2)))
  have hg (ε) : Integrable (g ε) (G.uniform.prod (scoreMeasure d R)) :=
    (hx ε).const_mul _
  have he (ω) : (∑ ε, g ε ω) = (Fintype.card (Fin d → Bool) : ℂ) *
      (conj (coeffProd b (score R) i ω) * f i (x - (ω.1 + ω.2))) := by
    unfold g
    simp_rw [mul_left_comm (radSign _ i) (conj _)]
    rw [← mul_sum, sign_extract s f hi, mul_left_comm]
  unfold derivativeColumn
  have hsum := integral_finsetSum univ (f := g) (fun ε _ => hg ε)
  simp_rw [he] at hsum
  unfold g at hsum
  simp_rw [integral_const_mul] at hsum
  exact hsum.symm


private theorem extract_tri (s : Finset (Fin d)) (x : Point d) (v : Column d)
    (w : (Fin d → Bool) → Column d)
    (h : ∀ i ∈ s, (∑ ε, radSign ε i * w ε i x) =
      (Fintype.card (Fin d → Bool) : ℂ) * v i x) :
    ‖((Fintype.card (Fin d → Bool) : ℝ) • squareFn s v) x‖ ≤
      (∑ ε, squareFn s (w ε)) x := by
  let V : EuclideanSpace ℂ s := WithLp.toLp 2 (fun i : s => v i x)
  let W (ε : Fin d → Bool) : EuclideanSpace ℂ s := WithLp.toLp 2 (fun i : s => radSign ε i.val * w ε i x)
  let N := Fintype.card (Fin d → Bool)
  have he : (N : ℂ) • V = ∑ ε, W ε := by
    refine PiLp.ext (fun i => ?_)
    change (N : ℂ) * v i x = (EuclideanSpace.proj i : EuclideanSpace ℂ s →L[ℂ] ℂ) (∑ ε, W ε)
    rw [map_sum]
    exact (h i i.property).symm
  have hn (ε) : ‖W ε‖ = squareFn s (w ε) x := by
    rw [EuclideanSpace.norm_eq, squareFn, ← sum_attach s (fun i => ‖w ε i x‖ ^ 2)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    change ‖radSign ε i.val * w ε i x‖ ^ 2 = ‖w ε i x‖ ^ 2
    rw [norm_mul, norm_radSign, one_mul]
  have hv : ‖(N : ℂ) • V‖ = (N : ℝ) * squareFn s v x := by
    rw [norm_smul, Complex.norm_natCast, EuclideanSpace.norm_eq, squareFn,
      ← sum_attach s (fun i => ‖v i x‖ ^ 2)]
    rfl
  have hnn : 0 ≤ squareFn s v x := Real.sqrt_nonneg _
  change ‖(N : ℝ) * squareFn s v x‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn), Finset.sum_apply, ← hv, he]
  exact (norm_sum_le _ W).trans_eq (sum_congr rfl fun ε _ => hn ε)

def rawDiagonal (G : Body d) (R : ℝ) (b f : Column d) : Column d :=
  fun i => derivativeColumn G R b (f i) i

set_option maxHeartbeats 700000 in
/-- Lemma 2.1 for the specific integral operators of §5, on arbitrary
representatives of Lᵖ. The cancellation is integrated for almost every x. -/
theorem derivative_diagonal (G : Body d) {s : Finset (Fin d)} {R : ℝ} (b : Column d)
    {q C K : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C) (hKh : SignBound q C)
    (hb : ∀ i ∈ s, MemLp (b i) 2 G.uniform)
    (hcommon : ∀ f, MemLp f (ENNReal.ofReal q) volume →
        let V := squareFn s (derivativeColumn G R b f)
        AEStronglyMeasurable V volume ∧
        eLpNorm V (ENNReal.ofReal q) volume ≤ ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal q) volume)
    {f : Column d} (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) volume) :
    (∀ i ∈ s, MemLp (rawDiagonal G R b f i) (ENNReal.ofReal q) volume) ∧
    eLpNorm (squareFn s (rawDiagonal G R b f)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (C * K) * eLpNorm (squareFn s f) (ENNReal.ofReal q) volume := by
  let v := rawDiagonal G R b f
  let w := fun ε => derivativeColumn G R b (signCombination s f ε)
  let N := Fintype.card (Fin d → Bool)
  have hc := (coeffProd_orthogonal (ν := scoreMeasure d R) s b (score R) hb
    (fun i _ => score_memLp R i)
    (fun i _ j _ hij => score_orthogonal R hij)).1
  have hv : ∀ i ∈ s, MemLp (v i) (ENNReal.ofReal q) volume := by
    intro i hi
    obtain ⟨_, hn⟩ := hcommon (f i) (hf i hi)
    have hV : MemLp (squareFn s (derivativeColumn G R b (f i))) (ENNReal.ofReal q) volume :=
      hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf i hi).eLpNorm_lt_top)
    exact hV.mono' (coord_meas G R b (hc i hi) (by linarith) (hf i hi))
      (ae_of_all _ (scalar_le_square s (derivativeColumn G R b (f i)) hi))
  refine ⟨hv, ?_⟩
  · have hh : ∀ᵐ x ∂volume, ∀ i ∈ s, (∑ ε, radSign ε i * w ε i x) = (N : ℂ) * v i x :=
      (ae_ball_iff s.countable_toSet).mpr (fun i hi =>
        integral_extract G R b (hc i hi) hq hi hf)
    have hnn : (N : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := Fin d → Bool)).ne'
    apply (ENNReal.mul_le_mul_iff_right hnn (by simp)).mp
    have hident : (N : ℝ≥0∞) * eLpNorm (squareFn s v) (ENNReal.ofReal q) volume =
        eLpNorm ((N : ℝ) • squareFn s v) (ENNReal.ofReal q) volume := by
      rw [eLpNorm_const_smul, ← ofReal_norm,
        Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hident]
    have hm : AEStronglyMeasurable (squareFn s v) volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum s fun i hi => (hv i hi).aestronglyMeasurable.norm.pow 2)
    refine le_trans (eLpNorm_mono_ae_real (g := ∑ ε, squareFn s (w ε))
      (hm.const_smul (N : ℝ)) (hh.mono fun x hx => extract_tri s x v w hx)) ?_
    have hcomb (ε) := hcommon _ (sign_mem hf ε)
    refine le_trans (eLpNorm_sum_le (f := fun ε => squareFn s (w ε))
      (ENNReal.one_le_ofReal.mpr (by linarith))) ?_
    refine le_trans (sum_le_sum (fun ε _ => (hcomb ε).2)) ?_
    rw [← mul_sum, ENNReal.ofReal_mul hC]
    refine (mul_le_mul_of_nonneg_left (hKh d s f hf) bot_le).trans_eq ?_
    unfold N
    ac_rfl


theorem diagonal_smooth (G : Body d) {s : Finset (Fin d)} {R t : ℝ} (b : Column d)
    {q B C K : ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : 0 < t) (ht' : t ≤ 1) (hL : OtherSmoothBound q B) (hKh : SignBound q C)
    (hb : ∀ i ∈ s, MemLp (b i) 2 G.uniform)
    (hcommon : ∀ f, MemLp f (ENNReal.ofReal q) volume →
        let V := squareFn s (derivativeColumn G R b f)
        AEStronglyMeasurable V volume ∧
        eLpNorm V (ENNReal.ofReal q) volume ≤ ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal q) volume) :
    colBound s q (B * C * K) (diagonalColumn s G R t b) := by
  intro f hf
  obtain ⟨hm, hn⟩ := derivative_diagonal G b hq hC hKh hb hcommon hf
  obtain ⟨hm', hn'⟩ := hL d s t ht ht' (rawDiagonal G R b f) hm
  refine ⟨hm', hn'.trans ((mul_le_mul_of_nonneg_left hn bot_le).trans_eq ?_)⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul hB, ← mul_assoc]

/-- §5, first part of Corollary 5.5 plus the upper Khintchine inequality
suffice for the diagonal transfer in the proof of Theorem 5.1. -/
theorem vectorInputs_of_smoothing {q A B C : ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hL : OtherSmoothBound q B) (hKh : SignBound q C)
    (hLong : LongColumnBound q A) : VectorInputs q A (B * C) := by
  intro d G hG s R t h hR ht ht' hh hh'
  refine ⟨?_, hLong d G hG s R t h hR ht ht' hh hh', ?_⟩
  · intro f hf
    let b : Column d := fun _ _ => 1
    have h₁ : ∀ i ∈ s, MemLp (b i) 2 G.uniform := fun _ _ => memLp_const _
    have h₂ : ∀ i ∈ s, MemLp (b i) 2 G.uniform ∧
        (∫ x, ‖b i x‖ ^ 2 ∂G.uniform) ≤ (1 : ℝ) ^ 2 := by
      intro i hi
      exact ⟨h₁ i hi, by simp [b]⟩
    exact (diagonal_smooth (s := s) (R := R) (K := 1 * (scoreConstant * R)) G b
      hq hB hC ht ht' hL hKh h₁ (fun g hg => gaussian_derivative_bound s G b
        zero_le_one hq (zero_lt_one.trans_le hR) h₂ hg) f hf).1
  · intro K _ hcom
    refine diagonal_smooth G (shortCoeff G h) hq hB hC ht ht' hL hKh ?_ hcom
    intro i _
    exact (memLp_const (1 : ℂ)).indicator
      (measurableSet_lt (G.halfLength_measurable i) measurable_const).nullMeasurableSet

end Unconditional
