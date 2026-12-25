module

public import Unconditional.Remainder
public import Unconditional.SectionFive
public import Unconditional.PiBoundTransfer
public import Unconditional.LambdaGradient

@[expose] public section

/-! Lemma 6.1 and Corollary 6.2 in the actual Lp spaces. The restriction
of a gradient of the Gaussian to chosen coordinates is estimated directly
by Bessel. The Riesz comparison is used only at the two ends of the proof. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset Bernoulli
open scoped ENNReal

variable {T : Rep} {d : ℕ} {q : ℝ}

theorem V.restrict {m : Arr d} {A : ℝ} (h : V T q univ m A) (s : Finset (Fin d)) :
    V T q s m A := by
  intro f
  refine le_trans ?_ (h f)
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne
  let g (j : Fin d) := T d q (m j) f
  let w (a : Finset (Fin d)) := fun j : a => g j.val
  apply eLpNorm_mono_ae (Lp.memLp (vectorLp (w s))).aestronglyMeasurable
  filter_upwards [(asVector_memLp (w s)).coeFn_toLp, (asVector_memLp (w univ)).coeFn_toLp]
    with x hx hy
  change ‖((asVector_memLp (w s)).toLp _) x‖ ≤ ‖((asVector_memLp (w univ)).toLp _) x‖
  rw [hx,hy,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  have he (a : Finset (Fin d)) : (∑ j : a, ‖asVector (w a) x j‖ ^ 2) =
      ∑ j ∈ a, ‖g j x‖ ^ 2 := sum_attach a (fun j => ‖g j x‖ ^ 2)
  rw [he,he]
  exact Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => sq_nonneg _))

theorem gradient_formula (i : Index) {R : ℝ} (hR : 0 < R) : GradientFormula i.G R := by
  intro j
  obtain ⟨hb,hf,_⟩ := gradient_fourier i.G i.iso hR j
  exact ⟨hb,hf⟩

theorem heat_composed (h : FourierFacts T) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, 2 ≤ q → ∀ i : Index, ∀ R : ℝ, 0 < R →
    ∀ s : Finset (Fin i.d), V T q s (fun j => grad (core i.G R) j * H s) B := by
  obtain ⟨B,hB,hgrad⟩ := heat_gradient h.action
  refine ⟨B,hB,?_⟩
  intro q hq i R hR s f
  let a := core i.G R
  let μ := i.G.uniform.prod (scoreMeasure i.d R)
  have hc : Weighted μ baseShift (fun _ => 1) a := by
    intro ξ
    simp only [one_mul]
    exact (gradient_fourier i.G i.iso hR ⟨0,i.hd⟩).2.2 ξ
  have ha : FiniteSymbol a := .kernel μ baseShift _ _ base_meas (integrable_const _) hc
  have hq' : 1 < q := by linarith
  have he (j : s) : T i.d q (grad a j.val * H s) f =
      T i.d q (grad (H s) j.val) (T i.d q a f) := by
    rw [← grad_mul, mul_comm, grad_mul, h.product hq' (finite_grad_H s j.property) ha]
  refine le_trans (le_of_eq (congrArg (fun v => ‖vectorLp v‖) (funext he))) ?_
  exact (hgrad q hq i.d s _).trans (mul_le_mul_of_nonneg_left
    (convolution_contraction h.action hq' base_meas hc f) hB.le)

theorem projection_estimate (h : KernelAction T) (hr : RotaStarrInputs) :
    ProjectionEstimate T := by
  intro q hq
  have hq' : 1 < q := by linarith
  obtain ⟨P,hP,hπ⟩ := pi_bound hr q hq'
  exact ⟨P,hP,pi_transfer h hq' hP hπ⟩

theorem smoothing_estimate (h : KernelAction T) (hb : DoubleSumInputs) :
    SmoothingEstimate T := by
  intro q hq
  obtain ⟨L,hL,hφ⟩ := smoothing_vector_bound hb q hq
  exact ⟨L,hL,fun d s t ht ht' => other_diag h (by linarith) s ht hL.le (hφ d s t ht ht')⟩

/-- The parameter gain in the second term is derived by interpolation. -/
theorem pi_composed (h : FourierFacts T) (hp : ProjectionEstimate T)
    (hl : SmoothingEstimate T) (hb : BoundarySquare (fun q => 2 ≤ q)) (hq : 2 ≤ q) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i : Index, ∀ R t : ℝ, 1 ≤ R → 0 < t → t ≤ 1 →
      ∀ M : ℝ, V T q univ (grad (core i.G R)) M →
      ∀ s : Finset (Fin i.d), V T q s (grad (core i.G R) * proj s)
        (A * Real.sqrt (t⁻¹ * Real.log (2*R)) + B * t ^ (2/(q-1)) * M) := by
  obtain ⟨K,hK,hk⟩ := scalar_khintchine q (by linarith)
  have hq' : 1 < q := by linarith
  obtain ⟨B,hB,hr⟩ := lambda_diagonal h finite_H hp hl hq hK
    (columnKh_of_khintchine hq'.le hK.le hk)
  obtain ⟨P,hP,hπ⟩ := hp q hq
  obtain ⟨C,hC,hb'⟩ := hb q hq
  refine ⟨C*P,B,mul_pos hC hP,hB,?_⟩
  intro i R t hR ht ht' M hm s
  have hg := gradient_formula i (zero_lt_one.trans_le hR)
  have hd := boundary_diag h hq' s ht (by positivity) hg (hb' i.d i.G i.iso s R t hR ht ht')
  rw [mul_right_comm C P]
  exact projected_gradient h finite_H hq' s ht (finite_grad hg)
    (by positivity) (by positivity) hd (hr i.d s t ht ht') (hπ i.d s) (hm.restrict s)

end Unconditional.ColumnCalc
