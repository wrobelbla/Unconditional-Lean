module

public import Unconditional.ColumnKernel

@[expose] public section

/-! The two estimates for Λ in §6, including the interpolation exponent,
and the diagonal step for the remainder. -/

noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset Bernoulli
open scoped ENNReal

variable {T : Rep} {d : ℕ} {q : ℝ}

def ProjectionEstimate (T : Rep) : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) (s : Finset (Fin d)), V T q s (proj s) A

def SmoothingEstimate (T : Rep) : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ),
    0 < t → t ≤ 1 → Diag T q s (other s t) A

def FiniteHeat : Prop := ∀ {d : ℕ} (s : Finset (Fin d)), FiniteSymbol (H s)

theorem finite_proj (hf : FiniteHeat) {s : Finset (Fin d)} {j : Fin d} (hj : j ∈ s) :
    FiniteSymbol (proj s j) := by
  rw [proj_eq hj]
  exact (hf _).sub (hf _)

theorem finite_remainder (hf : FiniteHeat) {s : Finset (Fin d)} {t : ℝ}
    (ht : 0 < t) (j : Fin d) (hj : j ∈ s) : FiniteSymbol (remainder s t j) :=
  (finite_proj hf hj).sub ((finite_other s ht j).mul (finite_proj hf hj))

theorem lambda_diagonal (h : FourierFacts T) (hf : FiniteHeat) (hp : ProjectionEstimate T)
    (hl : SmoothingEstimate T) (hq : 2 ≤ q) {K : ℝ} (hK : 0 < K) (hk : Kh q K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
      Diag T q s (remainder s t) (B * t ^ (2/(q-1))) := by
  obtain ⟨A,hA,h₂⟩ := remainder_L2
  obtain ⟨P,hP,hπ⟩ := hp (2*q) (by linarith)
  obtain ⟨L,hL,hφ⟩ := hl (2*q) (by linarith)
  let C := P + L * P
  have hC : 0 < C := by unfold C; positivity
  let w := 1 / (q - 1)
  refine ⟨K * (A^w * C^(1-w)),by positivity,?_⟩
  intro d s t ht ht'
  have hm := finite_remainder hf (s := s) ht
  have h₂' := h.plancherel s _ (by positivity : 0 < A * t^2) hm (h₂ d s t ht ht')
  have hπ' := hπ d s
  have hv : V T (2*q) s (remainder s t) C :=
    hπ'.sub ((hφ d s t ht ht').comp hL.le hπ' (fun j hj =>
      h.product (by linarith) (finite_other s ht j) (finite_proj hf hj)))
  obtain ⟨hw,hw',he,hpow⟩ := lambda_interpolation (B := C) hq ht.le hA.le
  have hv' := h.interpolation s _ hm hq (by linarith : q < 2*q) hw hw' he
    (by positivity) hC h₂' hv
  rw [hpow] at hv'
  rw [mul_assoc]
  exact hv'.diagonal (by positivity) hk

theorem finite_lazy (hf : FiniteHeat) (i : Index) (v : ℝ) :
    FiniteSymbol (lazyHeat i v) := by
  let a := fun j : Fin i.d => (1 : Sym i.d) - v • (1 - H {j})
  have he : lazyHeat i v = ∏ j, a j := by
    funext ξ
    change (↑(P univ v (coordHeat i) ξ) : ℂ) = _
    rw [heat_product_eq]
    simp only [splitSymbol, heatGap, Complex.ofReal_prod, Finset.prod_apply]
    apply prod_congr rfl
    intro j _
    simp [a, H_apply, Complex.real_smul]
  rw [he]
  have aux (s : Finset (Fin i.d)) : FiniteSymbol (∏ j ∈ s, a j) := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty]; exact .one
    | @insert j s hj ih =>
      rw [prod_insert hj]
      exact .mul (.sub .one (.smul _ (.sub .one (hf _)))) ih
  exact aux _

theorem grad_mul (a b : Sym d) (j : Fin d) :
    grad (a*b) j = grad a j * b := by
  funext ξ
  simp only [grad, Pi.mul_apply, mul_assoc]

theorem split_gradient (s : Finset (Fin d)) (t : ℝ) (g : Arr d) :
    (other s t * g) * proj s + remainder s t * g = g * proj s := by
  unfold remainder
  ring

theorem projected_gradient (h : FourierFacts T) (hf : FiniteHeat) (hq : 1 < q)
    (s : Finset (Fin d)) {t : ℝ} (ht : 0 < t) {g : Arr d} (hg : ∀ j, FiniteSymbol (g j))
    {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : Diag T q s (other s t * g) A) (hr : Diag T q s (remainder s t) B)
    (hp : V T q s (proj s) C) (hgrad : V T q s g D) :
    V T q s (g * proj s) (A*C + B*D) := by
  rw [← split_gradient s t g]
  exact (hb.comp hA hp (fun j hj => h.product hq ((finite_other s ht j).mul (hg j))
    (finite_proj hf hj))).add (hr.comp hB hgrad fun j hj =>
      h.product hq (finite_remainder hf ht j hj) (hg j))

end Unconditional.ColumnCalc
