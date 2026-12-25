module

public import Unconditional.Second
public import Unconditional.Square
public import Unconditional.Randomization

@[expose] public section

/-! Section 6. Column multipliers act on the actual Lp spaces of coordinate
functions. A real-linear extension of the symbol map is used algebraically
only. No boundedness is required for an arbitrary symbol. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset Bernoulli
open scoped ENNReal

abbrev X (d : ℕ) (q : ℝ) := Lp ℂ (lpIndex q) (volume : Measure (Point d))
abbrev End (d : ℕ) (q : ℝ) := X d q →L[ℂ] X d q
abbrev Sym (d : ℕ) := Point d → ℂ
abbrev Arr (d : ℕ) := Fin d → Sym d
abbrev Rep := ∀ d : ℕ, ∀ q : ℝ, Sym d →ₗ[ℝ] End d q
variable {d : ℕ} {q : ℝ}

def V (T : Rep) (q : ℝ) (s : Finset (Fin d)) (m : Arr d) (K : ℝ) : Prop :=
  ∀ f : X d q, ‖vectorLp (fun j : s => T d q (m j.val) f)‖ ≤ K * ‖f‖

def Diag (T : Rep) (q : ℝ) (s : Finset (Fin d)) (m : Arr d) (K : ℝ) : Prop :=
  ∀ f : s → X d q, ‖vectorLp (fun j : s => T d q (m j.val) (f j))‖ ≤ K * ‖vectorLp f‖

def Kh (q K : ℝ) : Prop :=
  ∀ (d : ℕ) (s : Finset (Fin d)) (f : s → X d q), (∑ ε, ‖radSum f ε‖) ≤
    (Fintype.card (s → Bool) : ℝ) * K * ‖vectorLp f‖

variable {T : Rep} {s : Finset (Fin d)} {m n : Arr d} {A B : ℝ}

theorem V.diagonal (h : V T q s m A) (ha : 0 ≤ A) (hk : Kh q B) :
    Diag T q s m (B*A) :=
  diagonal_estimate (fun j : s => T d q (m j.val)) ha h (hk d s)

theorem V.add (h : V T q s m A) (h' : V T q s n B) : V T q s (m+n) (A+B) := by
  intro f
  simp only [Pi.add_apply, map_add, add_apply]
  rw [add_mul]
  exact (le_of_eq (congrArg norm (map_add vectorLp
    (fun j : s => T d q (m j.val) f) (fun j : s => T d q (n j.val) f)))).trans
    ((norm_add_le _ _).trans (add_le_add (h f) (h' f)))

theorem V.sub (h : V T q s m A) (h' : V T q s n B) : V T q s (m-n) (A+B) := by
  intro f
  simp only [Pi.sub_apply, map_sub, sub_apply]
  rw [add_mul]
  exact (le_of_eq (congrArg norm (map_sub vectorLp
    (fun j : s => T d q (m j.val) f) (fun j : s => T d q (n j.val) f)))).trans
    ((norm_sub_le _ _).trans (add_le_add (h f) (h' f)))

theorem V.congr (h : V T q s m A) (he : ∀ j ∈ s, m j = n j) : V T q s n A := by
  intro f
  have he' : (fun j : s => T d q (n j.val) f) = fun j : s => T d q (m j.val) f :=
    funext fun j => by rw [he _ j.property]
  rw [he']
  exact h f

theorem Diag.comp (h : Diag T q s m A) (ha : 0 ≤ A) (h' : V T q s n B)
    (hc : ∀ j ∈ s, ∀ f, T d q (m j * n j) f = T d q (m j) (T d q (n j) f)) :
    V T q s (m*n) (A*B) := by
  intro f
  have he : (fun j : s => T d q ((m*n) j.val) f) =
      fun j : s => T d q (m j.val) (T d q (n j.val) f) :=
    funext fun j => hc _ j.property f
  rw [he, mul_assoc]
  exact (h (fun j : s => T d q (n j.val) f)).trans (mul_le_mul_of_nonneg_left (h' f) ha)

/-- Identifying the norm in the actual Lp space with the square function.
This also allows individual representatives in the physical-space bounds. -/
theorem vector_norm (s : Finset (Fin d)) (hq : 1 ≤ q) (v : s → X d q) (f : Column d)
    (he : ∀ j : s, (v j : Point d → ℂ) =ᵐ[volume] f j.val) :
    ‖vectorLp v‖ = (eLpNorm (squareFn s f) (ENNReal.ofReal q) volume).toReal := by
  rw [Lp.norm_def]
  apply congrArg ENNReal.toReal
  rw [← lpIndex_eq hq]
  have hm : AEStronglyMeasurable (squareFn s f) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s fun j hj =>
        ((Lp.memLp (v ⟨j,hj⟩)).ae_eq (he ⟨j,hj⟩)).aestronglyMeasurable.norm.pow 2)
  apply eLpNorm_congr_norm_ae (Lp.memLp (vectorLp v)).aestronglyMeasurable hm
  filter_upwards [(asVector_memLp v).coeFn_toLp, ae_all_iff.mpr he] with x hx hx'
  change ‖((asVector_memLp v).toLp _) x‖ = _
  rw [hx, EuclideanSpace.norm_eq, Real.norm_eq_abs, squareFn, abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  rw [← Finset.sum_attach s (fun j => ‖f j x‖ ^ 2), ← univ_eq_attach]
  exact sum_congr rfl fun j _ => by
    change ‖v j x‖ ^ 2 = ‖f j.val x‖ ^ 2
    rw [hx' j]

theorem vector_finite (s : Finset (Fin d)) (hq : 1 ≤ q) (v : s → X d q) (f : Column d)
    (he : ∀ j : s, (v j : Point d → ℂ) =ᵐ[volume] f j.val) :
    eLpNorm (squareFn s f) (ENNReal.ofReal q) volume ≠ ⊤ := by
  rw [← lpIndex_eq hq]
  have hm : AEStronglyMeasurable (squareFn s f) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s fun j hj =>
        ((Lp.memLp (v ⟨j,hj⟩)).ae_eq (he ⟨j,hj⟩)).aestronglyMeasurable.norm.pow 2)
  have h : eLpNorm (squareFn s f) (lpIndex q) volume =
      eLpNorm (asVector v) (lpIndex q) volume := by
    apply eLpNorm_congr_norm_ae hm (asVector_memLp v).aestronglyMeasurable
    filter_upwards [ae_all_iff.mpr he] with x hx
    rw [EuclideanSpace.norm_eq, Real.norm_eq_abs, squareFn, abs_of_nonneg (Real.sqrt_nonneg _)]
    congr 1
    rw [← Finset.sum_attach s (fun j => ‖f j x‖ ^ 2), ← univ_eq_attach]
    exact sum_congr rfl fun j _ => by
      change ‖f j.val x‖ ^ 2 = ‖v j x‖ ^ 2
      rw [hx j]
  rw [h]
  exact (asVector_memLp v).eLpNorm_lt_top.ne

theorem diag_from_columns (hq : 1 ≤ q) (ha : 0 ≤ A)
    {U : Column d → Column d} (h : colBound s q A U)
    (ht : ∀ f : Column d, ∀ g : s → X d q,
      (∀ j : s, (g j : Point d → ℂ) =ᵐ[volume] f j.val) →
        ∀ j : s, (T d q (m j.val) (g j) : Point d → ℂ) =ᵐ[volume] U f j.val) :
    Diag T q s m A := by
  classical
  intro g
  let f : Column d := fun j => if hj : j ∈ s then (g ⟨j,hj⟩ : Point d → ℂ) else 0
  have he : ∀ j : s, (g j : Point d → ℂ) =ᵐ[volume] f j.val :=
    fun j => by simp [f,j.property]
  have hf : ∀ j ∈ s, MemLp (f j) (ENNReal.ofReal q) volume := by
    intro j hj
    rw [← lpIndex_eq hq]
    exact (Lp.memLp (g ⟨j,hj⟩)).ae_eq (he ⟨j,hj⟩)
  rw [vector_norm s hq _ (U f) (ht f g he), vector_norm s hq g f he]
  have ha' := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (vector_finite s hq g f he)
    (a := ENNReal.ofReal A)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using
    ENNReal.toReal_mono ha' (h f hf).2

end Unconditional.ColumnCalc
