module

public import Unconditional.ColumnCalc
public import Unconditional.Lambda

@[expose] public section

noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset Bernoulli
open scoped ENNReal

variable {d : ℕ} {q : ℝ} {T : Rep} {A B : ℝ}

def emb : (Point d → ℝ) →ₗ[ℝ] Sym d where
  toFun g x := (g x : ℂ)
  map_add' _ _ := by ext x : 1; simp
  map_smul' _ _ := by ext x : 1; simp [Complex.real_smul]

def H (s : Finset (Fin d)) : Sym d :=
  emb (heat (fun j (ξ : Point d) => Real.exp (-Real.pi * ξ j ^ 2)) s)

def proj (s : Finset (Fin d)) : Arr d :=
  fun j => emb (piSplit (fun j (ξ : Point d) => Real.exp (-Real.pi * ξ j ^ 2)) j s)

def other (s : Finset (Fin d)) (t : ℝ) : Arr d :=
  fun j ξ => ↑(∏ k ∈ s.erase j, φhat (t * ξ k))

def remainder (s : Finset (Fin d)) (t : ℝ) : Arr d :=
  proj s - other s t * proj s

theorem H_apply (s : Finset (Fin d)) (ξ : Point d) :
    H s ξ = ↑(∏ j ∈ s, Real.exp (-Real.pi * ξ j ^ 2)) := by
  simp [H, emb, heat, Finset.prod_apply]

theorem proj_apply (s : Finset (Fin d)) (j : Fin d) (ξ : Point d) :
    proj s j ξ = ↑((1 - Real.exp (-Real.pi * ξ j ^ 2)) *
      ∏ k ∈ s.erase j, Real.exp (-Real.pi * ξ k ^ 2)) := by
  simp [proj, emb, piSplit, heat, Finset.prod_apply]

theorem proj_eq {s : Finset (Fin d)} {j : Fin d} (hj : j ∈ s) :
    proj s j = H (s.erase j) - H s := by
  ext ξ : 1
  rw [Pi.sub_apply, proj_apply, H_apply, H_apply,
    ← mul_prod_erase s (fun k => Real.exp (-Real.pi * ξ k ^ 2)) hj]
  push_cast
  ring

theorem remainder_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
      ∀ ξ : Point d, ∑ j ∈ s, ‖remainder s t j ξ‖ ^ 2 ≤ (C * t ^ 2) ^ 2 := by
  obtain ⟨C, hC, h⟩ := lambda_symbol_bound
  refine ⟨C,hC,fun d s t ht ht' ξ => le_trans (le_of_eq ?_) (h s t ht ht' ξ)⟩
  apply sum_congr rfl
  intro j _
  simp only [remainder, Pi.sub_apply, Pi.mul_apply, proj_apply, other]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← one_sub_mul, Complex.norm_real]

private theorem extend_norm (s : Finset (Fin d)) (g : Fin d → X d q) :
    ‖vectorLp (∑ j ∈ s, Pi.single j (g j))‖ =
      ‖vectorLp (fun j : s => g j.val)‖ := by
  have he : (∑ j ∈ s, Pi.single j (g j)) = fun i => if i ∈ s then g i else 0 := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ s
    · rw [sum_eq_single_of_mem i hi]
      · simp [hi]
      intro k _ hki
      simp [Pi.single_eq_of_ne hki.symm]
    · rw [ite_eq_right hi]
      exact sum_eq_zero fun j hj => Pi.single_eq_of_ne (show i ≠ j from fun e => hi (e ▸ hj)) _
  rw [he, Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  let w : Fin d → X d q := fun i => if i ∈ s then g i else 0
  apply eLpNorm_congr_norm_ae (Lp.memLp (vectorLp w)).aestronglyMeasurable
    (Lp.memLp (vectorLp (fun j : s => g j.val))).aestronglyMeasurable
  filter_upwards [(asVector_memLp w).coeFn_toLp,
    (asVector_memLp (fun j : s => g j.val)).coeFn_toLp] with x hx hy
  change ‖((asVector_memLp w).toLp _) x‖ =
    ‖((asVector_memLp (fun j : s => g j.val)).toLp _) x‖
  rw [hx, hy, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  change (∑ j, ‖w j x‖ ^ 2) = ∑ j : s, ‖g j.val x‖ ^ 2
  rw [← sum_subset (subset_univ s) (f := fun j => ‖w j x‖ ^ 2)
    (fun j _ hj => by simp [w,hj]), univ_eq_attach,
    sum_attach s (fun j => ‖g j x‖ ^ 2)]
  exact sum_congr rfl fun j hj => by simp [w,hj]

def lazyHeat (i : Index) (v : ℝ) : Sym i.d := emb (P univ v (coordHeat i))

/-- The Bernoulli expansion with the zero extension into a common Lᵖ(ℓ²).
No Riesz transform or after-duality decomposition is assumed. -/
theorem combine (i : Index) (m : Arr i.d) {v : ℝ} (hv : v ∈ Set.Ioc (0:ℝ) 1)
    (hh : ∀ s, V T q s (fun j => m j * H s) A)
    (hp : ∀ s, V T q s (m * proj s) B) :
    V T q univ (fun j => m j * lazyHeat i v) (v⁻¹ * (A + (1-v)*B)) := by
  intro f
  let Y := Lp (EuclideanSpace ℂ (Fin i.d)) (lpIndex q) (volume : Measure (Point i.d))
  let D (j : Fin i.d) : (Point i.d → ℝ) →ₗ[ℝ] Y :=
    { toFun := fun a => vectorLp (Pi.single j (T i.d q (m j * emb a) f))
      map_add' := by
        intro a b
        simp only [map_add, mul_add, add_apply, Pi.single_add, map_add]
      map_smul' := by
        intro c a
        simp only [map_smul, mul_smul_comm, smul_apply,
          Pi.single_smul, RingHom.id_apply]
        exact ((vectorLp (ι := Fin i.d) (q := lpIndex q)
          (μ := (volume : Measure (Point i.d)))).restrictScalars ℝ).map_smul c _ }
  have hn (s : Finset (Fin i.d)) (a : Fin i.d → Point i.d → ℝ) :
      ‖∑ j ∈ s, D j (a j)‖ =
      ‖vectorLp (fun j : s => T i.d q (m j.val * emb (a j.val)) f)‖ := by
    change ‖∑ j ∈ s, vectorLp (Pi.single j (T i.d q (m j * emb (a j)) f))‖ = _
    rw [← map_sum]
    exact extend_norm s (fun j => T i.d q (m j * emb (a j)) f)
  refine (hn univ (fun _ => P univ v (coordHeat i))).symm.le.trans ?_
  have e := norm_vector_le univ hv (coordHeat i) D (A := A * ‖f‖) (B := B * ‖f‖)
    (fun s _ => (hn s (fun _ => heat (coordHeat i) s)).le.trans (hh s f))
    (fun s _ => (hn s (fun j => piSplit (coordHeat i) j s)).le.trans (hp s f))
  exact e.trans_eq (by ring)

end Unconditional.ColumnCalc
