module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Coordinate conditional expectations, Proposition 2.3

The only external analytic inputs in the last theorem are the simultaneous
Rota–Starr factorization with its contraction bounds, the martingale
difference inequality and Stein's vector-valued inequality. All products
below are compositions in a possibly noncommutative endomorphism ring.
-/

noncomputable section
namespace Unconditional.Martingale

open Finset

variable {ι R : Type*} [LinearOrder ι] [Ring R]

/-- An empty product gives the identity, and insertion acts on the left,
even for a repeated index. This encodes commuting idempotent factors. -/
structure Projections (E : Finset ι → R) : Prop where
  empty : E ∅ = 1
  insert : ∀ i t, E (Insert.insert i t) = E {i} * E t

variable {E : Finset ι → R}

theorem Projections.mul (h : Projections E) (s t : Finset ι) :
    E s * E t = E (s ∪ t) := by
  induction s using Finset.induction_on with
  | empty => rw [h.empty, one_mul, empty_union]
  | @insert i s _ ih =>
    rw [h.insert, mul_assoc, ih, insert_union, h.insert]

theorem Projections.commute (h : Projections E) (s t : Finset ι) :
    Commute (E s) (E t) := by
  change E s * E t = E t * E s
  rw [h.mul, h.mul, union_comm]

theorem Projections.idempotent (h : Projections E) (s : Finset ι) :
    E s * E s = E s := by rw [h.mul, union_idempotent]

/-- A is a coarser conditional expectation than B. -/
def Coarser (A B : R) : Prop := A * B = A ∧ B * A = A

theorem Projections.tower (h : Projections E) {s t : Finset ι} (hst : s ⊆ t) :
    Coarser (E t) (E s) := by
  rw [Coarser, h.mul, h.mul, union_eq_left.mpr hst, union_eq_right.mpr hst]
  exact ⟨rfl, rfl⟩

def past (s : Finset ι) (i : ι) := s.filter (· < i)
def through (s : Finset ι) (i : ι) := s.filter (· ≤ i)
def future (s : Finset ι) (i : ι) := s.filter (i < ·)

/-- F_{m-1} − F_m, with m specified by its coordinate i in the chosen order. -/
def diff (E : Finset ι → R) (s : Finset ι) (i : ι) : R :=
  E (past s i) - E (through s i)

/-- The heat splitting operator or its lifted conditional counterpart. -/
def splitOp (H : Finset ι → R) (s : Finset ι) (i : ι) : R :=
  (1 - H {i}) * H (s.erase i)

theorem splitOp_eq_sub {H : Finset ι → R}
    (hH : ∀ i t, i ∉ t → H (insert i t) = H {i} * H t)
    {s : Finset ι} {i : ι} (hi : i ∈ s) :
    splitOp H s i = H (s.erase i) - H s := by
  rw [splitOp, sub_mul, one_mul, ← hH i _ (notMem_erase i s), insert_erase hi]

theorem diff_telescope (h : Projections E) (s : Finset ι) :
    (∑ i ∈ s, diff E s i) = 1 - E s := by
  induction s using Finset.induction_on_max with
  | empty => simp [h.empty]
  | insert a t ht ih =>
    have ha : a ∉ t := fun ha => (ht _ ha).false
    have hpa : past (insert a t) a = t := by
      ext j
      by_cases hj : j = a
      · subst j
        simp [past, ha]
      · simp only [past, mem_filter, mem_insert, hj, false_or]
        exact ⟨And.left, fun h => ⟨h, ht _ h⟩⟩
    have hta : through (insert a t) a = insert a t := by
      apply filter_true_of_mem
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact (ht j hj).le
    have heq : (∑ i ∈ t, diff E (insert a t) i) = ∑ i ∈ t, diff E t i := by
      apply sum_congr rfl
      intro i hi
      simp only [diff, past, through, filter_insert, ite_eq_right (not_le.mpr (ht i hi)),
        ite_eq_right (not_lt.mpr (ht i hi).le)]
    rw [sum_insert ha, heq, ih, diff, hpa, hta]
    abel

theorem future_diff (h : Projections E) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    E (future s i) * diff E s i = splitOp E s i := by
  have hp : future s i ∪ past s i = s.erase i := by
    ext j
    simp only [future, past, mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hj, hij⟩ | ⟨hj, hji⟩)
      · exact ⟨hij.ne', hj⟩
      · exact ⟨hji.ne, hj⟩
    · rintro ⟨hj, hs⟩
      exact (lt_or_gt_of_ne hj).elim (fun h => Or.inr ⟨hs, h⟩) (fun h => Or.inl ⟨hs, h⟩)
  have ht : future s i ∪ through s i = s := by
    ext j
    simp only [future, through, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hj =>
      (lt_or_ge i j).elim (fun h => Or.inl ⟨hj, h⟩) (fun h => Or.inr ⟨hj, h⟩)⟩
  rw [diff, mul_sub, h.mul, h.mul, hp, ht,
    splitOp_eq_sub (fun i t _ => h.insert i t) hi]

theorem reverse_steps (h : Projections E) (s : Finset ι) (i : ι) :
    Coarser (E (through s i)) (E (past s i)) :=
  h.tower fun _ hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.le⟩

theorem reverse_order (h : Projections E) (s : Finset ι) {i j : ι} (hij : i < j) :
    Coarser (E (past s j)) (E (through s i)) :=
  h.tower fun _ hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,
    lt_of_le_of_lt (mem_filter.mp hk).2 hij⟩

theorem forward_order (h : Projections E) (s : Finset ι) {i j : ι} (hij : i ≤ j) :
    Coarser (E (future s i)) (E (future s j)) :=
  h.tower fun _ hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,
    lt_of_le_of_lt hij (mem_filter.mp hk).2⟩

/-- Distinct reverse differences have algebraically disjoint ranges. -/
theorem diff_mul_diff (h : Projections E) (s : Finset ι) {i j : ι} (hij : i < j) :
    diff E s i * diff E s j = 0 := by
  have hp : past s i ⊆ past s j := fun _ hk => mem_filter.mpr
    ⟨(mem_filter.mp hk).1, lt_trans (mem_filter.mp hk).2 hij⟩
  have ht : through s i ⊆ through s j := fun _ hk => mem_filter.mpr
    ⟨(mem_filter.mp hk).1, le_trans (mem_filter.mp hk).2 hij.le⟩
  have hp' : past s i ⊆ through s j := fun _ hk => mem_filter.mpr
    ⟨(mem_filter.mp hk).1, (lt_trans (mem_filter.mp hk).2 hij).le⟩
  rw [diff, diff, sub_mul, mul_sub, mul_sub, (h.tower hp).2, (h.tower hp').2,
    (reverse_order h s hij).2, (h.tower ht).2, sub_self]

section Operators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Simultaneous factorization through a larger space. U is the lift and S
is the return map. The product hypotheses are expressed by insertion, so
no commutativity of the ambient operator rings is required. -/
structure Dilation (H : Finset ι → Module.End ℝ X) (P : Finset ι → Module.End ℝ Y)
    (U : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] X) : Prop where
  identity : H ∅ = 1
  heat_insert : ∀ i t, i ∉ t → H (insert i t) = H {i} * H t
  projections : Projections P
  factor : ∀ t x, H t x = S (P t (U x))
  contraction : ∀ x, ‖U x‖ ≤ ‖x‖

variable {H : Finset ι → Module.End ℝ X} {P : Finset ι → Module.End ℝ Y}
    {U : X →ₗ[ℝ] Y} {S : Y →ₗ[ℝ] X}

theorem Dilation.leftInverse (h : Dilation H P U S) : Function.LeftInverse S U := by
  intro x
  simpa only [h.identity, h.projections.empty, one_apply_eq_self] using (h.factor ∅ x).symm

/-- Each heat difference is the compression of the corresponding lifted
difference, without inserting U ∘ S between the coordinate operators. -/
theorem Dilation.split (h : Dilation H P U S) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (x : X) : splitOp H s i x = S (splitOp P s i (U x)) := by
  rw [splitOp_eq_sub h.heat_insert hi,
    splitOp_eq_sub (fun i t _ => h.projections.insert i t) hi,
    LinearMap.sub_apply, LinearMap.sub_apply, map_sub, h.factor, h.factor]

/-- Stein's inequality, restricted to increasing towers in the family P.
The functional Q is the Lᵖ(ℓ²) norm for the lifted space. -/
def SteinEstimate (P : Finset ι → Module.End ℝ Y) (s : Finset ι)
    (Q : (s → Y) → ℝ) (A : ℝ) : Prop :=
  ∀ T : s → Module.End ℝ Y, (∀ i, T i ∈ Set.range P) →
    (∀ i j, i ≤ j → Coarser (T i) (T j)) →
      ∀ g : s → Y, Q (fun i => T i (g i)) ≤ A * Q g

/-- The martingale difference bound on disjoint steps of a reverse tower.
Between consecutive steps the end of one step can coincide with the start
of the next. -/
def DifferenceEstimate (P : Finset ι → Module.End ℝ Y) (s : Finset ι)
    (Q : (s → Y) → ℝ) (B : ℝ) : Prop :=
  ∀ T V : s → Module.End ℝ Y, (∀ i, T i ∈ Set.range P) → (∀ i, V i ∈ Set.range P) →
    (∀ i, Coarser (V i) (T i)) → (∀ i j, i < j → Coarser (T j) (V i)) →
      ∀ y : Y, Q (fun i => (T i - V i) y) ≤ B * ‖y‖

theorem lifted_square_estimate (h : Projections P) (s : Finset ι)
    (Q : (s → Y) → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hstein : SteinEstimate P s Q A) (hmart : DifferenceEstimate P s Q B) (y : Y) :
    Q (fun i => splitOp P s i y) ≤ (A * B) * ‖y‖ := by
  have hD : Q (fun i => diff P s i y) ≤ B * ‖y‖ :=
    hmart (fun i => P (past s i)) (fun i => P (through s i))
      (fun i => ⟨past s i, rfl⟩) (fun i => ⟨through s i, rfl⟩)
      (fun i => reverse_steps h s i) (fun _ _ hij => reverse_order h s hij) y
  have hG := hstein (fun i => P (future s i)) (fun i => ⟨future s i, rfl⟩)
    (fun _ _ hij => forward_order h s hij) (fun i => diff P s i y)
  have he : (fun i : s => splitOp P s i y) =
      fun i : s => P (future s i) (diff P s i y) := by
    funext i
    rw [← mul_apply_eq_comp, future_diff h i.property]
  rw [he, mul_assoc]
  exact hG.trans (mul_le_mul_of_nonneg_left hD hA)

/-- Proposition 2.3 from the analytic inputs. The bound is the product of
the two martingale constants, independent of the number of coordinates. -/
theorem splitting_square_estimate (h : Dilation H P U S) (s : Finset ι)
    (QX : (s → X) → ℝ) (QY : (s → Y) → ℝ)
    (hS : ∀ g : s → Y, QX (fun i => S (g i)) ≤ QY g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstein : SteinEstimate P s QY A) (hmart : DifferenceEstimate P s QY B) (x : X) :
    QX (fun i => splitOp H s i x) ≤ (A * B) * ‖x‖ := by
  have he : (fun i : s => splitOp H s i x) =
      fun i : s => S (splitOp P s i (U x)) := funext fun i => h.split i.property x
  rw [he]
  refine (hS (fun i => splitOp P s i (U x))).trans ?_
  exact (lifted_square_estimate h.projections s QY hA hstein hmart (U x)).trans
    (mul_le_mul_of_nonneg_left (h.contraction x) (mul_nonneg hA hB))

end Operators

section Lp

open MeasureTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The actual Lᵖ(ℓ²(s)) norm. The i-th function is put on the i-th axis of
Euclidean space before taking the norm of the sum in Bochner Lᵖ. -/
def vectorLpNorm (s : Finset ι) (g : s → Lp ℂ p μ) : ℝ :=
  ‖∑ i : s, (ContinuousLinearMap.toSpanSingleton ℂ
    (EuclideanSpace.single i (1 : ℂ))).compLp (g i)‖

/-- Proposition 2.3 for Lᵖ spaces, conditional on the simultaneous dilation,
vector contractivity and the two martingale inequalities. -/
theorem splitting_square_lp
    {H : Finset ι → Module.End ℝ (Lp ℂ p μ)}
    {P : Finset ι → Module.End ℝ (Lp ℂ p ν)}
    {U : Lp ℂ p μ →ₗ[ℝ] Lp ℂ p ν} {S : Lp ℂ p ν →ₗ[ℝ] Lp ℂ p μ}
    (h : Dilation H P U S) (s : Finset ι)
    (hS : ∀ g : s → Lp ℂ p ν, vectorLpNorm s (fun i => S (g i)) ≤ vectorLpNorm s g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstein : SteinEstimate P s (vectorLpNorm s) A)
    (hmart : DifferenceEstimate P s (vectorLpNorm s) B) (f : Lp ℂ p μ) :
    vectorLpNorm s (fun i => splitOp H s i f) ≤ (A * B) * ‖f‖ :=
  splitting_square_estimate h s (vectorLpNorm s) (vectorLpNorm s) hS hA hB hstein hmart f

end Lp

end Unconditional.Martingale
