module

public import Unconditional.Laws
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! Reduction of an unconditional law to the coordinates on which it is
nonconstant. This part uses no black-box classification of singular laws. -/

noncomputable section
namespace Unconditional
open MeasureTheory Set

variable {d m k : ℕ}

/-- A probability measure in a finite-dimensional real coordinate space is
full-dimensional when it is not carried by any proper affine hyperplane. -/
def FullDimension (L : Law d) : Prop :=
  ∀ a : Point d, ∀ b : ℝ, (∀ᵐ x ∂L.μ, dot x a = b) → a = 0

theorem Law.reflect_preserving (L : Law d) (ε : Fin d → Bool) :
    MeasurePreserving (reflect ε) L.μ L.μ := by
  refine ⟨(reflectEquiv ε).measurable, ?_⟩
  ext A hA
  have he : reflect ε '' A = reflect ε ⁻¹' A :=
    congrFun (Set.image_eq_preimage_of_inverse (f := reflect ε) (g := reflect ε)
      (reflect_twice ε) (reflect_twice ε)) A
  rw [Measure.map_apply (show Measurable (reflect ε) from (reflectEquiv ε).measurable) hA, ← he]
  exact L.signs ε A hA

/-- Each nonzero normal coordinate of a hyperplane of full mass would
force the corresponding random coordinate to vanish almost surely. -/
theorem fullDimension_of_active (L : Law d)
    (ha : ∀ i, ¬ (∀ᵐ x ∂L.μ, x i = 0)) : FullDimension L := by
  intro a b hb
  funext i
  change a i = 0
  by_contra hi
  apply ha i
  let ε := fun j : Fin d => decide (j = i)
  filter_upwards [hb, (L.reflect_preserving ε).quasiMeasurePreserving.ae hb] with x hx hx'
  change dot (reflect ε x) a = b at hx'
  have ht : ∑ j ∈ Finset.univ.erase i, reflect ε x j * a j =
      ∑ j ∈ Finset.univ.erase i, x j * a j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [reflect, ε, (Finset.mem_erase.mp hj).1]
  unfold dot at hx hx'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx hx'
  rw [ht, show reflect ε x i = -x i by simp [ε, reflect]] at hx'
  exact (mul_eq_zero.mp (show x i * a i = 0 by linarith)).resolve_right hi

namespace CoordReduction

variable (e : Fin m ⊕ Fin k ≃ Fin d)

/-- Reassemble inactive coordinates first and active coordinates second. -/
def join : Point m × Point k ≃ᵐ Point d :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ))

theorem join_left (z : Point m × Point k) (i : Fin m) :
    join e z (e (.inl i)) = z.1 i := by
  change Sum.elim z.1 z.2 (e.symm (e (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem join_right (z : Point m × Point k) (i : Fin k) :
    join e z (e (.inr i)) = z.2 i := by
  change Sum.elim z.1 z.2 (e.symm (e (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem join_preserving :
    MeasurePreserving (join e) (volume.prod volume) volume := by
  exact (volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp (MeasurePreserving.symm _
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => ℝ)))

def incl (x : Point k) : Point d := join e (0,x)

def proj (x : Point d) : Point k := fun i => x (e (.inr i))

theorem emb : MeasurableEmbedding (incl e) :=
  (join e).measurableEmbedding.comp
    (MeasurableEmbedding.prodMk_left (0 : Point m) (MeasurableEmbedding.id))

theorem proj_meas : Measurable (proj e) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem incl_continuous : Continuous (incl e) := by
  apply continuous_pi
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl i =>
    simp only [incl, join_left]
    exact continuous_const
  | inr i =>
    simp only [incl, join_right]
    exact continuous_apply _

theorem translate (a : Point m) (x y : Point k) (t : ℝ) :
    join e (a,x) - t • incl e y = join e (a,x - t • y) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i <;> simp [incl, join_left, join_right]

theorem incl_linear (a b : ℝ) (x y : Point k) :
    a • incl e x + b • incl e y = incl e (a • x + b • y) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i <;> simp [incl, join_left, join_right]

variable (L : Law d)
  (hz : ∀ j, ∀ᵐ x ∂L.μ, x (e (.inl j)) = 0)

include hz

theorem incl_preserves : MeasurePreserving (incl e) (L.μ.map (proj e)) L.μ := by
  refine ⟨(emb e).measurable, ?_⟩
  rw [Measure.map_map (emb e).measurable (proj_meas e)]
  have hid : (incl e ∘ proj e) =ᶠ[ae L.μ] id := by
    filter_upwards [ae_all_iff.mpr hz] with x hx
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j <;> simp [incl, proj, join_left, join_right, hx]
  rw [Measure.map_congr hid, Measure.map_id]

theorem incl_measure (A : Set (Point k)) :
    L.μ (incl e '' A) = L.μ.map (proj e) A := by
  have hm := congrArg (fun μ : Measure (Point d) => μ (incl e '' A))
    (incl_preserves e L hz).map_eq
  rw [(emb e).map_apply, (emb e).injective.preimage_image] at hm
  exact hm.symm

def activeLaw : Law k where
  μ := L.μ.map (proj e)
  probability := (Measure.isProbabilityMeasure_map_iff (proj_meas e).aemeasurable).mpr inferInstance
  signs := by
    intro ε A hA
    let δ := fun i : Fin d => Sum.elim (fun _ => false) ε (e.symm i)
    have hδ (x : Point k) : incl e (reflect ε x) = reflect δ (incl e x) := by
      funext i
      obtain ⟨i,rfl⟩ := e.surjective i
      cases i <;> simp [incl, join_left, join_right, reflect, δ]
    have eq : incl e '' (reflect ε '' A) = reflect δ '' (incl e '' A) := by
      simp only [Set.image_image, hδ]
    rw [← incl_measure e L hz, ← incl_measure e L hz A, eq]
    exact L.signs δ _ ((emb e).measurableSet_image' hA)
  logConcave := by
    intro A B hA hA' hB hB' θ hθ hθ'
    rw [← incl_measure e L hz, ← incl_measure e L hz B, ← incl_measure e L hz]
    refine (L.logConcave _ _ (hA.image (incl_continuous e)) (hA'.image _)
      (hB.image (incl_continuous e)) (hB'.image _) θ hθ hθ').trans (measure_mono ?_)
    rintro z ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_, ⟨x,hx,y,hy,rfl⟩, (incl_linear e _ _ x y).symm⟩

theorem active_full (ha : ∀ i, ¬ (∀ᵐ x ∂L.μ, x (e (.inr i)) = 0)) :
    FullDimension (activeLaw e L hz) := by
  apply fullDimension_of_active
  intro i hi
  exact ha i (ae_of_ae_map (proj_meas e).aemeasurable hi)

theorem slice_exists :
    ∃ D : Slice d k L.μ (activeLaw e L hz).μ, MeasurableEmbedding D.join :=
  ⟨⟨m, join e, incl e, emb e, incl_preserves e L hz, join_preserving e, translate e⟩,
    (join e).measurableEmbedding⟩

end CoordReduction

/-- Deletion of all almost surely vanishing coordinates yields either
the point mass at zero or a full-dimensional unconditional law. -/
theorem law_coordinate_reduction (L : Law d) :
    L.μ = Measure.dirac 0 ∨
      ∃ k : ℕ, 0 < k ∧ k ≤ d ∧ ∃ N : Law k, FullDimension N ∧
        ∃ D : Slice d k L.μ N.μ, MeasurableEmbedding D.join := by
  classical
  let Z := fun i : Fin d => ∀ᵐ x ∂L.μ, x i = 0
  by_cases hall : ∀ i, Z i
  · left
    have h : (id : Point d → Point d) =ᶠ[ae L.μ] fun _ => 0 := by
      filter_upwards [ae_all_iff.mpr hall] with x hx
      exact funext hx
    simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul]
      using Measure.map_congr h
  · right
    obtain ⟨i,hi⟩ := not_forall.mp hall
    let m := Fintype.card {i // Z i}
    let k := Fintype.card {i // ¬ Z i}
    let u : Fin m ≃ {i // Z i} := (Fintype.equivFin _).symm
    let v : Fin k ≃ {i // ¬ Z i} := (Fintype.equivFin _).symm
    let e : Fin m ⊕ Fin k ≃ Fin d := (Equiv.sumCongr u v).trans (Equiv.sumCompl Z)
    have hz : ∀ j, ∀ᵐ x ∂L.μ, x (e (.inl j)) = 0 := fun j => (u j).property
    have ha : ∀ j, ¬ (∀ᵐ x ∂L.μ, x (e (.inr j)) = 0) := fun j => (v j).property
    have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    have hd : k ≤ d := by simpa only [k, Fintype.card_fin] using Fintype.card_subtype_le (fun j => ¬ Z j)
    exact ⟨k, hk, hd, CoordReduction.activeLaw e L hz,
      CoordReduction.active_full e L hz ha, CoordReduction.slice_exists e L hz⟩

/-- The full-dimensional density formulation has no assumption about
measures on lower-dimensional subspaces. -/
def BorellFull : Prop :=
  ∀ k : ℕ, 0 < k → ∀ N : Law k, FullDimension N →
    ∃ (ρ : Point k → ℝ) (M : ℝ) (G : ℝ → Body k),
      N.μ = densityLaw ρ ∧ Measurable ρ ∧
      (∀ y, ρ y ∈ Set.Icc (0 : ℝ) M) ∧
      (∀ s ∈ Set.Ioo 0 M, (G s).carrier = {y | s ≤ ρ y})

theorem borellRepresentation_of_full (h : BorellFull) : BorellRepresentation := by
  intro d _ L
  rcases law_coordinate_reduction L with he | ⟨k, hk, hd, N, hN, D, hj⟩
  · exact Or.inl he
  obtain ⟨ρ, M, G, hρ, hm, hr, hG⟩ := h k hk N hN
  have hs : ∃ D : Slice d k L.μ (densityLaw ρ), MeasurableEmbedding D.join := by
    rw [← hρ]
    exact ⟨D,hj⟩
  exact Or.inr ⟨k, hk, hd, ρ, M, G, hρ ▸ N.probability, hm, hr, hG, hs⟩

end Unconditional
