module

public import Unconditional.SupportDensity
public import Unconditional.Marginals

@[expose] public section

/-! Proposition 2.2 from the full-dimensional density theorem,
multiplicative Brunn–Minkowski, and the estimates cited from Bobkov–Nazarov. -/
noncomputable section
namespace Unconditional
open MeasureTheory Set
open scoped ENNReal

variable {d k : ℕ}

def ScalarCovariance (μ : Measure (Point k)) (σ : ℝ) : Prop :=
  ∀ ξ : Point k, (∫ x, (dot x ξ)^2 ∂μ) = σ^2 * ∑ i, ξ i ^ 2

/-- Bobkov–Nazarov, Proposition 3.1, in the scalar-covariance case. -/
def BobkovPeak (C : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ N : Law k, FullDimension N → ∀ ρ, LogDensity N ρ →
    ∀ σ : ℝ, 0 < σ → ScalarCovariance N.μ σ → ρ 0 ≤ (C/σ) ^ k

/-- The lower bound (2.2) of Bobkov–Nazarov, with universal lower constant c. -/
def IsotropicScaleLower (c : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ G : Body d, volume G.carrier = 1 →
    ∀ σ : ℝ, 0 < σ → ScalarCovariance (volume.restrict G.carrier) σ → c ≤ σ

namespace CoordMarginal
variable (G : Body d) (J : Finset (Fin d)) (e : Fin k ≃ J)

def proj (x : Point d) : Point k := fun i => x (e i).val

theorem proj_cont : Continuous (proj J e) := continuous_pi fun _ => continuous_apply _

theorem proj_sign (ε : Fin k → Bool) (x : Point d) :
    proj J e (reflect (fun i => if h : i ∈ J then ε (e.symm ⟨i,h⟩) else false) x) =
    reflect ε (proj J e x) := by
  funext j
  simp [reflect, proj, (e j).property]

theorem proj_signs (ε : Fin k → Bool) (A : Set (Point k)) (hA : MeasurableSet A) :
    G.uniform.map (proj J e) (reflect ε '' A) = G.uniform.map (proj J e) A := by
  let δ := fun i : Fin d => if h : i ∈ J then ε (e.symm ⟨i,h⟩) else false
  have he : reflect ε '' A = reflect ε ⁻¹' A :=
    congrFun (Set.image_eq_preimage_of_inverse (f := reflect ε) (g := reflect ε)
      (reflect_twice ε) (reflect_twice ε)) A
  have hd : reflect δ '' (proj J e ⁻¹' A) = proj J e ⁻¹' (reflect ε ⁻¹' A) := by
    rw [Set.image_eq_preimage_of_inverse (f := reflect δ) (g := reflect δ)
      (reflect_twice δ) (reflect_twice δ)]
    ext x
    simp only [Set.mem_preimage, δ, proj_sign]
  rw [he, Measure.map_apply (proj_cont J e).measurable
    (hA.preimage (reflect_preserves ε).measurable),
    Measure.map_apply (proj_cont J e).measurable hA, ← hd, G.uniform_signs]

theorem proj_logConcave (hBM : BrunnMinkowski) (A B : Set (Point k))
    (hA : IsCompact A) (hB : IsCompact B) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    G.uniform.map (proj J e) A ^ a * G.uniform.map (proj J e) B ^ b ≤
      G.uniform.map (proj J e) {z | ∃ x ∈ A, ∃ y ∈ B, z = a • x + b • y} := by
  have hC : IsCompact {z | ∃ x ∈ A, ∃ y ∈ B, z = a • x + b • y} := by
    have hh := (hA.prod hB).image (show Continuous
      (fun z : Point k × Point k => a • z.1 + b • z.2) by fun_prop)
    have hset : {z | ∃ x ∈ A, ∃ y ∈ B, z = a • x + b • y} =
        (fun z : Point k × Point k => a • z.1 + b • z.2) '' (A ×ˢ B) := by
      ext z
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact ⟨x,hx,y,hy,rfl⟩
    rw [hset]
    exact hh
  have hm := (proj_cont J e).measurable
  rw [Measure.map_apply hm hA.measurableSet, Measure.map_apply hm hB.measurableSet,
    Measure.map_apply hm hC.measurableSet]
  have hcut (S : Set (Point d)) : G.uniform S = G.uniform (S ∩ G.carrier) := by
    rw [G.uniform_apply, G.uniform_apply, Set.inter_assoc, Set.inter_self]
  rw [hcut (proj J e ⁻¹' A), hcut (proj J e ⁻¹' B)]
  refine (G.uniform_logConcave hBM _ _
    (G.compact.inter_left (hA.isClosed.preimage (proj_cont J e)))
    (G.compact.inter_left (hB.isClosed.preimage (proj_cont J e))) a b ha hb hab).trans
    (measure_mono ?_)
  rintro _ ⟨x, ⟨hx,_⟩, y, ⟨hy,_⟩, rfl⟩
  exact ⟨proj J e x, hx, proj J e y, hy, rfl⟩

def law (hBM : BrunnMinkowski) : Law k where
  μ := G.uniform.map (proj J e)
  probability := (Measure.isProbabilityMeasure_map_iff (proj_cont J e).measurable.aemeasurable).mpr inferInstance
  signs := proj_signs G J e
  logConcave := fun A B hA _ hB _ θ hθ hθ' =>
    proj_logConcave G J e hBM A B hA hB (1-θ) θ (sub_pos.mpr hθ') hθ (sub_add_cancel _ _)

theorem law_eq (hBM : BrunnMinkowski) (hG : volume G.carrier = 1) :
    (law G J e hBM).μ = (volume.restrict G.carrier).map (proj J e) := by
  change G.uniform.map _ = _
  simp [Body.uniform, hG]

theorem full (hBM : BrunnMinkowski) (hG : volume G.carrier = 1) :
    FullDimension (law G J e hBM) := by
  apply fullDimension_of_active
  intro i hi
  have hn : ∀ᵐ y ∂(law G J e hBM).μ, y i ≠ 0 := by
    rw [law_eq G J e hBM hG]
    apply (ae_map_iff (p := fun y : Point k => y i ≠ 0)
      (proj_cont J e).measurable.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl).mpr
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp only [ne_eq, not_not, proj]
    exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) (e i).val 0
  obtain ⟨x,hx,hx'⟩ := (hi.and hn).exists
  exact hx' hx

theorem covariance (hBM : BrunnMinkowski) (hG : volume G.carrier = 1) {σ : ℝ}
    (hσ : ScalarCovariance (volume.restrict G.carrier) σ) :
    ScalarCovariance (law G J e hBM).μ σ := by
  intro ξ
  let η : Point d := fun j => if hj : j ∈ J then ξ (e.symm ⟨j,hj⟩) else 0
  have he (f : Fin d → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
      ∑ j, f j (η j) = ∑ i, f (e i).val (ξ i) := by
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by simp [η,hj,hf]),
      ← Finset.sum_attach J, ← Finset.univ_eq_attach J]
    symm
    apply Fintype.sum_equiv e
    intro i
    simp [η, (e i).property]
  have hd (x : Point d) : dot (proj J e x) ξ = dot x η :=
    (he (fun j a => x j * a) fun _ => mul_zero _).symm
  have hc : Continuous (fun x : Point k => (dot x ξ)^2) := by unfold dot; fun_prop
  rw [law_eq G J e hBM hG, integral_map (proj_cont J e).measurable.aemeasurable
    hc.aestronglyMeasurable]
  simp_rw [hd]
  rw [hσ η, he (fun _ a => a ^ 2) (by simp)]

/-- Change from the model with k coordinates to the actual index set J. -/
theorem density_on_coords {μ : Measure (Point d)} {ρ : Point k → ℝ}
    (hρ : μ.map (proj J e) = densityLaw ρ) :
    μ.map (coordinatesOn J) = volume.withDensity
      (fun y : J → ℝ => ENNReal.ofReal (ρ (fun i => y (e i)))) := by
  let T := MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
  have ht : MeasurePreserving T volume volume :=
    volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have hp : (T ∘ coordinatesOn J) = proj J e := rfl
  have he : μ.map (proj J e) = (μ.map (coordinatesOn J)).map T := by
    rw [Measure.map_map T.measurable (Measurable.of_eval fun j => measurable_pi_apply j.val), hp]
  ext A hA
  have hh := congrArg (fun ν : Measure (Point k) => ν (T '' A)) hρ
  rw [he, T.measurableEmbedding.map_apply, T.injective.preimage_image,
    densityLaw, withDensity_apply _ (T.measurableEmbedding.measurableSet_image' hA),
    ← ht.setLIntegral_comp_emb T.measurableEmbedding] at hh
  rw [withDensity_apply _ hA]
  exact hh

end CoordMarginal

/-- Proposition 2.2. The projection is realized as a full-dimensional law,
with unchanged covariance scale. The empty family of slabs has mass one. -/
theorem distribution_of_bobkov {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hBM : BrunnMinkowski) (hBo : BorellDensity) (hp : BobkovPeak C)
    (hl : IsotropicScaleLower c) (ht : JointUpperTail) : DistributionBounds (C/c) := by
  intro d hd G hG J u hu
  refine ⟨?_, ht d hd G hG J u hu⟩
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · simp [hJ, measureReal_def, hG.1]
  let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  have hk := Finset.card_pos.mpr hJ
  have hfull := CoordMarginal.full G J e hBM hG.1
  obtain ⟨ρ, hρ⟩ := hBo J.card hk _ hfull
  obtain ⟨σ, hσ, hi⟩ := hG.2
  have hcov := CoordMarginal.covariance G J e hBM hG.1 hi
  have hpeak := hp J.card hk _ hfull ρ hρ σ hσ hcov
  have hle : C/σ ≤ C/c := div_le_div_of_nonneg_left hC.le hc (hl d hd G hG.1 σ hσ hi)
  have he := hρ.law
  rw [CoordMarginal.law_eq G J e hBM hG.1] at he
  exact marginal_box_bound _ J _ (CoordMarginal.density_on_coords J e he) (div_pos hC hc)
    (fun y => (hρ.peak _).trans (hpeak.trans
      (pow_le_pow_left₀ (div_pos hC hσ).le hle J.card))) u hu

end Unconditional
