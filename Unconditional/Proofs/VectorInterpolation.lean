module

public import Unconditional.Proofs.ScalarInterpolation

@[expose] public section

/-! Hilbert-valued and diagonal interpolation via the scalar theorem. -/

noncomputable section
namespace PilotLean.B.General
open MeasureTheory Filter Unconditional Unconditional.ColumnCalc
open scoped ENNReal
open Complex.HadamardThreeLines
variable {d : ℕ} {ι : Type} {p q r s u v : ℝ}
open scoped ComplexConjugate InnerProductSpace

theorem mult_op (p : ℝ) (a : Point d → ℂ) (ha : Measurable a) (ha' : ∀ x, ‖a x‖ ≤ 1) :
    ∃ T : ColumnCalc.End d p, ∀ f : X d p, ⇑(T f) =ᵐ[volume] fun x => a x * f x := by
  have hm (f : X d p) : MemLp (fun x => a x * f x) (lpIndex p) volume := by
    refine (Lp.memLp f).mono (ha.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha' x)
  let R (f : X d p) := (hm f).toLp _
  have hr (f : X d p) : ⇑(R f) =ᵐ[volume] fun x => a x * f x := (hm f).coeFn_toLp
  let L : X d p →ₗ[ℂ] X d p :=
    { toFun := R
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hr (f + g), hr f, hr g, Lp.coeFn_add f g,
          Lp.coeFn_add (R f) (R g)] with x h h₁ h₂ h₃ h₄
        rw [h, h₄, Pi.add_apply, h₁, h₂, h₃, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hr (c • f), hr f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (R f)] with x h h₁ h₂ h₃
        simp [h, h₃, h₁, h₂, mul_left_comm] }
  refine ⟨L.mkContinuous 1 ?_, hr⟩
  intro f
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hr f] with x hx
  change ‖R f x‖ ≤ ‖f x‖
  rw [hx,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha' x)

variable [Fintype ι]
abbrev H (ι : Type) := EuclideanSpace ℂ ι
def direction (z : H ι) : H ι := (‖z‖ : ℂ)⁻¹ • z

theorem dir_le (z : H ι) : ‖direction z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,direction]
  simp [direction,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem dir_smul (z : H ι) : (‖z‖ : ℂ) • direction z = z := by
  by_cases hz : z = 0
  · simp [hz]
  exact smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hz : (‖z‖ : ℂ) ≠ 0) z

theorem norm_dir_inner (z : H ι) : ‖⟪direction z,z⟫_ℂ‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [direction, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul]
  simp [sq,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem vf_meas (f : ι → X d p) : Measurable (asVector f) :=
  (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).measurable.comp
    (Measurable.of_eval (fun i => (Lp.stronglyMeasurable (f i)).measurable))

theorem dir_meas {g : Point d → H ι} (hg : Measurable g) (i : ι) :
    Measurable (fun x => direction (g x) i) := by
  change Measurable (fun x => (‖g x‖ : ℂ)⁻¹ * g x i)
  exact (Complex.continuous_ofReal.measurable.comp hg.norm).inv.mul
    ((PiLp.continuous_apply 2 _ i).measurable.comp hg)

def Projects (g : Point d → H ι) (U : ι → ColumnCalc.End d p) (T : ColumnCalc.End d p) : Prop :=
  ∀ f, ⇑(T f) =ᵐ[volume] fun x => ⟪direction (g x), asVector (fun i => U i f) x⟫_ℂ

theorem project_exists {g : Point d → H ι} (hg : Measurable g) (U : ι → ColumnCalc.End d p) :
    ∃ T : ColumnCalc.End d p, Projects g U T := by
  choose R hR using fun i => mult_op p (fun x => conj (direction (g x) i))
    (Complex.continuous_conj.measurable.comp (dir_meas hg i))
    (fun x => by rw [RCLike.norm_conj]; exact (PiLp.norm_apply_le _ _).trans (dir_le _))
  refine ⟨∑ j, (R j).comp (U j), fun f => ?_⟩
  rw [sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h : ∀ᵐ x ∂volume, ∀ i, R i (U i f) x = conj (direction (g x) i) * U i f x :=
    ae_all_iff.mpr fun i => hR i _
  filter_upwards [h] with x hx
  rw [Finset.sum_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply']; exact hx i

theorem project_agree {g : Point d → H ι} {U : ι → ColumnCalc.End d p}
    {V : ι → ColumnCalc.End d q} {T : ColumnCalc.End d p} {S : ColumnCalc.End d q}
    (ht : Projects g U T) (hs : Projects g V S) (h : AgreeOnIntersection U V) :
    ScalarAgree T S := by
  intro f v he
  have hh : ∀ᵐ x ∂volume, ∀ i, U i f x = V i v x := ae_all_iff.mpr fun i => h i f v he
  filter_upwards [hh,ht f,hs v] with x hx h1 h2
  rw [h1,h2]
  exact congrArg (fun z : H ι => ⟪direction (g x),z⟫_ℂ) (PiLp.ext hx)

theorem project_bound {g : Point d → H ι} {U : ι → ColumnCalc.End d p}
    {T : ColumnCalc.End d p} {A : ℝ} (ht : Projects g U T) (ha : 0 ≤ A)
    (hu : HilbertFamilyBound U A) : ScalarBound T A := by
  apply (scalar_iff ha _).mpr
  intro f
  refine le_trans ?_ (hu f)
  apply Lp.norm_le_norm_of_ae_le
  have he : ⇑(vectorLp (fun i => U i f)) =ᵐ[volume] asVector (fun i => U i f) :=
    (asVector_memLp (fun i => U i f)).coeFn_toLp
  filter_upwards [ht f,he] with x hx hx'
  rw [hx,hx']
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (dir_le _))

theorem hilbert_general {θ A B : ℝ} (hp : 1 < p) (hu' : 1 < u) (hq : 1 < q)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (he : 1 / p = (1-θ) / u + θ / q)
    {U : ι → ColumnCalc.End d u} {V : ι → ColumnCalc.End d q} {W : ι → ColumnCalc.End d p}
    (huw : AgreeOnIntersection U W) (hvw : AgreeOnIntersection V W)
    (ha : 0 < A) (hb : 0 < B) (hu : HilbertFamilyBound U A) (hv : HilbertFamilyBound V B) :
    HilbertFamilyBound W (A ^ (1-θ) * B ^ θ) := by
  intro f
  have hg := vf_meas (fun i => W i f)
  obtain ⟨T,ht⟩ := project_exists hg U
  obtain ⟨S,hs⟩ := project_exists hg V
  obtain ⟨R,hr⟩ := project_exists hg W
  have hm := scalar_general hp hu' hq hθ hθ' he
    (project_agree ht hr huw) (project_agree hs hr hvw) ha hb
    (project_bound ht ha.le hu) (project_bound hs hb.le hv)
  refine le_trans ?_ ((scalar_iff (by positivity) _).mp hm f)
  apply Lp.norm_le_norm_of_ae_le
  have hW : ⇑(vectorLp (fun i => W i f)) =ᵐ[volume] asVector (fun i => W i f) :=
    (asVector_memLp (fun i => W i f)).coeFn_toLp
  filter_upwards [hW, hr f] with x hx hx'
  rw [hx,hx',norm_dir_inner]

theorem hilbert : HilbertRieszThorin := by
  intro d ι inst q r θ hq hr hθ hθ' he U V W _ huw hvw A B ha hb hu hv
  have hq' := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hq
  have h := hilbert_general hq' (hq'.trans hr) (by norm_num : (1:ℝ) < 2) hθ.le hθ'
    (he.trans (add_comm _ _)) hvw huw hb ha hv hu
  rwa [mul_comm] at h

def DBound (U : ι → ColumnCalc.End d p) (A : ℝ) : Prop :=
  ∀ f : ι → X d p, ‖vectorLp (fun i => U i (f i))‖ ≤ A * ‖vectorLp f‖

def Pulls (g : Point d → H ι) (R : ι → ColumnCalc.End d p) : Prop :=
  ∀ i f, ⇑(R i f) =ᵐ[volume] fun x => direction (g x) i * f x

theorem pull_exists (p : ℝ) {g : Point d → H ι} (hg : Measurable g) :
    ∃ R : ι → ColumnCalc.End d p, Pulls g R := by
  choose R hR using fun i => mult_op p (fun x => direction (g x) i)
    (dir_meas hg i) (fun x => (PiLp.norm_apply_le _ _).trans (dir_le _))
  exact ⟨R,hR⟩

theorem pull_agree {g : Point d → H ι} {U R : ι → ColumnCalc.End d p}
    {V S : ι → ColumnCalc.End d q} (hr : Pulls g R) (hs : Pulls g S)
    (h : AgreeOnIntersection U V) :
    AgreeOnIntersection (fun i => (U i).comp (R i)) (fun i => (V i).comp (S i)) := by
  intro i f v he
  refine h i (R i f) (S i v) ?_
  filter_upwards [hr i f,hs i v,he] with x hx hx' h'
  rw [hx,hx',h']

theorem pull_bound {g : Point d → H ι} {U R : ι → ColumnCalc.End d p} {A : ℝ}
    (hr : Pulls g R) (ha : 0 ≤ A) (hu : DBound U A) :
    HilbertFamilyBound (fun i => (U i).comp (R i)) A := by
  intro f
  refine (hu (fun i => R i f)).trans (mul_le_mul_of_nonneg_left ?_ ha)
  apply Lp.norm_le_norm_of_ae_le
  have he : ⇑(vectorLp (fun i => R i f)) =ᵐ[volume] asVector (fun i => R i f) :=
    (asVector_memLp (fun i => R i f)).coeFn_toLp
  have hh : ∀ᵐ x ∂volume, ∀ i, R i f x = direction (g x) i * f x :=
    ae_all_iff.mpr fun i => hr i f
  filter_upwards [he,hh] with x hx hhx
  have hvec : asVector (fun i => R i f) x = f x • direction (g x) :=
    PiLp.ext fun i => (hhx i).trans (mul_comm _ _)
  rw [hx,hvec,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (dir_le _)

theorem pull_witness (f : ι → X d p) {R : ι → ColumnCalc.End d p}
    (hr : Pulls (asVector f) R) :
    ∃ t : X d p, ‖t‖ ≤ ‖vectorLp f‖ ∧ ∀ i, R i t = f i := by
  let G := fun x => (‖asVector f x‖ : ℂ)
  have hg : MemLp G (lpIndex p) volume := by
    refine (asVector_memLp f).mono
      (Complex.continuous_ofReal.measurable.comp (vf_meas f).norm).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simp [G]
  let t := hg.toLp _
  have ht : ⇑t =ᵐ[volume] G := hg.coeFn_toLp
  refine ⟨t,?_,?_⟩
  · apply Lp.norm_le_norm_of_ae_le
    have he : ⇑(vectorLp f) =ᵐ[volume] asVector f := (asVector_memLp f).coeFn_toLp
    filter_upwards [he,ht] with x hx hx'
    simp [hx,hx',G]
  · intro i
    apply Lp.ext
    filter_upwards [hr i t,ht] with x hx hx'
    rw [hx,hx',mul_comm]
    exact congrArg (fun z : H ι => z i) (dir_smul (asVector f x))

theorem diagonal_general {θ A B : ℝ} (hp : 1 < p) (hu' : 1 < u) (hq : 1 < q)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (he : 1 / p = (1-θ) / u + θ / q)
    {U : ι → ColumnCalc.End d u} {V : ι → ColumnCalc.End d q} {W : ι → ColumnCalc.End d p}
    (huw : AgreeOnIntersection U W) (hvw : AgreeOnIntersection V W)
    (ha : 0 < A) (hb : 0 < B) (hu : DBound U A) (hv : DBound V B) :
    DBound W (A ^ (1-θ) * B ^ θ) := by
  intro f
  obtain ⟨R,hr⟩ := pull_exists u (vf_meas f)
  obtain ⟨S,hs⟩ := pull_exists q (vf_meas f)
  obtain ⟨T,ht⟩ := pull_exists p (vf_meas f)
  obtain ⟨t,ht',heq⟩ := pull_witness f ht
  have hm := hilbert_general hp hu' hq hθ hθ' he
    (pull_agree hr ht huw) (pull_agree hs ht hvw) ha hb
    (pull_bound hr ha.le hu) (pull_bound hs hb.le hv) t
  change ‖vectorLp (fun i => W i (T i t))‖ ≤ _ at hm
  simp_rw [heq] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left ht' (by positivity))

open Unconditional.DoubleSum
variable {J : Finset (Fin d)} {M : Column d → Column d}

def Implements (J : Finset (Fin d)) (M : Column d → Column d)
    (U : J → ColumnCalc.End d p) : Prop :=
  ∀ (f : Column d) (i : J) (v : X d p), ⇑v =ᵐ[volume] f i.val →
    ⇑(U i v) =ᵐ[volume] M f i.val

theorem implements_exists (hm : CompatibleColumn J M) (hp : 1 < p) :
    ∃ U : J → ColumnCalc.End d p, Implements J M U := by
  have hh (i : J) : ∃ T : ColumnCalc.End d p, ∀ (f : Column d) (v : X d p),
      ⇑v =ᵐ[volume] f i.val → ⇑(T v) =ᵐ[volume] M f i.val := by
    obtain ⟨_,hc,he⟩ := hm i i.property
    obtain ⟨T,ht⟩ := hc p hp
    exact ⟨T,fun f v hv => by rw [he]; exact ht v _ hv⟩
  choose U hu using hh
  exact ⟨U,fun f i v => hu i f v⟩

theorem implements_agree {U : J → ColumnCalc.End d p} {V : J → ColumnCalc.End d q}
    (hu : Implements J M U) (hv : Implements J M V) : AgreeOnIntersection U V := by
  intro i f g he
  let F : Column d := fun _ => ⇑g
  exact (hu F i f he).trans (hv F i g EventuallyEq.rfl).symm

theorem implements_iff {U : J → ColumnCalc.End d p} {A : ℝ} (hu : Implements J M U)
    (hp : 1 < p) (ha : 0 ≤ A) : colBound J p A M ↔ DBound U A := by
  classical
  constructor
  · intro hm v
    let f : Column d := fun j => if hj : j ∈ J then (v ⟨j,hj⟩ : Point d → ℂ) else 0
    have he : ∀ i : J, ⇑(v i) =ᵐ[volume] f i.val := fun i => by simp [f,i.property]
    have hf : ∀ j ∈ J, MemLp (f j) (ENNReal.ofReal p) volume := by
      intro j hj
      rw [← lpIndex_eq hp.le]
      exact (Lp.memLp (v ⟨j,hj⟩)).ae_eq (he ⟨j,hj⟩)
    rw [vector_norm J hp.le _ (M f) (fun i => hu f i (v i) (he i)), vector_norm J hp.le v f he]
    have hh := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (vector_finite J hp.le v f he)
      (a := ENNReal.ofReal A)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using ENNReal.toReal_mono hh (hm f hf).2
  · intro hm f hf
    have hi (i : J) : MemLp (f i.val) (lpIndex p) volume := by
      rw [lpIndex_eq hp.le]
      exact hf _ i.property
    let v := fun i => (hi i).toLp _
    have he (i : J) : ⇑(v i) =ᵐ[volume] f i.val := (hi i).coeFn_toLp
    have hv (i : J) : ⇑(U i (v i)) =ᵐ[volume] M f i.val := hu f i _ (he i)
    have h := hm v
    rw [vector_norm J hp.le _ (M f) hv, vector_norm J hp.le v f he] at h
    have hn := vector_finite J hp.le _ (M f) hv
    refine ⟨(show MemLp (squareFn J (M f)) (ENNReal.ofReal p) volume from
      lt_of_le_of_ne le_top hn).aestronglyMeasurable, ?_⟩
    rw [← ENNReal.toReal_le_toReal hn (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (vector_finite J hp.le v f he)),ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]
    exact h

theorem diagonal : DiagonalRieszThorin := by
  intro d J M hm p₀ p₁ q θ h₀ hq h₁ hθ hθ' he A B ha hb hA hB
  have hq' := h₀.trans hq
  have hp₁ := hq'.trans h₁
  obtain ⟨U,hu⟩ := implements_exists hm h₀
  obtain ⟨V,hv⟩ := implements_exists hm hp₁
  obtain ⟨W,hw⟩ := implements_exists hm hq'
  apply (implements_iff hw hq' (by positivity)).mpr
  exact diagonal_general hq' h₀ hp₁ hθ.le hθ'.le he (implements_agree hu hw)
    (implements_agree hv hw) ha hb ((implements_iff hu h₀ ha.le).mp hA)
    ((implements_iff hv hp₁ hb.le).mp hB)

end PilotLean.B.General

end
