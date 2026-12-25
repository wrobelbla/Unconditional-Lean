module

public import Unconditional.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Coordinate sections of unconditional bodies (§5)

The coordinate of the base point on the axis being varied is ignored. This
allows us to state the geometric facts on the whole body first, and then to
pass to the coordinate hyperplane. The half-length is zero for an empty slice.
-/

noncomputable section

open MeasureTheory Function Set

namespace Unconditional.Body

variable {d : ℕ} (G : Body d) (i : Fin d)

/-- Section of G through z, parametrized by the i-th coordinate. -/
def coordSection (z : Point d) : Set ℝ :=
  {t | update z i t ∈ G.carrier}

/-- The half-length gᵢ of the coordinate section. -/
def halfLength (z : Point d) : ℝ := sSup (G.coordSection i z)

@[simp] theorem coordSection_update (z : Point d) (t : ℝ) :
    G.coordSection i (update z i t) = G.coordSection i z := by
  ext s
  simp [coordSection]

theorem coordSection_nonempty {z : Point d} (hz : z ∈ G.carrier) :
    (G.coordSection i z).Nonempty :=
  ⟨z i, by simpa [coordSection] using hz⟩

theorem coordSection_compact (z : Point d) : IsCompact (G.coordSection i z) := by
  have hc : Continuous (fun t : ℝ => update z i t) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp only [update_self]
      exact continuous_id
    · simp only [update_of_ne hj]
      exact continuous_const
  have hp : IsCompact ((fun x : Point d => x i) '' G.carrier) :=
    G.compact.image (continuous_apply i)
  apply hp.of_isClosed_subset (G.compact.isClosed.preimage hc)
  exact fun t ht => ⟨update z i t, ht, update_self _ _ _⟩

theorem neg_mem_coordSection {z : Point d} {t : ℝ} (ht : t ∈ G.coordSection i z) :
    -t ∈ G.coordSection i z := by
  let ε := fun j : Fin d => decide (j = i)
  have he : reflect ε (update z i t) = update z i (-t) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [reflect, ε]
    · simp [reflect, ε, hj]
  change update z i (-t) ∈ G.carrier
  rw [← he]
  exact G.signs ε _ ht

theorem update_combination (x y : Point d) (a b s t : ℝ) :
    update (a • x + b • y) i (a • s + b • t) =
      a • update x i s + b • update y i t := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [update_of_ne hj]

theorem coordSection_convex (z : Point d) : Convex ℝ (G.coordSection i z) := by
  intro s hs t ht a b ha hb hab
  change update z i (a • s + b • t) ∈ G.carrier
  have h := update_combination i z z a b s t
  rw [← add_smul, hab, one_smul] at h
  rw [h]
  exact G.convex hs ht ha hb hab

theorem halfLength_mem {z : Point d} (hz : (G.coordSection i z).Nonempty) :
    G.halfLength i z ∈ G.coordSection i z :=
  (G.coordSection_compact i z).sSup_mem hz

theorem le_halfLength {z : Point d} {t : ℝ} (ht : t ∈ G.coordSection i z) :
    t ≤ G.halfLength i z :=
  le_csSup (G.coordSection_compact i z).bddAbove ht

theorem halfLength_nonneg (z : Point d) : 0 ≤ G.halfLength i z := by
  rcases (G.coordSection i z).eq_empty_or_nonempty with h | h
  · simp [halfLength, h]
  · have hm := G.halfLength_mem i h
    linarith [G.le_halfLength i (G.neg_mem_coordSection i hm)]

/-- The interval description in §5, also valid for one-point sections. -/
theorem coordSection_eq_Icc {z : Point d} (hz : (G.coordSection i z).Nonempty) :
    G.coordSection i z = Icc (-G.halfLength i z) (G.halfLength i z) := by
  apply Subset.antisymm
  · intro t ht
    exact ⟨neg_le.mp (G.le_halfLength i (G.neg_mem_coordSection i ht)),
      G.le_halfLength i ht⟩
  · have hm := G.halfLength_mem i hz
    exact (G.coordSection_convex i z).ordConnected.out (G.neg_mem_coordSection i hm) hm

theorem update_zero_mem {z : Point d} (hz : z ∈ G.carrier) :
    update z i 0 ∈ G.carrier := by
  change (0 : ℝ) ∈ G.coordSection i z
  rw [G.coordSection_eq_Icc i (G.coordSection_nonempty i hz)]
  exact ⟨neg_nonpos.mpr (G.halfLength_nonneg i z), G.halfLength_nonneg i z⟩

/-- Concavity holds on the whole body, in particular on G ∩ eᵢᗮ. -/
theorem halfLength_concave : ConcaveOn ℝ G.carrier (G.halfLength i) := by
  refine ⟨G.convex, ?_⟩
  intro x hx y hy a b ha hb hab
  apply G.le_halfLength
  change update _ _ _ ∈ G.carrier
  rw [update_combination]
  exact G.convex (G.halfLength_mem i (G.coordSection_nonempty i hx))
    (G.halfLength_mem i (G.coordSection_nonempty i hy)) ha hb hab

/-- Length of the section, with the empty case included. -/
theorem coordSection_volume (z : Point d) :
    volume.real (G.coordSection i z) = 2 * G.halfLength i z := by
  rcases (G.coordSection i z).eq_empty_or_nonempty with h | h
  · simp [halfLength, h]
  · rw [G.coordSection_eq_Icc i h, Real.volume_real_Icc_of_le
        (neg_le_self (G.halfLength_nonneg i z))]
    ring



/-- The extension of gᵢ by zero off the projection is Borel measurable.
For a positive threshold r the superlevel set is a closed slice of G. -/
theorem halfLength_measurable : Measurable (G.halfLength i) := by
  apply measurable_of_Ici
  intro r
  by_cases hr : r ≤ 0
  · have h : G.halfLength i ⁻¹' Ici r = univ :=
      eq_univ_of_forall (fun z => hr.trans (G.halfLength_nonneg i z))
    rw [h]
    exact MeasurableSet.univ
  · have h : G.halfLength i ⁻¹' Ici r = (fun z : Point d => update z i r) ⁻¹' G.carrier := by
      ext z
      change r ≤ G.halfLength i z ↔ r ∈ G.coordSection i z
      refine ⟨fun hz => ?_, G.le_halfLength i⟩
      rcases (G.coordSection i z).eq_empty_or_nonempty with hem | hn
      · simp [halfLength, hem, hr] at hz
      · rw [G.coordSection_eq_Icc i hn]
        exact ⟨(neg_nonpos.mpr (G.halfLength_nonneg i z)).trans (le_of_not_ge hr), hz⟩
    rw [h]
    apply G.compact.measurableSet.preimage
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · subst j
      simp only [update_self]
      exact measurable_const
    · simp only [update_of_ne hj]
      exact measurable_pi_apply j

section Slicing

variable {n : ℕ} (K : Body (n + 1)) (k : Fin (n + 1))

/-- Identify the hyperplane xₖ = 0 with ℝⁿ by inserting a zero. -/
def basePoint (z : Point n) : Point (n + 1) :=
  Fin.insertNth (α := fun _ => ℝ) k 0 z

theorem insert_eq_update (t : ℝ) (z : Point n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm (t, z) =
    update (basePoint k z) k t := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α := fun _ => ℝ) k t z = _
  funext j
  by_cases hj : j = k
  · subst j
    simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [basePoint]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fubini in the coordinates determined by k. -/
def sliceIntegral (f : Point (n + 1) → E) (z : Point n) : E :=
  ∫ t in K.coordSection k (basePoint k z), f (update (basePoint k z) k t)

theorem fubini_coordinate {f : Point (n + 1) → E} (hf : IntegrableOn f K.carrier) :
    Integrable (K.sliceIntegral k f) ∧
    (∫ x in K.carrier, f x) = ∫ z, K.sliceIntegral k f z := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Point n)))
      volume := (volume_preserving_piFinSuccAbove (fun _ => ℝ) k).symm
  have hm := K.compact.measurableSet
  have hi := (he.integrable_comp_emb e.measurableEmbedding).mpr
    ((integrable_indicator_iff hm).mpr hf)
  have heq : K.sliceIntegral k f = fun z : Point n =>
      ∫ t : ℝ, (K.carrier.indicator f ∘ e) (t, z) := by
    funext z
    unfold sliceIntegral
    rw [← integral_indicator (K.coordSection_compact k _).measurableSet]
    apply integral_congr_ae
    filter_upwards with t
    rw [Function.comp_apply, show e (t, z) = update (basePoint k z) k t from
      insert_eq_update k t z]
    rfl
  rw [heq]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_indicator hm, ← he.integral_comp', ← integral_prod_symm _ hi]
  rfl


/-- The central hyperplane section Gₖ in its intrinsic coordinates. -/
def base : Set (Point n) := {z | basePoint k z ∈ K.carrier}

def radius (z : Point n) : ℝ := K.halfLength k (basePoint k z)

theorem basePoint_continuous : Continuous (basePoint k) := by
  apply continuous_pi
  intro j
  by_cases hj : j = k
  · subst j
    simp only [basePoint, Fin.insertNth_apply_same]
    exact continuous_const
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [basePoint, Fin.insertNth_apply_succAbove]
    exact continuous_apply l

theorem base_compact : IsCompact (K.base k) := by
  let drop := fun x : Point (n + 1) => fun j : Fin n => x (k.succAbove j)
  have hc : Continuous drop := continuous_pi fun j => continuous_apply (k.succAbove j)
  apply (K.compact.image hc).of_isClosed_subset (K.compact.isClosed.preimage
    (basePoint_continuous k))
  intro z hz
  exact ⟨basePoint k z, hz, by funext l; simp [drop, basePoint]⟩

theorem radius_nonneg (z : Point n) : 0 ≤ K.radius k z :=
  K.halfLength_nonneg k _

theorem radius_measurable : Measurable (K.radius k) :=
  (K.halfLength_measurable k).comp (basePoint_continuous k).measurable

theorem radius_outside {z : Point n} (hz : z ∉ K.base k) : K.radius k z = 0 := by
  have he : K.coordSection k (basePoint k z) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    have hu := K.update_zero_mem k (z := update (basePoint k z) k t) ht
    rw [update_idem] at hu
    have hz0 : update (basePoint k z) k 0 = basePoint k z := by
      simpa only [basePoint, Fin.insertNth_apply_same] using update_eq_self k (basePoint k z)
    rw [hz0] at hu
    exact hz hu
  simp [radius, halfLength, he]

/-- The volume identity of §5 in the intrinsic (d-1)-dimensional measure. -/
theorem radius_integral :
    Integrable (K.radius k) ∧
    2 * (∫ z in K.base k, K.radius k z) = volume.real K.carrier := by
  obtain ⟨hi, he⟩ := K.fubini_coordinate k (f := fun _ => (1 : ℝ))
    ((integrableOn_const_iff (by finiteness)).mpr (Or.inr K.compact.measure_lt_top))
  have hs : K.sliceIntegral k (fun _ => (1 : ℝ)) = fun z => 2 * K.radius k z := by
    funext z
    rw [sliceIntegral, setIntegral_const, smul_eq_mul, mul_one, coordSection_volume]
    rfl
  rw [hs] at hi he
  refine ⟨?_, ?_⟩
  · have hh := hi.const_mul (2 : ℝ)⁻¹
    simpa only [inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using hh
  · rw [setIntegral_const, smul_eq_mul, mul_one, integral_const_mul] at he
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hz => K.radius_outside k hz)]
    exact he.symm

theorem radius_normalization (hvol : volume K.carrier = 1) :
    2 * (∫ z in K.base k, K.radius k z) = 1 := by
  rw [(K.radius_integral k).2, Measure.real, hvol, ENNReal.toReal_one]

end Slicing

/-- A one-dimensional comparison on all symmetric intervals lifts to
the entire body against a nonnegative factor independent of coordinate i. -/
theorem coordinate_comparison (F : Point d → ℝ) (f g : ℝ → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hFi : ∀ (x : Point d) (y : ℝ), F (update x i y) = F x)
    (hf : IntegrableOn (fun x => F x * f (x i)) G.carrier)
    (hg : IntegrableOn (fun x => F x * g (x i)) G.carrier)
    (hcomp : ∀ s : ℝ, 0 ≤ s → (∫ y in Icc (-s) s, f y) ≤ ∫ y in Icc (-s) s, g y) :
    (∫ x in G.carrier, F x * f (x i)) ≤ ∫ x in G.carrier, F x * g (x i) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨hfl, hfe⟩ := G.fubini_coordinate i hf
    obtain ⟨hgl, hge⟩ := G.fubini_coordinate i hg
    rw [hfe, hge]
    apply integral_mono hfl hgl
    intro z
    simp only [sliceIntegral, hFi, update_self, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hF _)
    rcases (G.coordSection i (basePoint i z)).eq_empty_or_nonempty with h | h
    · simp [h]
    · rw [G.coordSection_eq_Icc i h]
      exact hcomp _ (G.halfLength_nonneg i _)

end Unconditional.Body
