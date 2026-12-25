module

public import Unconditional.Traces
public import Unconditional.Projection
public import Unconditional.LongSections

@[expose] public section

/-!
# Lemma 5.3 in the ambient space

The coordinate `k` is filled in by `Fin.insertNth`. In particular the
right hand side of the estimate integrates over the original body with
ambient volume, and both endpoint contributions use intrinsic volume
on the coordinate projection.
-/

noncomputable section
namespace Unconditional.Body
open Function MeasureTheory Filter Set

variable {n : ℕ} (K : Body (n + 1)) (k : Fin (n + 1))
    (f : Point (n + 1) → ℂ) (x : Point (n + 1))

/-- The vector with entry `y` in the selected coordinate and zero elsewhere. -/
def axis (y : ℝ) : Point (n + 1) := update 0 k y

/-- Input to the projected version of the lemma at centre `x`. -/
def lineInput (z : Point n) (y : ℝ) : ℂ :=
  f (x - Fin.insertNth (α := fun _ => ℝ) k y z)

theorem lineInput_continuous (hf : Continuous f) :
    Continuous (uncurry (lineInput k f x)) := by
  have hc : Continuous (fun p : Point n × ℝ =>
      Fin.insertNth (α := fun _ => ℝ) k p.2 p.1) := by
    apply continuous_pi
    intro j
    by_cases hj : j = k
    · subst j
      simp only [Fin.insertNth_apply_same]
      exact continuous_snd
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply l).comp continuous_fst
  exact hf.comp (continuous_const.sub hc)

theorem lineInput_shift (z : Point n) (y s : ℝ) :
    lineInput k f x z (y + s) = f (x - axis k y - update (basePoint k z) k s) := by
  have he : Fin.insertNth (α := fun _ => ℝ) k (y + s) z =
      axis k y + update (basePoint k z) k s := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [axis]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [axis, basePoint]
  rw [lineInput, he, sub_add_eq_sub_sub]

/-- At every shift the projected integral on the right of Lemma 5.3
is exactly the integral over the whole body. -/
theorem sectionTerm_eq_body (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) (t y : ℝ) :
    (∫ z in K.base k, sectionTerm (K.radius k) (lineInput k f x) r t z y) =
      varphi t y * ∫ u in K.carrier, ‖f (x - axis k y - u)‖ ^ r := by
  let G := fun u => ‖f (x - axis k y - u)‖ ^ r
  have hG : Continuous G :=
    (hf.comp (continuous_const.sub continuous_id)).norm.rpow_const (fun _ => Or.inr hr)
  have he := (K.fubini_coordinate k (f := G) (hG.continuousOn.integrableOn_compact
    K.compact)).2
  have hslice (z : Point n) : K.sliceIntegral k G z =
      ∫ s in Icc (-(K.radius k z)) (K.radius k z), ‖lineInput k f x z (y + s)‖ ^ r := by
    rcases (K.coordSection k (basePoint k z)).eq_empty_or_nonempty with h | h
    · simp [sliceIntegral, radius, halfLength, h]
    · rw [sliceIntegral, K.coordSection_eq_Icc k h]
      simp_rw [lineInput_shift]
      rfl
  change _ = varphi t y * ∫ u in K.carrier, G u
  rw [he]
  simp_rw [sectionTerm, hslice]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  simp [K.radius_outside k hz]

/-- Signed convolution with the two endpoints of sufficiently long sections.
The lower endpoint carries a positive sign in `∂ₖ 𝟙_K`. -/
def longBoundary (h : ℝ) (f : Point (n + 1) → ℂ) (x : Point (n + 1)) : ℂ :=
  (∫ z in {z | h ≤ K.radius k z}, lineInput k f x z (-(K.radius k z))
    ∂(volume.restrict (K.base k))) -
  (∫ z in {z | h ≤ K.radius k z}, lineInput k f x z (K.radius k z)
    ∂(volume.restrict (K.base k)))

theorem longBoundary_shift (h y : ℝ) :
    K.longBoundary k h f (x - axis k y) =
      (∫ z in {z | h ≤ K.radius k z}, lineInput k f x z (y - K.radius k z)
        ∂(volume.restrict (K.base k))) -
      (∫ z in {z | h ≤ K.radius k z}, lineInput k f x z (y + K.radius k z)
        ∂(volume.restrict (K.base k))) := by
  have hs : ∀ z s, lineInput k f (x - axis k y) z s = lineInput k f x z (y + s) := by
    intro z s
    rw [lineInput_shift, lineInput]
    have hi : Fin.insertNth (α := fun _ => ℝ) k s z =
        update (basePoint k z) k s := insert_eq_update k s z
    rw [hi]
  simp_rw [longBoundary, hs, sub_eq_add_neg]

/-- The ambient long-section inequality under explicit change-of-order
hypotheses. The measure on the right is genuine `(n+1)`-dimensional volume. -/
theorem longBoundary_estimate_of_trace (D : ℝ) (hBN : DistributionBounds D)
    (hBM : BrunnMinkowski) (hK : Isotropic K) (hf : Continuous f)
    {r h t : ℝ} (hr : 2 ≤ r) (hh : 0 < h) (hh' : h ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (H : TraceConditions (volume.restrict (K.base k)) (K.radius k) (lineInput k f x) r t h) :
    (∫ y : ℝ, ‖K.longBoundary k h f (x - axis k y)‖ ^ r * varphi t y) ≤
      (2 ^ r * sectionWeightFactor D r h) * (18 / t) *
        ∫ y : ℝ, varphi t y * ∫ u in K.carrier, ‖f (x - axis k y - u)‖ ^ r := by
  let : IsFiniteMeasure (volume.restrict (K.base k)) :=
    isFiniteMeasure_restrict.mpr (K.base_compact k).measure_lt_top.ne
  obtain ⟨hm, hi, hn, hu, hl, hM⟩ := K.projection_geometry k D hBN hBM hK
  have he := long_section_estimate hm hi hn hu hl hM hr hh hh' ht ht' H
  simp_rw [K.longBoundary_shift k f x, ← K.sectionTerm_eq_body k f x hf (by linarith : 0 ≤ r)]
  exact he

/-- Finiteness of the smoothed left hand side for bounded continuous data. -/
theorem longBoundary_integrable (hf : Continuous f) {B : ℝ} (hb : ∀ u, ‖f u‖ ≤ B)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (h : ℝ) :
    Integrable (fun y : ℝ => ‖K.longBoundary k h f (x - axis k y)‖ ^ r * varphi t y) := by
  let : IsFiniteMeasure (volume.restrict (K.base k)) :=
    isFiniteMeasure_restrict.mpr (K.base_compact k).measure_lt_top.ne
  let μ := (volume.restrict (K.base k)).restrict {z | h ≤ K.radius k z}
  let T (a y : ℝ) := ∫ z, lineInput k f x z (y + a * K.radius k z) ∂μ
  have hm (a : ℝ) : Measurable (T a) := by
    have hm' : Measurable (fun p : ℝ × Point n =>
        lineInput k f x p.2 (p.1 + a * K.radius k p.2)) :=
      (lineInput_continuous k f x hf).measurable.comp
        (measurable_snd.prodMk (measurable_fst.add
          (measurable_const.mul ((K.radius_measurable k).comp measurable_snd))))
    exact hm'.stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun y : ℝ => K.longBoundary k h f (x - axis k y)) =
      (fun y => T (-1) y - T 1 y) := by
    funext y
    rw [K.longBoundary_shift k f x]
    simp only [T, μ, neg_one_mul, sub_eq_add_neg, one_mul]
  have hnorm (a y : ℝ) : ‖T a y‖ ≤ B * μ.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ => hb _)
  have hme : Measurable (fun y : ℝ => K.longBoundary k h f (x - axis k y)) := by
    rw [he]
    exact (hm (-1)).sub (hm 1)
  apply ((integrable_varphi ht).const_mul ((B * μ.real univ + B * μ.real univ) ^ r)).mono'
    ((hme.norm.pow_const r).mul (continuous_varphi t).measurable).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  have hbound := (norm_sub_le _ _).trans (add_le_add (hnorm (-1) y) (hnorm 1 y))
  have hy : K.longBoundary k h f (x - axis k y) = T (-1) y - T 1 y := congrFun he y
  rw [Pi.mul_apply, hy, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (varphi_nonneg ht y))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hbound hr)
    (varphi_nonneg ht y)

/-- Finiteness of the right hand side of the same estimate, by Fubini. -/
theorem longBoundary_input_integrable (hf : Continuous f) {B : ℝ} (hb : ∀ u, ‖f u‖ ≤ B)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    Integrable (fun y : ℝ => varphi t y * ∫ u in K.carrier, ‖f (x - axis k y - u)‖ ^ r) := by
  let : IsFiniteMeasure (volume.restrict (K.base k)) :=
    isFiniteMeasure_restrict.mpr (K.base_compact k).measure_lt_top.ne
  have H : TraceConditions (volume.restrict (K.base k)) (K.radius k) (lineInput k f x) r t 1 :=
    traceConditions_of_bounded (K.radius_measurable k) (K.radius_integral k).1.integrableOn
      (K.radius_nonneg k) ht hr (lineInput_continuous k f x hf).measurable (fun _ _ => hb _)
  simp_rw [← K.sectionTerm_eq_body k f x hf hr]
  exact H.bodyIntegral.integral_prod_right

/-- Lemma 5.3 for bounded continuous data. The constant depends only on
the distribution bound and `r`, with the explicit cutoff factor at `r=2`. -/
theorem longBoundary_estimate (D : ℝ) (hBN : DistributionBounds D)
    (hBM : BrunnMinkowski) (hK : Isotropic K) (hf : Continuous f)
    {B : ℝ} (hb : ∀ u, ‖f u‖ ≤ B)
    {r h t : ℝ} (hr : 2 ≤ r) (hh : 0 < h) (hh' : h ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ y : ℝ, ‖K.longBoundary k h f (x - axis k y)‖ ^ r * varphi t y) ≤
      (2 ^ r * sectionWeightFactor D r h) * (18 / t) *
        ∫ y : ℝ, varphi t y * ∫ u in K.carrier, ‖f (x - axis k y - u)‖ ^ r := by
  let : IsFiniteMeasure (volume.restrict (K.base k)) :=
    isFiniteMeasure_restrict.mpr (K.base_compact k).measure_lt_top.ne
  refine K.longBoundary_estimate_of_trace k f x D hBN hBM hK hf hr hh hh' ht ht' ?_
  exact traceConditions_of_bounded (K.radius_measurable k) (K.radius_integral k).1.integrableOn
    (K.radius_nonneg k) ht (by linarith) (lineInput_continuous k f x hf).measurable
    (fun z y => hb _)

end Unconditional.Body
