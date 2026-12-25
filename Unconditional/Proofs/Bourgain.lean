module

public import Unconditional.Paper
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

noncomputable section
/-! A positive double sum estimate through single-coordinate translations. -/
namespace PilotLean.C.Bourgain
open MeasureTheory Unconditional Unconditional.DoubleSum Filter Real
open scoped ENNReal

variable {d p : ℕ} {s r : Finset (Fin d)} {t : ℝ} {i : Fin d}

def fill (s r : Finset (Fin d)) (z : Active r) : Active s :=
  fun i => if h : i.val ∈ r then z ⟨i.val,h⟩ else 0
def dens (t : ℝ) (z : Active r) := ∏ j, varphi t (z j)
def law (r : Finset (Fin d)) (t : ℝ) :=
  (volume : Measure (Active r)).withDensity (fun z => ENNReal.ofReal (dens t z))

theorem dens_nonneg (ht : 0 < t) (z : Active r) : 0 ≤ dens t z :=
  Finset.prod_nonneg fun _ _ => varphi_nonneg ht _
theorem dens_meas (r : Finset (Fin d)) (t : ℝ) :
    Measurable (fun z : Active r => ENNReal.ofReal (dens t z)) :=
  (continuous_finsetProd _ fun j _ => (continuous_varphi t).comp
    (continuous_apply j)).measurable.ennreal_ofReal

theorem law_prob (r : Finset (Fin d)) (ht : 0 < t) : IsProbabilityMeasure (law r t) := by
  have he : (∫ z : Active r, dens t z) = 1 := by
    rw [show (fun z : Active r => dens t z) = (fun z : Active r => ∏ i, varphi t (z i)) from rfl,
      integral_fintype_prod_volume_eq_pow (ι := r) (varphi t),integral_varphi ht,one_pow]
  have hi : Integrable (fun z : Active r => dens t z) :=
    Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (dens_nonneg ht)),he,ENNReal.ofReal_one]

theorem fill_meas (s r : Finset (Fin d)) : Measurable (fill s r) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j.val ∈ r
  · simp only [fill,dite_eq_left hj]; exact measurable_pi_apply _
  · simp only [fill,dite_eq_right hj]; exact measurable_const

theorem shear (s r : Finset (Fin d)) (ht : 0 < t) :
    MeasurePreserving (fun p : Active s × Active r => p.1 - fill s r p.2)
      (volume.prod (law r t)) volume := by
  have := law_prob r ht
  have hm : Measurable (fun p : Active s × Active r => p.1 - fill s r p.2) := (measurable_fst (α := Active s)).sub ((fill_meas s r).comp measurable_snd)
  refine ⟨hm,Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA,Measure.prod_apply_symm (hm hA)]
  have he (z : Active r) : volume ((fun x => (x,z)) ⁻¹'
      ((fun p : Active s × Active r => p.1 - fill s r p.2) ⁻¹' A)) = volume A := by
    change volume ((fun x => x - fill s r z) ⁻¹' A) = volume A
    simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-(fill s r z)) A
  simp_rw [he]
  simp

theorem moll_rep (s r : Finset (Fin d)) (ht : 0 < t) (f : Active s → ℝ) (x : Active s) :
    mollify s r t f x = ∫ z, f (x - fill s r z) ∂law r t := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (dens_meas r t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (dens_nonneg ht _)]
  rfl

theorem moll_pos (r : Finset (Fin d)) (ht : 0 < t) {f : Active s → ℝ}
    (hn : ∀ x, 0 ≤ f x) (x : Active s) : 0 ≤ mollify s r t f x := by
  rw [moll_rep s r ht]
  exact integral_nonneg fun _ => hn _

theorem moll_data (r : Finset (Fin d)) (ht : 0 < t) (hp : 0 < p) {f : Active s → ℝ}
    (hf : MemLp f (p : ℝ≥0∞) volume) :
    eLpNorm (mollify s r t f) p volume ≤ eLpNorm f p volume ∧
    ∀ᵐ x ∂volume, Integrable (fun z => dens t z * f (x - fill s r z)) := by
  have := law_prob r ht
  have hh := hf.comp_measurePreserving (shear s r ht)
  let F (u : Active s × Active r) := f (u.1 - fill s r u.2)
  have he : MemLp F (ENNReal.ofReal (p : ℝ)) (volume.prod (law r t)) := by
    rw [ENNReal.ofReal_natCast]; exact hh
  have h1 : 1 ≤ (p:ℝ≥0∞) := by exact_mod_cast hp
  have hq : 0 < (p:ℝ) := by positivity
  constructor
  · rw [show mollify s r t f = _ from funext (moll_rep s r ht f),
      ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (shear s r ht),
      ← ENNReal.ofReal_natCast]
    apply (ENNReal.rpow_le_rpow_iff hq).mp
    erw [norm_pow_eq hq he.aestronglyMeasurable.integral_prod_right',
      norm_pow_slices hq he.aestronglyMeasurable]
    apply lintegral_mono_ae
    filter_upwards [he.aestronglyMeasurable.prodMk_left] with x hx
    apply ENNReal.rpow_le_rpow _ hq.le
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    erw [← eLpNorm_one_eq_lintegral_eNorm hx, ENNReal.ofReal_natCast]
    exact eLpNorm_le_eLpNorm_of_exponent_le h1
  · filter_upwards [memLp_slices_ae hq he.ofReal] with x hx
    rw [ENNReal.ofReal_natCast] at hx
    have H := (hx.integrable h1).re
    rw [law,integrable_withDensity_iff_integrable_smul' (dens_meas r t)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at H
    simpa only [ENNReal.toReal_ofReal (dens_nonneg ht _),smul_eq_mul] using! H

def axis (s : Finset (Fin d)) (i : Fin d) (u : ℝ) : Active s :=
  fun j => if j.val = i then u else 0

def patch (s : Finset (Fin d)) (i : Fin d) (p : ℝ × Active (s.erase i)) : Active s :=
  axis s i p.1 + fill s (s.erase i) p.2

theorem axis_meas (s : Finset (Fin d)) (i : Fin d) : Measurable (axis s i) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j.val = i
  · simp [axis,hj]; exact measurable_id
  · simp [axis,hj]

theorem prod_erase {M : Type*} [CommMonoid M] (hi : i ∈ s) (f : s → M) :
    (∏ j, f j) = f ⟨i,hi⟩ * ∏ j : s.erase i, f ⟨j.val, (Finset.mem_erase.mp j.property).2⟩ := by
  let g (j : Fin d) := if hj : j ∈ s then f ⟨j,hj⟩ else 1
  have he (j : s) : f j = g j.val := by simp [g,j.property]
  simp_rw [he]
  rw [Finset.univ_eq_attach, Finset.univ_eq_attach, Finset.prod_attach,Finset.prod_attach]
  exact (Finset.mul_prod_erase s g hi).symm

theorem patch_preserving (hi : i ∈ s) :
    MeasurePreserving (patch s i) (volume.prod volume) volume := by
  have hm : Measurable (patch s i) :=
    ((axis_meas s i).comp measurable_fst).add ((fill_meas _ _).comp measurable_snd)
  refine ⟨hm, (Measure.pi_eq (μ := fun _ : s => (volume : Measure ℝ)) ?_).symm⟩
  intro A hA
  let B (j : s.erase i) := A ⟨j.val,(Finset.mem_erase.mp j.property).2⟩
  have he : patch s i ⁻¹' Set.univ.pi A = A ⟨i,hi⟩ ×ˢ Set.univ.pi B := by
    ext ⟨x,y⟩
    constructor
    · intro h
      constructor
      · simpa [patch,axis,fill] using h (⟨i,hi⟩ : s) trivial
      · intro j _
        have hh := Finset.mem_erase.mp j.property
        simpa [B,patch,axis,fill,hh.1,j.property] using h (⟨j.val,hh.2⟩ : s) trivial
    · rintro ⟨hx,hy⟩ ⟨j,hj⟩ _
      by_cases h : j = i
      · subst j
        simpa [patch,axis,fill] using hx
      · have hj' := Finset.mem_erase.mpr ⟨h,hj⟩
        simpa [B,patch,axis,fill,h,hj] using hy (⟨j,hj'⟩ : s.erase i) trivial
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA),he,Measure.prod_prod,volume_pi_pi]
  exact (prod_erase hi (fun j => volume (A j))).symm

theorem dens_patch (hi : i ∈ s) (t u : ℝ) (z : Active (s.erase i)) :
    dens t (patch s i (u,z)) = varphi t u * dens t z := by
  rw [dens,prod_erase hi]
  congr 1
  · simp [patch,axis,fill]
  · exact Finset.prod_congr rfl fun j _ => by
      have hh := Finset.mem_erase.mp j.property
      simp [patch,axis,fill,hh.1]

theorem moll_full (hi : i ∈ s) (ht : 0 < t) (hp : 0 < p) {f : Active s → ℝ}
    (hf : MemLp f (p : ℝ≥0∞) volume) :
    ∀ᵐ x ∂volume,
      Integrable (fun u => varphi t u * mollify s (s.erase i) t f (x-axis s i u)) ∧
      (∫ u, varphi t u * mollify s (s.erase i) t f (x-axis s i u)) = mollify s s t f x := by
  filter_upwards [(moll_data s ht hp hf).2] with x hx
  have he (z : Active s) : fill s s z = z := by
    funext j
    simp [fill,j.property]
  simp_rw [he] at hx
  let F (z : Active s) := dens t z * f (x-z)
  let G := F ∘ patch s i
  have hmp := patch_preserving hi
  have hF : Integrable F := hx
  have hG : Integrable G (volume.prod volume) := hmp.integrable_comp_of_integrable hF
  have hh (u : ℝ) : (∫ z, G (u,z)) = varphi t u * mollify s (s.erase i) t f (x-axis s i u) := by
    rw [mollify,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change dens t (patch s i (u,z)) * f (x-patch s i (u,z)) =
      varphi t u * (dens t z * f (x-axis s i u-fill s (s.erase i) z))
    rw [dens_patch hi, mul_assoc,sub_sub]
    rfl
  constructor
  · simpa only [hh] using hG.integral_prod_left
  · have hg := integral_prod G hG
    simp_rw [hh] at hg
    rw [← hg]
    have hm : (∫ p, F (patch s i p) ∂(volume.prod volume)) = ∫ z, F z := by
      have hi' := integral_map hmp.measurable.aemeasurable
        (show AEStronglyMeasurable F (Measure.map (patch s i) (volume.prod volume)) by rw [hmp.map_eq]; exact hF.1)
      rw [hmp.map_eq] at hi'
      exact hi'.symm
    refine hm.trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change F z = dens t z * f (x-fill s s z)
      rw [he]

theorem dens_shift (hi : i ∈ r) (ht : 0 < t) {u : ℝ} (hu : |u| ≤ t) (z : Active r) :
    dens t z ≤ 9 * dens t (z+axis r i u) := by
  rw [dens,dens,prod_erase hi,prod_erase hi]
  have he (j : r.erase i) :
      varphi t ((z+axis r i u) ⟨j.val,(Finset.mem_erase.mp j.property).2⟩) =
      varphi t (z ⟨j.val,(Finset.mem_erase.mp j.property).2⟩) := by
    simp [axis,(Finset.mem_erase.mp j.property).1]
  simp_rw [he]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => varphi_nonneg ht _)
  simpa [axis] using varphi_shift ht hu (z ⟨i,hi⟩)

theorem moll_shift (hi : i ∈ r) (ht : 0 < t) {u : ℝ} (hu : |u| ≤ t)
    {f : Active s → ℝ} (hn : ∀ x, 0 ≤ f x) {x : Active s}
    (hx : Integrable (fun z => dens t z * f (x - fill s r z))) :
    mollify s r t f (x-axis s i u) ≤ 9 * mollify s r t f x := by
  let F := fun z => dens t z * f (x - fill s r z)
  have he : mollify s r t f x = ∫ z, F (z + axis r i u) :=
    (integral_add_right_eq_self F (axis r i u)).symm
  have hg := (measurePreserving_add_right volume (axis r i u)).integrable_comp_of_integrable hx
  rw [he, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (dens_nonneg ht z) (hn _))
    (hg.const_mul _) (ae_of_all _ fun z => ?_)
  have hz : fill s r (z + axis r i u) = axis s i u + fill s r z := by
    funext j
    by_cases hj : j.val = i
    · simp [fill,axis,hj,hi,add_comm]
    · by_cases hr : j.val ∈ r <;> simp [fill,axis,hj,hr]
  change dens t z * f (x-axis s i u-fill s r z) ≤
    9 * (dens t (z+axis r i u) * f (x-fill s r (z+axis r i u)))
  rw [hz,sub_sub,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (dens_shift hi ht hu _) (hn _)

def line (i : Fin d) (t : ℝ) (f : Active s → ℝ) (x : Active s) :=
  ∫ u in Set.Icc (0:ℝ) t, f (x-axis s i u)

set_option maxHeartbeats 650000 in
theorem line_transfer (i : Fin d) (ht : 0 < t) {f : Active s → ℝ} (hf : Integrable f) :
    Integrable (line i t f) ∧ (∫ x, line i t f x) = t * ∫ x, f x ∧
      ∀ᵐ x ∂volume, IntegrableOn (fun u => f (x-axis s i u)) (Set.Icc (0:ℝ) t) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 t)
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict (Set.Icc (0:ℝ) t) from rfl, Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  let F (a : Active s × ℝ) := f (a.1 - axis s i a.2)
  have hmp : QuasiMeasurePreserving (fun a : Active s × ℝ => a.1 - axis s i a.2)
      (volume.prod μ) volume := by
    refine QuasiMeasurePreserving.prod_of_left
      (measurable_fst.sub ((axis_meas s i).comp measurable_snd)).aemeasurable ?_
    exact ae_of_all _ fun u => by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right volume (-(axis s i u))).quasiMeasurePreserving
  have hi : Integrable F (volume.prod μ) := by
    refine (integrable_prod_iff' (hf.1.comp_quasiMeasurePreserving hmp)).mpr
      ⟨ae_of_all _ (fun u => ?_),?_⟩
    · simpa only [Function.comp_def,sub_eq_add_neg] using
        (measurePreserving_add_right volume (-(axis s i u))).integrable_comp_of_integrable hf
    · have h (u : ℝ) : (∫ x, ‖F (x,u)‖) = ∫ x, ‖f x‖ :=
        integral_sub_right_eq_self (fun x => ‖f x‖) (axis s i u)
      change Integrable (fun u => ∫ x, ‖F (x,u)‖) μ
      simp_rw [h]
      exact integrable_const _
  refine ⟨hi.integral_prod_left,?_,hi.prod_right_ae⟩
  have he := integral_integral_swap (f := fun x u => f (x-axis s i u)) hi
  simp_rw [integral_sub_right_eq_self f] at he
  rw [show μ = (volume : Measure ℝ).restrict (Set.Icc 0 t) from rfl,setIntegral_const,
    Real.volume_real_Icc,sub_zero,max_eq_left ht.le] at he
  exact he

theorem varphi_floor (ht : 0 < t) {u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    1 ≤ (2*π*t) * varphi t u := by
  have hq := div_le_one_of_le₀ hu.2 ht.le
  have hu0 := hu.1
  have hh := pow_le_pow_left₀ (by positivity) hq 4
  have hs : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [varphi]
  field_simp
  linarith [pow_le_pow_left₀ hu0 hu.2 4, mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ t^4)]

abbrev Row (s : Finset (Fin d)) := Fin d → Active s → ℝ
def piece (t : ℝ) (h : Row s) (i : Fin d) := mollify s (s.erase i) t (h i)
def total (t : ℝ) (h : Row s) (x : Active s) := ∑ i ∈ s, piece t h i x
def lump (t : ℝ) (h : Row s) := mollify s s t (fun y => ∑ i ∈ s, h i y)

variable {h : Row s}

theorem piece_mem (ht : 0 < t) (hp : 0 < p) (hi : i ∈ s)
    (hm : ∀ i ∈ s, MemLp (h i) (p:ℝ≥0∞) volume) :
    MemLp (piece t h i) (p:ℝ≥0∞) volume :=
  ((moll_data _ ht hp (hm i hi)).1).trans_lt (hm i hi).eLpNorm_lt_top

theorem piece_pos (ht : 0 < t) (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x)
    (hi : i ∈ s) (x : Active s) : 0 ≤ piece t h i x :=
  moll_pos _ ht (hn i hi) x

theorem total_mem (ht : 0 < t) (hp : 0 < p)
    (hm : ∀ i ∈ s, MemLp (h i) (p:ℝ≥0∞) volume) :
    MemLp (total t h) (p:ℝ≥0∞) volume :=
  memLp_finsetSum s fun _ hi => piece_mem ht hp hi hm

theorem total_pos (ht : 0 < t) (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x)
    (x : Active s) : 0 ≤ total t h x := Finset.sum_nonneg fun _ hi => piece_pos ht hn hi x

theorem lump_mem (ht : 0 < t) (hp : 0 < p)
    (hm : ∀ i ∈ s, MemLp (h i) (p:ℝ≥0∞) volume) :
    MemLp (lump t h) (p:ℝ≥0∞) volume :=
  (moll_data s ht hp (memLp_finsetSum s hm)).1.trans_lt (memLp_finsetSum s hm).eLpNorm_lt_top

theorem lump_pos (ht : 0 < t) (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x)
    (x : Active s) : 0 ≤ lump t h x :=
  moll_pos _ ht (fun y => Finset.sum_nonneg fun i hi => hn i hi y) x

theorem lump_sum (ht : 0 < t) (hp : 0 < p)
    (hm : ∀ i ∈ s, MemLp (h i) (p:ℝ≥0∞) volume) :
    ∀ᵐ x ∂volume, (∑ i ∈ s, mollify s s t (h i) x) = lump t h x := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr (fun i hi =>
    (moll_data s ht hp (hm i hi)).2)] with x hx
  unfold lump mollify
  simp_rw [Finset.mul_sum]
  exact (integral_finsetSum s hx).symm

theorem pow_int {f : Active s → ℝ} (hf : MemLp f (p:ℝ≥0∞) volume) (hp : 0 < p)
    (hn : ∀ x, 0 ≤ f x) : Integrable (fun x => f x ^ p) := by
  simpa only [Real.norm_of_nonneg (hn _)] using hf.integrable_norm_pow hp.ne'

theorem split_num (q : ℕ) {u v w c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hc : 1 ≤ c) (hle : v-u ≤ 9 * w) :
    u * v^q ≤ 2^q * u^(q+1) + 18^q * w^q * (c*u) := by
  have hc0 : 0 ≤ c := by linarith
  by_cases hh : v ≤ 2*u
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hh q) hu).trans_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : v ≤ 18*w := by linarith
    calc
      _ ≤ (18*w)^q * (c*u) := by
        rw [mul_comm u]
        exact mul_le_mul (pow_le_pow_left₀ hv he q)
          (le_mul_of_one_le_left hu hc) hu (by positivity)
      _ = _ := by rw [mul_pow]

theorem piece_split (ht : 0 < t) (q : ℕ)
    (hm : ∀ i ∈ s, MemLp (h i) ((↑(q+1:ℕ)):ℝ≥0∞) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x) (hi : i ∈ s) :
    ∀ᵐ x ∂volume, ∀ u ∈ Set.Icc (0:ℝ) t,
      piece t h i (x-axis s i u) * total t h (x-axis s i u) ^ q ≤
        2^q * piece t h i (x-axis s i u) ^ (q+1) +
        (18^q * (2*π*t) * total t h x ^ q) *
          (varphi t u * piece t h i (x-axis s i u)) := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr (fun j hj =>
    (moll_data (s.erase j) ht (Nat.succ_pos q) (hm j hj)).2)] with x hx
  intro u hu
  let y := x-axis s i u
  have hle : total t h y - piece t h i y ≤ 9 * total t h x := by
    have e (z : Active s) : (∑ j ∈ s.erase i, piece t h j z) + piece t h i z = total t h z :=
      Finset.sum_erase_add _ _ hi
    rw [← e y,add_sub_cancel_right,← e x,mul_add,Finset.mul_sum]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (piece_pos ht hn hi x))
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    exact moll_shift (Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩) ht
      ((abs_of_nonneg hu.1).trans_le hu.2) (hn j hj') (hx j hj')
  exact (split_num q (piece_pos ht hn hi y) (total_pos ht hn y) (total_pos ht hn x)
    (varphi_floor ht hu) hle).trans_eq (by dsimp [y]; ring)

def cutPart (q : ℕ) (t : ℝ) (h : Row s) (i : Fin d) (x : Active s) :=
  piece t h i x * total t h x ^ q

def bigPart (q : ℕ) (t : ℝ) (h : Row s) (i : Fin d) (x : Active s) :=
  piece t h i x ^ (q+1)

theorem cut_int (ht : 0 < t) (q : ℕ)
    (hm : ∀ i ∈ s, MemLp (h i) ((↑(q+1:ℕ)):ℝ≥0∞) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x) (hi : i ∈ s) :
    Integrable (cutPart q t h i) := by
  have hp := Nat.succ_pos q
  have hi' := piece_mem ht hp hi hm
  have ht' := total_mem ht hp hm
  refine (pow_int ht' hp (total_pos ht hn)).mono'
    (hi'.aestronglyMeasurable.mul (ht'.aestronglyMeasurable.pow _)) ?_
  refine ae_of_all _ fun x => ?_
  have hle : piece t h i x ≤ total t h x :=
    Finset.single_le_sum (f := fun j => piece t h j x) (fun _ hj => piece_pos ht hn hj x) hi
  rw [cutPart,Real.norm_of_nonneg (mul_nonneg (piece_pos ht hn hi x)
    (pow_nonneg (total_pos ht hn x) q)),pow_succ']
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (total_pos ht hn x) _)

theorem big_int (ht : 0 < t) (q : ℕ)
    (hm : ∀ i ∈ s, MemLp (h i) ((↑(q+1:ℕ)):ℝ≥0∞) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x) (hi : i ∈ s) :
    Integrable (bigPart q t h i) :=
  pow_int (piece_mem ht (Nat.succ_pos q) hi hm) (Nat.succ_pos q) (piece_pos ht hn hi)

theorem line_split (ht : 0 < t) (q : ℕ)
    (hm : ∀ i ∈ s, MemLp (h i) ((↑(q+1:ℕ)):ℝ≥0∞) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x) (hi : i ∈ s) :
    ∀ᵐ x ∂volume,
      line i t (cutPart q t h i) x ≤
        2^q * line i t (bigPart q t h i) x +
        (18^q * (2*π*t) * total t h x ^ q) * mollify s s t (h i) x := by
  filter_upwards [piece_split ht q hm hn hi,
    (line_transfer i ht (big_int ht q hm hn hi)).2.2,
    moll_full hi ht (Nat.succ_pos q) (hm i hi)] with x hs hu hw
  let c := 18^q * (2*π*t) * total t h x ^ q
  let w := fun u => varphi t u * piece t h i (x-axis s i u)
  have hc : 0 ≤ c := by have := total_pos ht hn x; unfold c; positivity
  have hw' : Integrable w := hw.1
  have hw0 : 0 ≤ᵐ[volume] w := ae_of_all _ fun u =>
    mul_nonneg (varphi_nonneg ht _) (piece_pos ht hn hi _)
  have H := integral_mono_of_nonneg
    (f := fun u => cutPart q t h i (x-axis s i u))
    (ae_of_all _ (fun u => mul_nonneg (piece_pos ht hn hi _) (pow_nonneg (total_pos ht hn _) _)))
    ((hu.const_mul (2^q)).add ((hw'.integrableOn (s := Set.Icc (0:ℝ) t)).const_mul c))
    ((ae_restrict_mem measurableSet_Icc).mono hs)
  simp only [Pi.add_apply] at H
  rw [integral_add (hu.const_mul _) (hw'.integrableOn.const_mul _),
    integral_const_mul,integral_const_mul] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral hw' hw0).trans_eq hw.2) hc))

def factor (q : ℕ) : ℝ := 2 * (18^q * (2*π))

theorem factor_pos (q : ℕ) : 0 < factor q := by unfold factor; positivity

theorem absorb (q : ℕ) (ht : 0 < t) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (18^q * (2*π*t) * X^q) * Y ≤ t/2 * (X^(q+1) + (factor q)^(q+1) * Y^(q+1)) := by
  rw [← mul_pow]
  have h : 0 ≤ factor q * Y := mul_nonneg (factor_pos _).le hy
  have he : (18^q * (2*π*t) * X^q) * Y = t/2 * (X^q * (factor q * Y)) := by
    unfold factor; ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_succ,pow_succ]
  rcases le_total X (factor q * Y) with hle|hle
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hle q) h)
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hle (by positivity))
      (mul_nonneg (pow_nonneg h q) h)

theorem line_sum (ht : 0 < t) (q : ℕ)
    (hm : ∀ i ∈ s, MemLp (h i) ((↑(q+1:ℕ)):ℝ≥0∞) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x) :
    ∀ᵐ x ∂volume,
      (∑ i ∈ s, line i t (cutPart q t h i) x) ≤
        2^q * (∑ i ∈ s, line i t (bigPart q t h i) x) +
        t/2 * (total t h x^(q+1) + (factor q)^(q+1) * lump t h x^(q+1)) := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr (fun _ hi => line_split ht q hm hn hi),
    lump_sum ht (Nat.succ_pos q) hm] with x hx he
  have H := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,he] at H
  exact H.trans (add_le_add le_rfl (absorb q ht (total_pos ht hn x) (lump_pos ht hn x)))

theorem line_integrate (s : Finset (Fin d)) (ht : 0 < t) {f : Row s}
    (hi : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, line i t (f i) x) ∧
    (∫ x, ∑ i ∈ s, line i t (f i) x) = t * ∑ i ∈ s, ∫ x, f i x := by
  have hx (i) (h : i ∈ s) := (line_transfer i ht (hi i h)).1
  refine ⟨integrable_finsetSum s hx,?_⟩
  rw [integral_finsetSum s hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i h => (line_transfer i ht (hi i h)).2.1

theorem moment_algebra (ht : 0 < t) (q : ℕ) {X Y T : ℝ}
    (H : t * X ≤ 2^q * (t * T) + t/2 * (X + (factor q)^(q+1) * Y)) :
    X ≤ 2^(q+1) * T + (factor q)^(q+1) * Y := by
  apply le_of_mul_le_mul_left _ ht
  rw [pow_succ]
  linarith only [H]

theorem integrate_bound {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {X Y A B : E → ℝ} (a b c : ℝ)
    (ia : Integrable A μ) (ib : Integrable B μ) (ix : Integrable X μ) (iy : Integrable Y μ)
    (h : ∀ᵐ x ∂μ, A x ≤ a * B x + b * (X x + c * Y x)) :
    (∫ x, A x ∂μ) ≤ a * (∫ x, B x ∂μ) + b * ((∫ x, X x ∂μ) + c * (∫ x, Y x ∂μ)) := by
  have H := integral_mono_ae ia
    ((ib.const_mul a).add ((ix.add (iy.const_mul c)).const_mul b)) h
  simp only [Pi.add_apply] at H
  erw [integral_add (ib.const_mul _) ((ix.add (iy.const_mul _)).const_mul _),
    integral_const_mul,integral_const_mul,integral_add ix (iy.const_mul _),
    integral_const_mul] at H
  exact H

theorem moment (ht : 0 < t) (q : ℕ)
    (hm : ∀ i ∈ s, MemLp (h i) ((↑(q+1:ℕ)):ℝ≥0∞) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x) :
    (∫ x, total t h x^(q+1)) ≤
      2^(q+1) * (∑ i ∈ s, ∫ x, piece t h i x ^ (q+1)) +
      (factor q)^(q+1) * ∫ x, lump t h x^(q+1) := by
  have hp := Nat.succ_pos q
  have hu := pow_int (total_mem ht hp hm) hp (total_pos ht hn)
  have hv := pow_int (lump_mem ht hp hm) hp (lump_pos ht hn)
  have hc (i) (hi : i ∈ s) := cut_int ht q hm hn hi
  have hb (i) (hi : i ∈ s) := big_int ht q hm hn hi
  obtain ⟨ic,ec⟩ := line_integrate s (f := cutPart q t h) ht hc
  obtain ⟨ib,eb⟩ := line_integrate s (f := bigPart q t h) ht hb
  have H := integrate_bound (2^q) (t/2) ((factor q)^(q+1)) ic ib hu hv (line_sum ht q hm hn)
  rw [ec,eb,← integral_finsetSum s hc] at H
  have He (x : Active s) : ∑ i ∈ s, cutPart q t h i x = total t h x ^ (q+1) := by
    simp only [cutPart, ← Finset.sum_mul, pow_succ']
    rfl
  simp_rw [He] at H
  exact moment_algebra ht q H

theorem power_norm {f : Active s → ℝ} (hf : MemLp f (p:ℝ≥0∞) volume) (hp : 0 < p)
    (hn : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ^ p) = (eLpNorm f p volume)^p := by
  have he := eLpNorm_norm_rpow (μ := volume) (p := 1) f hf.aestronglyMeasurable
    (by positivity : 0 < (p:ℝ))
  have hi := pow_int hf hp hn
  simp only [Real.rpow_natCast, Real.norm_of_nonneg (hn _),one_mul, ENNReal.ofReal_natCast,
    ENNReal.rpow_natCast] at he
  rw [← he,eLpNorm_one_eq_lintegral_eNorm hi.1,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => pow_nonneg (hn x) _)]
  simp_rw [← ofReal_norm,Real.norm_of_nonneg (pow_nonneg (hn _) _)]

theorem norm_step (ht : 0 < t) (q : ℕ)
    (hm : ∀ i ∈ s, MemLp (h i) ((↑(q+1:ℕ)):ℝ≥0∞) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x) :
    (eLpNorm (total t h) (↑(q+1:ℕ)) volume)^(q+1) ≤
      (2:ℝ≥0∞)^(q+1) * (∑ i ∈ s, (eLpNorm (h i) (↑(q+1:ℕ)) volume)^(q+1)) +
      (ENNReal.ofReal (factor q))^(q+1) * (eLpNorm (lump t h) (↑(q+1:ℕ)) volume)^(q+1) := by
  have hp := Nat.succ_pos q
  have hx := power_norm (total_mem ht hp hm) hp (total_pos ht hn)
  have hy := power_norm (lump_mem ht hp hm) hp (lump_pos ht hn)
  have hpt (i) (hi : i ∈ s) : 0 ≤ ∫ x, piece t h i x^(q+1) :=
    integral_nonneg fun x => pow_nonneg (piece_pos ht hn hi x) _
  have hyt : 0 ≤ ∫ x, lump t h x^(q+1) := integral_nonneg fun x => pow_nonneg (lump_pos ht hn x) _
  have hq := (factor_pos q).le
  have H := ENNReal.ofReal_le_ofReal (moment ht q hm hn)
  rw [hx,ENNReal.ofReal_add (mul_nonneg (by positivity) (Finset.sum_nonneg hpt)) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_pow hq, ENNReal.ofReal_ofNat,hy,
    ENNReal.ofReal_sum_of_nonneg hpt] at H
  refine H.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) bot_le) le_rfl)
  intro i hi
  rw [power_norm (piece_mem ht hp hi hm) hp (piece_pos ht hn hi)]
  exact ENNReal.pow_le_pow_left (moll_data (s.erase i) ht hp (hm i hi)).1

theorem root_estimate (q : ℕ) {X Y S T : ℝ≥0∞}
    (H : X^(q+1) ≤ 2^(q+1) * T + (ENNReal.ofReal (factor q))^(q+1) * Y^(q+1))
    (hy : Y ≤ S) :
    X ≤ ENNReal.ofReal (2 + factor q) * (S + T ^ (((q+1:ℕ) : ℝ)⁻¹)) := by
  have ha : 0 < (↑(q+1:ℕ) : ℝ) := by positivity
  apply (ENNReal.rpow_le_rpow_iff ha).mp
  rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast,ENNReal.ofReal_add (by norm_num)
    (factor_pos q).le,ENNReal.ofReal_ofNat]
  refine H.trans ?_
  have hroot : T = (T ^ (((q+1:ℕ) : ℝ)⁻¹)) ^ (q+1) := by
    rw [← ENNReal.rpow_mul_natCast,inv_mul_cancel₀ ha.ne',ENNReal.rpow_one]
  conv_lhs => lhs; rhs; rw [hroot]
  rw [← mul_pow,← mul_pow]
  refine (pow_add_pow_le bot_le bot_le (Nat.succ_ne_zero q)).trans
    (ENNReal.pow_le_pow_left ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left le_add_self bot_le)
    (mul_le_mul_of_nonneg_left (hy.trans le_self_add) bot_le)

theorem estimate (ht : 0 < t) (hp : 0 < p)
    (hm : ∀ i ∈ s, MemLp (h i) (p:ℝ≥0∞) volume)
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ h i x) {S : ℝ≥0∞}
    (hy : eLpNorm (lump t h) p volume ≤ S) :
    eLpNorm (total t h) p volume ≤ ENNReal.ofReal (2 + factor (p-1)) *
      (S + (∑ i ∈ s, eLpNorm (h i) p volume ^ p) ^ ((p:ℝ)⁻¹)) := by
  cases p with
  | zero => exact (lt_irrefl _ hp).elim
  | succ q => exact root_estimate q (norm_step ht q hm hn) hy

theorem bourgain : BourgainFull := by
  intro k
  by_cases hk : k = 0
  · subst k
    refine ⟨1,one_pos,?_⟩
    intro d s t ht _ h hm _
    have hi : index 0 = (↑(1:ℕ) : ℝ≥0∞) := by simp [index]
    simp only [hi,pow_zero,pow_one,Finset.range_zero,Finset.sum_empty,zero_add,
      ENNReal.ofReal_one,one_mul,Nat.cast_one,inv_one,ENNReal.rpow_one]
    rw [hi] at hm
    have H := eLpNorm_sum_le (s := s) (f := piece t h)
      (μ := volume) (p := 1) le_rfl
    rw [show (∑ i ∈ s, piece t h i) = (fun x => ∑ i ∈ s, piece t h i x) by ext x; simp only [Finset.sum_apply]] at H
    refine H.trans (Finset.sum_le_sum fun i hi' => ?_)
    have H' := (moll_data (s.erase i) ht one_pos (hm i hi')).1
    rw [Nat.cast_one] at H'
    exact H'
  refine ⟨2 + factor (2^k-1), add_pos (by norm_num) (factor_pos _),?_⟩
  intro d s t ht _ h hm hn
  have hi : index k = (↑(2^k:ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
  rw [hi] at hm ⊢
  apply estimate ht (by positivity) hm hn
  let T (j : ℕ) := (eLpNorm (mollify s s t (fun y => ∑ i ∈ s, (h i y) ^ (2^j : ℕ)))
    ((↑(2^k:ℕ) : ℝ≥0∞) / index j) volume) ^ (((2^j : ℕ) : ℝ)⁻¹)
  have he : T 0 = eLpNorm (lump t h) (↑(2^k:ℕ)) volume := by simp [T,index,lump]
  exact he.symm.le.trans (Finset.single_le_sum (f := T) (fun _ _ => bot_le)
    (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk)))

end PilotLean.C.Bourgain

end
