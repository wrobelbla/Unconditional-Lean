module

public import Unconditional.Paper
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-! Multiplicative Brunn–Minkowski by successive cuts of compact sets. -/

open MeasureTheory Set Unconditional
open scoped ENNReal
noncomputable section
namespace PilotLean.A
variable {d : ℕ} {a b : ℝ} {A B : Set (Point d)}

/-- Weighted Minkowski sum, in the convention of UniformLaw. -/
def mix (a b : ℝ) (A B : Set (Point d)) : Set (Point d) :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = a • x + b • y}

/-- Decompose every point of the interpolated box coordinate by coordinate. -/
theorem box_subset (ha : 0 < a) (hb : 0 < b) {l u r v : Point d}
    (h : l ≤ u) (k : r ≤ v) :
    Icc (a • l + b • r) (a • u + b • v) ⊆ mix a b (Icc l u) (Icc r v) := by
  intro z hz
  have hp (i : Fin d) : ∃ x ∈ Icc (l i) (u i), ∃ y ∈ Icc (r i) (v i),
      z i = a * x + b * y := by
    have H : z i ∈ Icc (a * l i + b * r i) (a * u i + b * v i) := ⟨hz.1 i, hz.2 i⟩
    rw [← Icc_add_Icc (mul_le_mul_of_nonneg_left (h i) ha.le)
      (mul_le_mul_of_nonneg_left (k i) hb.le)] at H
    obtain ⟨s,hs,t,ht,hst⟩ := H
    refine ⟨s/a, ⟨(le_div_iff₀' ha).mpr hs.1, (div_le_iff₀' ha).mpr hs.2⟩,
      t/b, ⟨(le_div_iff₀' hb).mpr ht.1, (div_le_iff₀' hb).mpr ht.2⟩, ?_⟩
    rwa [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', eq_comm]
  choose x hx y hy he using hp
  exact ⟨x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, y,
    ⟨fun i => (hy i).1, fun i => (hy i).2⟩, funext he⟩

/-- AM–GM applied separately to each side. Includes zero lengths and dimension zero. -/
theorem boxes (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) {l u r v : Point d}
    (h : l ≤ u) (k : r ≤ v) :
    volume (Icc l u) ^ a * volume (Icc r v) ^ b ≤ volume (mix a b (Icc l u) (Icc r v)) := by
  refine le_trans ?_ (measure_mono (box_subset ha hb h k))
  rw [Real.volume_Icc_pi, Real.volume_Icc_pi, Real.volume_Icc_pi,
    ← ENNReal.prod_rpow_of_nonneg ha.le, ← ENNReal.prod_rpow_of_nonneg hb.le,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i _
  have hx := sub_nonneg.mpr (h i)
  have hy := sub_nonneg.mpr (k i)
  rw [ENNReal.ofReal_rpow_of_nonneg hx ha.le, ENNReal.ofReal_rpow_of_nonneg hy hb.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _)]
  refine ENNReal.ofReal_le_ofReal ((Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx hy hab).trans_eq ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

open Filter Topology

def low (A : Set (Point d)) (i : Fin d) (t : ℝ) := A ∩ {x | x i ≤ t}
def high (A : Set (Point d)) (i : Fin d) (t : ℝ) := A ∩ {x | t ≤ x i}

lemma compact_low (hA : IsCompact A) (i : Fin d) (t : ℝ) : IsCompact (low A i t) :=
  hA.inter_right (isClosed_le (continuous_apply i) continuous_const)

lemma compact_high (hA : IsCompact A) (i : Fin d) (t : ℝ) : IsCompact (high A i t) :=
  hA.inter_right (isClosed_le continuous_const (continuous_apply i))

lemma off_plane (i : Fin d) (t : ℝ) : ∀ᵐ x : Point d, x i ≠ t := by
  rw [ae_iff]
  simp only [not_not, volume_pi]
  exact Measure.pi_hyperplane (α := fun _ => ℝ) (fun _ => volume) i t

/-- No measurability of A is needed here. -/
theorem cut_volume (A : Set (Point d)) (i : Fin d) (t : ℝ) :
    volume (low A i t) + volume (high A i t) = volume A := by
  have he : high A i t =ᵐ[volume] A \ {x | x i ≤ t} := by
    filter_upwards [off_plane i t] with x hx
    change x ∈ A ∧ t ≤ x i ↔ x ∈ A ∧ ¬x i ≤ t
    rw [not_le, lt_iff_le_and_ne, and_iff_left (Ne.symm hx)]
  rw [measure_congr he]
  exact measure_inter_add_sdiff A (measurableSet_le (measurable_pi_apply i) measurable_const)

theorem continuous_cut (hA : IsCompact A) (i : Fin d) :
    Continuous (fun t => (volume (low A i t)).toReal) := by
  have he (t : ℝ) : (volume (low A i t)).toReal =
      ∫ x, (low A i t).indicator (1 : Point d → ℝ) x :=
    (integral_indicator_one (compact_low hA i t).measurableSet).symm
  simp_rw [he]
  refine continuous_iff_continuousAt.mpr fun t =>
    continuousAt_of_dominated (bound := A.indicator (1 : Point d → ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s =>
      (measurable_one.indicator (compact_low hA i s).measurableSet).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
    by_cases h : x ∈ A <;> simp [indicator, low, h]
    split <;> norm_num
  · exact (integrableOn_const hA.measure_lt_top.ne).integrable_indicator hA.measurableSet
  filter_upwards [off_plane i t] with x hx
  rcases hx.lt_or_gt with h | h
  · refine (continuousAt_const (y := A.indicator (1 : Point d → ℝ) x)).congr ?_
    filter_upwards [lt_mem_nhds h] with s hs
    by_cases hxA : x ∈ A <;> simp [indicator, low, hxA, le_of_lt (show x i < s from hs)]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h] with s hs
    simp [indicator, low, not_le.mpr (show s < x i from hs)]

/-- A parallel cut in the second set with any prescribed relative volume. -/
theorem proportion_cut (hA : IsCompact A) (hne : A.Nonempty) (i : Fin d)
    {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∃ t, volume (low A i t) = p * volume A ∧ volume (high A i t) = (1-p) * volume A := by
  obtain ⟨x,hx,hmin⟩ := hA.exists_isMinOn hne (continuous_apply i).continuousOn
  obtain ⟨y,hy,hmax⟩ := hA.exists_isMaxOn hne (continuous_apply i).continuousOn
  have h0 : low A i (x i - 1) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    have h : x i ≤ z i := hmin hz.1
    exact (not_le_of_gt (sub_one_lt (x i))) (h.trans hz.2)
  have h1 : low A i (y i) = A := inter_eq_self_of_subset_left fun _ hz => hmax hz
  have hxy : x i - 1 ≤ y i := (sub_one_lt (x i)).le.trans (hmin hy)
  have hpA : p * volume A ≤ volume A := mul_le_of_le_one_left' hp
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hxy (continuous_cut hA i).continuousOn
    (show (p * volume A).toReal ∈ Icc (volume (low A i (x i - 1))).toReal
      (volume (low A i (y i))).toReal from by
        rw [h0,h1,measure_empty,ENNReal.toReal_zero]
        exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hA.measure_lt_top.ne hpA⟩)
  have ht' : volume (low A i t) = p * volume A := by
    have H := congrArg ENNReal.ofReal ht
    simpa only [ENNReal.ofReal_toReal (compact_low hA i t).measure_lt_top.ne,
      ENNReal.ofReal_toReal (hpA.trans_lt hA.measure_lt_top).ne] using H
  refine ⟨t, ht', (ENNReal.add_right_inj (a := volume (low A i t))
    (compact_low hA i t).measure_lt_top.ne).mp ?_⟩
  rw [cut_volume, ht', ← add_mul, add_tsub_cancel_of_le hp, one_mul]

/-- Thicken but keep all axis-parallel halfspace constraints of A. -/
def near (δ : ℝ) (A : Set (Point d)) : Set (Point d) :=
  {x | (∃ y ∈ A, dist x y ≤ δ) ∧ ∀ i : Fin d, ∃ l ∈ A, ∃ u ∈ A, l i ≤ x i ∧ x i ≤ u i}

lemma near_mono (δ : ℝ) (h : A ⊆ B) : near δ A ⊆ near δ B := by
  rintro x ⟨⟨y,hy,hd⟩,hp⟩
  refine ⟨⟨y,h hy,hd⟩, fun i => ?_⟩
  obtain ⟨l,hl,u,hu,H⟩ := hp i
  exact ⟨l,h hl,u,h hu,H⟩

def approx (δ a b : ℝ) (A B : Set (Point d)) : Prop :=
  volume A ^ a * volume B ^ b ≤ volume (mix a b (near δ A) (near δ B))

variable {δ : ℝ}
lemma swap_approx (h : approx δ a b A B) : approx δ b a B A := by
  unfold approx at *
  rw [mul_comm]
  refine h.trans (measure_mono ?_)
  rintro z ⟨x,hx,y,hy,rfl⟩
  exact ⟨y,hy,x,hx,add_comm ..⟩

lemma product_proportion (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (p x y : ℝ≥0∞) :
    (p*x)^a * (p*y)^b = p * (x^a * y^b) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le, hab, ENNReal.rpow_one]

/-- Split the first compact along a prescribed plane. In the second one choose a
parallel cut preserving the volume ratio. The enlarged children stay separated. -/
theorem combine (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) (i : Fin d) (s : ℝ)
    (hl : ∀ t, approx δ a b (low A i s) (low B i t))
    (hu : ∀ t, approx δ a b (high A i s) (high B i t)) : approx δ a b A B := by
  by_cases h0 : volume A = 0
  · unfold approx
    rw [h0, ENNReal.zero_rpow_of_pos ha, zero_mul]
    exact bot_le
  rcases B.eq_empty_or_nonempty with h0B|hne
  · unfold approx
    rw [h0B, measure_empty, ENNReal.zero_rpow_of_pos hb, mul_zero]
    exact bot_le
  let p := volume (low A i s) / volume A
  have hp : p ≤ 1 := (ENNReal.div_le_iff h0 hA.measure_lt_top.ne).mpr (by
    rw [one_mul]
    exact measure_mono inter_subset_left)
  have he : volume (low A i s) = p * volume A :=
    (ENNReal.div_mul_cancel h0 hA.measure_lt_top.ne).symm
  have hf : volume (high A i s) = (1-p) * volume A := by
    apply (ENNReal.add_right_inj (a := volume (low A i s)) (compact_low hA i s).measure_lt_top.ne).mp
    rw [cut_volume, he, ← add_mul, add_tsub_cancel_of_le hp, one_mul]
  obtain ⟨t,ht,ht'⟩ := proportion_cut hB hne i hp
  let Z := mix a b (near δ A) (near δ B)
  have hL : mix a b (near δ (low A i s)) (near δ (low B i t)) ⊆ low Z i (a*s+b*t) := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    refine ⟨⟨x,near_mono δ inter_subset_left hx,y,near_mono δ inter_subset_left hy,rfl⟩, ?_⟩
    obtain ⟨_,_,u,hu,_,hx'⟩ := hx.2 i
    obtain ⟨_,_,v,hv,_,hy'⟩ := hy.2 i
    exact add_le_add (mul_le_mul_of_nonneg_left (hx'.trans hu.2) ha.le)
      (mul_le_mul_of_nonneg_left (hy'.trans hv.2) hb.le)
  have hU : mix a b (near δ (high A i s)) (near δ (high B i t)) ⊆ high Z i (a*s+b*t) := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    refine ⟨⟨x,near_mono δ inter_subset_left hx,y,near_mono δ inter_subset_left hy,rfl⟩, ?_⟩
    obtain ⟨l,hxl,_,_,hx',_⟩ := hx.2 i
    obtain ⟨r,hyr,_,_,hy',_⟩ := hy.2 i
    exact add_le_add (mul_le_mul_of_nonneg_left (le_trans hxl.2 hx') ha.le)
      (mul_le_mul_of_nonneg_left (le_trans hyr.2 hy') hb.le)
  specialize hl t
  specialize hu t
  unfold approx at hl hu
  have H := add_le_add (hl.trans (measure_mono hL)) (hu.trans (measure_mono hU))
  rw [cut_volume, he, hf, ht, ht', product_proportion ha hb hab, product_proportion ha hb hab,
    ← add_mul, add_tsub_cancel_of_le hp, one_mul] at H
  exact H

/-- Each coordinate varies by at most δ. -/
def tiny (δ : ℝ) (A : Set (Point d)) : Prop :=
  ∀ i : Fin d, ∀ x ∈ A, ∀ y ∈ A, x i - y i ≤ δ

/-- To prove a property of all compact sets it suffices to prove it on small ones
and to know that it glues across any coordinate cut. -/
theorem cut_induction (hδ : 0 < δ) (P : Set (Point d) → Prop)
    (base : ∀ K, IsCompact K → tiny δ K → P K)
    (glue : ∀ K, IsCompact K → ∀ i t, P (low K i t) → P (high K i t) → P K)
    (hA : IsCompact A) : P A := by
  let narrow (K : Set (Point d)) (i : Fin d) := ∀ x ∈ K, ∀ y ∈ K, x i - y i ≤ δ
  have aux (s : Finset (Fin d)) : ∀ K, IsCompact K → (∀ j ∉ s, narrow K j) → P K := by
    induction s using Finset.induction_on with
    | empty => exact fun K hK hk => base K hK (fun i => hk i (Finset.notMem_empty i))
    | @insert i s hi ih =>
      intro K hK hsmall
      rcases K.eq_empty_or_nonempty with h|hne
      · subst K
        exact base ∅ isCompact_empty (by simp [tiny])
      obtain ⟨x,_,hmin⟩ := hK.exists_isMinOn hne (continuous_apply i).continuousOn
      obtain ⟨y,_,hmax⟩ := hK.exists_isMaxOn hne (continuous_apply i).continuousOn
      have step (L : Set (Point d)) (hL : IsCompact L) (hsub : L ⊆ K) (hn : narrow L i) : P L := by
        apply ih L hL
        intro j hj
        by_cases he : j = i
        · exact he.symm ▸ hn
        exact fun u hu v hv => hsmall j (by simp [he,hj]) u (hsub hu) v (hsub hv)
      have slabs (n : ℕ) : ∀ L, IsCompact L → L ⊆ K →
          (∀ z ∈ L, z i ≤ x i + n * δ) → P L := by
        induction n with
        | zero =>
          intro L hL hsub hwidth
          apply step L hL hsub
          intro u hu v hv
          have hv' : x i ≤ v i := hmin (hsub hv)
          have hu' := hwidth u hu
          simp only [Nat.cast_zero, zero_mul, add_zero] at hu'
          exact (sub_nonpos.mpr (hu'.trans hv')).trans hδ.le
        | succ n ih' =>
          intro L hL hsub hwidth
          apply glue L hL i (x i + n * δ)
          · exact ih' _ (compact_low hL _ _) (inter_subset_left.trans hsub) (fun _ hz => hz.2)
          · apply step _ (compact_high hL _ _) (inter_subset_left.trans hsub)
            intro u hu v hv
            have hv' : x i + n * δ ≤ v i := hv.2
            have hu' := hwidth u hu.1
            rw [Nat.cast_succ, add_mul, one_mul] at hu'
            linarith
      obtain ⟨n,hn⟩ := exists_nat_ge ((y i - x i) / δ)
      apply slabs n K hK (Subset.refl _)
      intro z hz
      have hz' : z i ≤ y i := hmax hz
      have := (div_le_iff₀ hδ).mp hn
      linarith
  exact aux Finset.univ A hA (by simp)

lemma tiny_box (hδ : 0 < δ) (hA : IsCompact A) (hne : A.Nonempty) (h : tiny δ A) :
    ∃ l u : Point d, l ≤ u ∧ A ⊆ Icc l u ∧ Icc l u ⊆ near δ A := by
  choose L hL hmin using fun i : Fin d =>
    hA.exists_isMinOn hne (continuous_apply i).continuousOn
  choose U hU hmax using fun i : Fin d =>
    hA.exists_isMaxOn hne (continuous_apply i).continuousOn
  let l : Point d := fun i => L i i
  let u : Point d := fun i => U i i
  have sub : A ⊆ Icc l u := fun _ hz => ⟨fun i => hmin i hz, fun i => hmax i hz⟩
  obtain ⟨x,hx⟩ := hne
  refine ⟨l,u,(sub hx).1.trans (sub hx).2,sub,fun z hz =>
    ⟨⟨x,hx,(dist_pi_le_iff hδ.le).mpr ?_⟩, fun i => ⟨L i,hL i,U i,hU i,hz.1 i,hz.2 i⟩⟩⟩
  intro i
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(sub_le_sub_right (hz.2 i) (x i)).trans (h i (U i) (hU i) x hx),
    (sub_le_sub_left (hz.1 i) (x i)).trans (h i x hx (L i) (hL i))⟩

lemma tiny_approx (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) (h : tiny δ A) (k : tiny δ B) :
    approx δ a b A B := by
  unfold approx
  rcases A.eq_empty_or_nonempty with h0|hne
  · rw [h0, measure_empty, ENNReal.zero_rpow_of_pos ha, zero_mul]
    exact bot_le
  rcases B.eq_empty_or_nonempty with h0|hne'
  · rw [h0, measure_empty, ENNReal.zero_rpow_of_pos hb, mul_zero]
    exact bot_le
  obtain ⟨l,u,hlu,h1,h2⟩ := tiny_box hδ hA hne h
  obtain ⟨r,v,hrv,k1,k2⟩ := tiny_box hδ hB hne' k
  refine le_trans (mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono h1) ha.le)
      (ENNReal.rpow_le_rpow (measure_mono k1) hb.le)) ?_
  refine (boxes ha hb hab hlu hrv).trans (measure_mono ?_)
  rintro z ⟨x,hx,y,hy,he⟩
  exact ⟨x,h2 hx,y,k2 hy,he⟩

/-- Two nested applications of the cut induction. -/
theorem approx_all (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) : approx δ a b A B := by
  have aux (K : Set (Point d)) (hK : IsCompact K) (hk : tiny δ K)
      (L : Set (Point d)) (hL : IsCompact L) : approx δ a b K L := by
    refine cut_induction hδ (fun S => ∀ R, IsCompact R → tiny δ R → approx δ a b R S)
      (fun S hS hs R hR hr => tiny_approx hδ ha hb hab hR hS hr hs) ?_ hL K hK hk
    intro S hS i s hl hu R hR hr
    refine swap_approx (combine hb ha ((add_comm _ _).trans hab) hS hR i s ?_ ?_)
    · exact fun t => swap_approx (hl _ (compact_low hR i t)
        (fun j x hx y hy => hr j x hx.1 y hy.1))
    · exact fun t => swap_approx (hu _ (compact_high hR i t)
        (fun j x hx y hy => hr j x hx.1 y hy.1))
  refine cut_induction hδ (fun K => ∀ L, IsCompact L → approx δ a b K L) aux ?_ hA B hB
  intro K hK i s hl hu L hL
  exact combine ha hb hab hK hL i s (fun t => hl _ (compact_low hL i t))
    (fun t => hu _ (compact_high hL i t))

lemma compact_mix (hA : IsCompact A) (hB : IsCompact B) : IsCompact (mix a b A B) := by
  let f : Point d × Point d → Point d := fun p => a • p.1 + b • p.2
  have he : mix a b A B = f '' (A ×ˢ B) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩
  rw [he]
  exact (hA.prod hB).image (show Continuous f by unfold f; fun_prop)

lemma mix_near (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    mix a b (near δ A) (near δ B) ⊆ Metric.cthickening δ (mix a b A B) := by
  rintro z ⟨x,⟨⟨u,hu,hx⟩,_⟩,y,⟨⟨v,hv,hy⟩,_⟩,rfl⟩
  refine Metric.mem_cthickening_of_dist_le _ (a • u + b • v) _ _ ⟨u,hu,v,hv,rfl⟩
    ((dist_add_add_le _ _ _ _).trans ?_)
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx ha.le)
    (mul_le_mul_of_nonneg_left hy hb.le)).trans_eq ?_
  rw [← add_mul, hab, one_mul]

/-- Multiplicative Brunn–Minkowski, with no geometric hypothesis on the compact sets. -/
theorem solved : Unconditional.BrunnMinkowski := by
  intro d A B hA _ hB _ a b ha hb hab
  change volume A ^ a * volume B ^ b ≤ volume (mix a b A B)
  by_contra! h
  obtain ⟨U,hU,ho,hlt⟩ := Set.exists_isOpen_lt_of_lt _ _ h
  obtain ⟨δ,hδ,hs⟩ := (compact_mix hA hB).exists_cthickening_subset_open ho hU
  have H := approx_all hδ ha hb hab hA hB
  exact hlt.not_ge (le_trans H (measure_mono ((mix_near ha hb hab).trans hs)))

end PilotLean.A

end
