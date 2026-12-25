module

public import Unconditional.LongVectorBourgain

@[expose] public section

/-! The restriction of Bourgain's double sum lemma to a coordinate
subspace. The active coordinates are labelled by a finite set s. We
integrate the full-dimensional result in the complementary variables. -/
noncomputable section
namespace Unconditional.DoubleSum
open MeasureTheory Finset Filter
open scoped ENNReal

variable {d : ℕ}

abbrev Active (s : Finset (Fin d)) := {i : Fin d // i ∈ s} → ℝ
abbrev Passive (s : Finset (Fin d)) := {i : Fin d // i ∉ s} → ℝ

/-- All variables of the ambient domain of this operator are indexed by s.
The kernel fills the coordinates labelled by r, where r is either s or
s with the distinguished index removed. -/
def mollify (s r : Finset (Fin d)) (t : ℝ) (f : Active s → ℝ) (x : Active s) : ℝ :=
  ∫ z : r → ℝ, (∏ j, varphi t (z j)) * f (x - (fun i => if h : i.val ∈ r then z ⟨i.val,h⟩ else 0))

/-- The full-coordinate statement, for Lᵖ on ℝˢ. Labels i outside s
are never evaluated. -/
def BourgainFull : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (s : Finset (Fin d)) (t : ℝ), 0 < t → t ≤ 1 →
    ∀ h : Fin d → Active s → ℝ, (∀ i ∈ s, MemLp (h i) (index k) volume) →
      (∀ i ∈ s, ∀ x, 0 ≤ h i x) →
    eLpNorm (fun x => ∑ i ∈ s, mollify s (s.erase i) t (h i) x) (index k) volume ≤
      ENNReal.ofReal C *
       ((∑ j ∈ range k, (eLpNorm (mollify s s t (fun y => ∑ i ∈ s, (h i y) ^ (2^j : ℕ)))
            (index k / index j) volume) ^ (((2^j : ℕ) : ℝ)⁻¹)) +
        (∑ i ∈ s, eLpNorm (h i) (index k) volume ^ (2^k : ℕ)) ^ (((2^k : ℕ) : ℝ)⁻¹))

def join (s : Finset (Fin d)) : Passive s × Active s → Point d :=
  fun p => (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun i => i ∈ s)).symm
    (p.2,p.1)

/-- Product volume is independent of the enumeration used for a finite set of coordinates. -/
private theorem same_volume {ι : Type} {a b : Fintype ι} :
    (letI := a; (volume : Measure (ι → ℝ))) = (letI := b; (volume : Measure (ι → ℝ))) := by
  cases Subsingleton.elim a b
  rfl

theorem join_mp (s : Finset (Fin d)) : MeasurePreserving (join s) (volume.prod volume) volume :=
  by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun i => i ∈ s)
  have he : MeasurePreserving e.symm ((volume : Measure (Active s)).prod (volume : Measure (Passive s))) volume := by
    have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun i => i ∈ s)).symm
    refine ⟨e.symm.measurable, Eq.trans ?_ h.map_eq⟩
    refine congrArg (Measure.map e.symm) ?_
    refine congrArg₂ Measure.prod ?_ ?_
    · exact same_volume
    · exact same_volume
  exact he.comp (Measure.measurePreserving_swap (μ := (volume : Measure (Passive s))) (ν := (volume : Measure (Active s))))

private theorem join_apply (s : Finset (Fin d)) (y : Passive s) (x : Active s) (i : Fin d) :
    join s (y,x) i = if h : i ∈ s then x ⟨i,h⟩ else y ⟨i,h⟩ := by
  rfl

theorem mollify_join (s r : Finset (Fin d)) (hr : r ⊆ s) (t : ℝ)
    (f : Point d → ℝ) (y : Passive s) (x : Active s) :
    mollify s r t (fun z => f (join s (y,z))) x = full r t f (join s (y,x)) := by
  apply integral_congr_ae
  filter_upwards with z
  congr 2
  funext i
  by_cases hi : i ∈ s
  · simp [join_apply, hi]
  · have hn : i ∉ r := fun hir => hi (hr hir)
    simp [join_apply, hi, hn]

private theorem full_meas (r : Finset (Fin d)) {t : ℝ} (ht : 0 < t)
    {f : Point d → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (full r t f) volume := by
  obtain ⟨μ,hμ,h⟩ := full_probability r ht
  let : IsProbabilityMeasure μ := hμ
  have hh : QuasiMeasurePreserving (fun z : Point d × Point d => z.1 - z.2)
      (volume.prod μ) volume := by
    refine QuasiMeasurePreserving.prod_of_left (measurable_fst.sub measurable_snd).aemeasurable ?_
    refine ae_of_all _ fun y => ?_
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Point d)) (-y)).quasiMeasurePreserving
  rw [show full r t f = fun x => ∫ y, f (x-y) ∂μ from funext (h _)]
  exact (hf.comp_quasiMeasurePreserving hh).integral_prod_right'

private theorem slice_mass (s : Finset (Fin d)) {f : Point d → ℝ}
    (hf : AEStronglyMeasurable f volume) (p : ℕ) (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) volume ^ p =
      ∫⁻ y : Passive s, eLpNorm (fun x : Active s => f (join s (y,x))) (ENNReal.ofReal p) volume ^ p := by
  have h := norm_pow_slices (show 0 < (p:ℝ) by exact_mod_cast hp)
    (hf.comp_measurePreserving (join_mp s))
  rw [← eLpNorm_comp_measurePreserving hf (join_mp s)]
  simpa only [ENNReal.rpow_natCast, Function.comp_apply] using h


private theorem upper_power {k p : ℕ} (a : ℕ → ℝ≥0∞) (b : ℝ≥0∞) :
    ((∑ j ∈ range k, a j) + b)^p ≤
      ((k : ℝ≥0∞) + 1)^p * ((∑ j ∈ range k, a j ^ p) + b^p) := by
  let f (j : ℕ) := if j = k then b else a j
  have he (j) (hj : j ∈ range k) : f j = a j := ite_eq_right (mem_range.mp hj).ne
  have hsum : ∑ j ∈ range (k+1), f j = (∑ j ∈ range k, a j) + b := by
    rw [sum_range_succ, sum_congr rfl he]
    simp [f]
  have hsum' : ∑ j ∈ range (k+1), f j ^ p = (∑ j ∈ range k, a j ^ p) + b^p := by
    rw [sum_range_succ, sum_congr rfl (fun j hj => congrArg (· ^ p) (he j hj))]
    simp [f]
  obtain ⟨j,hj,hmax⟩ := (range (k+1)).exists_max_image f
    ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  rw [← hsum, ← hsum']
  have hb : ∑ l ∈ range (k+1), f l ≤ ((k : ℝ≥0∞)+1)*f j := by
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using sum_le_sum hmax
  refine (pow_le_pow_left₀ bot_le hb p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun l => f l ^ p) (fun _ _ => bot_le) hj) bot_le

private theorem lower_power {k p : ℕ} (hp : 0 < p) (a : ℕ → ℝ≥0∞) (b : ℝ≥0∞) :
    (∑ j ∈ range k, a j ^ p) + b ^ p ≤ ((∑ j ∈ range k, a j) + b) ^ p := by
  cases p with
  | zero => omega
  | succ m =>
    simp_rw [pow_succ]
    rw [mul_add, Finset.mul_sum]
    apply add_le_add
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ bot_le ((single_le_sum (f := a) (fun _ _ => bot_le) hi).trans
          (le_add_of_nonneg_right bot_le)) _) bot_le
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ bot_le (le_add_of_nonneg_left bot_le) _) bot_le

private def part (s : Finset (Fin d)) (f : Point d → ℝ) (y : Passive s) (x : Active s) :=
  f (join s (y,x))

private theorem mass_meas (s : Finset (Fin d)) {f : Point d → ℝ}
    (hf : AEStronglyMeasurable f volume) (p : ℕ) (hp : 0 < p) :
    AEMeasurable (fun y : Passive s => eLpNorm (part s f y) (ENNReal.ofReal p) volume ^ p) volume := by
  have hm := hf.comp_measurePreserving (join_mp s)
  refine ((hm.eNorm.pow_const (p : ℝ)).lintegral_prod_right').congr ?_
  filter_upwards [hm.prodMk_left] with y hy
  rw [← ENNReal.rpow_natCast]
  exact (norm_pow_eq (Nat.cast_pos.mpr hp) hy).symm

private theorem part_mem (s : Finset (Fin d)) {f : Point d → ℝ} {k : ℕ}
    (hf : MemLp f (index k) volume) :
    ∀ᵐ y ∂volume, MemLp (part s f y) (index k) volume := by
  have ha := hf.comp_measurePreserving (join_mp s)
  have hp : 0 < index k := ENNReal.ofReal_pos.mpr (by positivity)
  have hb : index k ≠ ∞ := ENNReal.ofReal_ne_top
  have hi := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp.ne' hb ha.aestronglyMeasurable).mp ha
  have hm := ha.aestronglyMeasurable.eNorm.pow_const (index k).toReal
  rw [lintegral_prod _ hm] at hi
  filter_upwards [ha.aestronglyMeasurable.prodMk_left, ae_lt_top' hm.lintegral_prod_right' hi.ne] with y hy hy'
  exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp.ne' hb hy).mpr hy'

variable {X : Type} [MeasureSpace X]
private def term (k j : ℕ) (f : X → ℝ) :=
  eLpNorm f (index k / index j) volume ^ (((2^j:ℕ):ℝ)⁻¹)

private theorem term_raise {k j : ℕ} (hj : j ≤ k) (f : X → ℝ) :
    (term k j f) ^ (2^k:ℕ) = eLpNorm f (index (k-j)) volume ^ (2^(k-j):ℕ) := by
  have hp : (0:ℝ) < ((2^j:ℕ):ℝ) := by positivity
  have hpow : ((2^k:ℕ):ℝ) = ((2^(k-j):ℕ):ℝ)*((2^j:ℕ):ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hj]
  have hd : index k / index j = index (k-j) := by
    unfold index
    rw [← ENNReal.ofReal_div_of_pos hp,hpow,mul_div_cancel_right₀ _ hp.ne']
  rw [term, hd, ← ENNReal.rpow_mul_natCast, hpow, mul_comm _ (((2^j:ℕ):ℝ)), ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul, ENNReal.rpow_natCast]

private def tail (k : ℕ) (s : Finset (Fin d)) (Z : Fin d → X → ℝ) :=
  (∑ i ∈ s, eLpNorm (Z i) (index k) volume ^ (2^k:ℕ)) ^ (((2^k:ℕ):ℝ)⁻¹)

private theorem tail_raise (k : ℕ) (s : Finset (Fin d)) (Z : Fin d → X → ℝ) :
    tail k s Z ^ (2^k:ℕ) = ∑ i ∈ s, eLpNorm (Z i) (index k) volume ^ (2^k:ℕ) := by
  rw [tail, ← ENNReal.rpow_mul_natCast, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one]


private def rootSum (k : ℕ) (s : Finset (Fin d)) (F : ℕ → X → ℝ) (Z : Fin d → X → ℝ) :=
  (∑ j ∈ range k, term k j (F j)) + tail k s Z

private def energy (k : ℕ) (s : Finset (Fin d)) (F : ℕ → X → ℝ) (Z : Fin d → X → ℝ) :=
  (∑ j ∈ range k, eLpNorm (F j) (index (k-j)) volume ^ (2^(k-j):ℕ)) +
  (∑ i ∈ s, eLpNorm (Z i) (index k) volume ^ (2^k:ℕ))

private theorem energy_eq (k : ℕ) (s : Finset (Fin d)) (F : ℕ → X → ℝ) (Z : Fin d → X → ℝ) :
    energy k s F Z = (∑ j ∈ range k, term k j (F j) ^ (2^k:ℕ)) + tail k s Z ^ (2^k:ℕ) := by
  rw [energy,tail_raise]
  congr 1
  exact sum_congr rfl fun j hj => (term_raise (mem_range.mp hj).le _).symm

private theorem energy_int (k : ℕ) (s : Finset (Fin d)) (F : ℕ → Point d → ℝ) (Z : row d)
    (hF : ∀ j, AEStronglyMeasurable (F j) volume)
    (hZ : ∀ i ∈ s, AEStronglyMeasurable (Z i) volume) :
    (∫⁻ y : Passive s, energy k s (fun j => part s (F j) y) (fun i => part s (Z i) y)) =
     energy k s F Z := by
  have hm (j : ℕ) (_hj : j ∈ range k) := mass_meas s (hF j) (2^(k-j)) (by positivity)
  have hn (i : Fin d) (hi : i ∈ s) := mass_meas s (hZ i hi) (2^k) (by positivity)
  unfold energy index
  rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ hm), lintegral_finsetSum' _ hm,
    lintegral_finsetSum' _ hn]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun j _ => (slice_mass s (hF j) (2^(k-j)) (by positivity)).symm)
    (sum_congr rfl fun i hi => (slice_mass s (hZ i hi) (2^k) (by positivity)).symm)

private theorem integrate_slices (k : ℕ) (s : Finset (Fin d)) {C : ℝ} (hC : 0 < C)
    (L : Point d → ℝ) (F : ℕ → Point d → ℝ) (Z : row d)
    (hL : AEStronglyMeasurable L volume)
    (hF : ∀ j, AEStronglyMeasurable (F j) volume)
    (hZ : ∀ i ∈ s, AEStronglyMeasurable (Z i) volume)
    (hb : ∀ᵐ y : Passive s ∂volume,
       eLpNorm (part s L y) (index k) volume ≤
         ENNReal.ofReal C * rootSum k s (fun j => part s (F j) y) (fun i => part s (Z i) y)) :
    eLpNorm L (index k) volume ≤ ENNReal.ofReal (C * ((k:ℝ)+1)) * rootSum k s F Z := by
  let D := ENNReal.ofReal (C * ((k:ℝ)+1))
  have hd : D = ENNReal.ofReal C * ((k:ℝ≥0∞)+1) := by
    unfold D
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  let E (y : Passive s) := energy k s (fun j => part s (F j) y) (fun i => part s (Z i) y)
  have he : ∫⁻ y, E y = energy k s F Z := energy_int k s F Z hF hZ
  let p : ℕ := 2^k
  have hp : 0 < p := by unfold p; positivity
  apply (ENNReal.rpow_le_rpow_iff (Nat.cast_pos.mpr hp)).mp
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, mul_pow]
  calc
    _ = ∫⁻ y, eLpNorm (part s L y) (index k) volume ^ p := slice_mass s hL p hp
    _ ≤ ∫⁻ y, D ^ p * E y := by
      apply lintegral_mono_ae
      filter_upwards [hb] with y hy
      refine (pow_le_pow_left₀ bot_le hy p).trans ?_
      unfold E rootSum
      rw [mul_pow, hd, mul_pow, mul_assoc, energy_eq]
      exact mul_le_mul_of_nonneg_left (upper_power _ _) bot_le
    _ = D ^ p * energy k s F Z := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne, he]
    _ ≤ _ := by
      rw [energy_eq]
      exact mul_le_mul_of_nonneg_left (lower_power hp _ _) bot_le

/-- The extension from a full coordinate set to a subset is dimension-free.
A crude finite sum estimate costs at most k+1, independent of s and d. -/
theorem bourgain_subset (H : BourgainFull) : BourgainLemmaSeven := by
  intro k
  obtain ⟨C,hC,h⟩ := H k
  refine ⟨C * ((k:ℝ)+1), by positivity, ?_⟩
  intro d s t ht ht' g hg hn
  let L (x : Point d) := ∑ i ∈ s, full (s.erase i) t (g i) x
  let F (j : ℕ) := full s t (fun x => ∑ i ∈ s, (g i x)^(2^j:ℕ))
  have hL : AEStronglyMeasurable L volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i hi => full_meas _ ht (hg i hi).aestronglyMeasurable
  have hF (j : ℕ) : AEStronglyMeasurable (F j) volume :=
    full_meas _ ht (Finset.aestronglyMeasurable_fun_sum _ fun i hi => ((hg i hi).aestronglyMeasurable.pow _))
  refine integrate_slices k s hC L F g hL hF (fun i hi => (hg i hi).aestronglyMeasurable) ?_
  have hmem : ∀ᵐ y : Passive s ∂volume, ∀ i ∈ s, MemLp (part s (g i) y) (index k) volume :=
    (ae_ball_iff s.countable_toSet).mpr fun i hi => part_mem s (hg i hi)
  filter_upwards [hmem] with y hy
  have hh := h d s t ht ht' (fun i => part s (g i) y) hy (fun i hi x => hn i hi _)
  have he (i : Fin d) (x : Active s) :
      mollify s (s.erase i) t (part s (g i) y) x = full (s.erase i) t (g i) (join s (y,x)) :=
    mollify_join s (s.erase i) (erase_subset _ _) t (g i) y x
  have he' (j : ℕ) :
      mollify s s t (fun x => ∑ i ∈ s, (part s (g i) y x)^(2^j:ℕ)) = part s (F j) y :=
    funext (mollify_join s s (Subset.refl _) t (fun x => ∑ i ∈ s, (g i x)^(2^j:ℕ)) y)
  simp_rw [he,he'] at hh
  exact hh

end Unconditional.DoubleSum
