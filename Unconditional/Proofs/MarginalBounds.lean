module

public import Unconditional.Proofs.BrunnMinkowski

@[expose] public section

/-! Joint upper tails and a bound on the peak of an unconditional density. -/

open MeasureTheory Set Unconditional
open scoped ENNReal
noncomputable section
namespace PilotLean.A
variable {d : ℕ} (G : Body d)

def event (u : Point d) (J : Finset (Fin d)) :=
  {x : Point d | (∀ i, u i ≤ |x i|) ∧ (∀ i ∈ J, 0 ≤ x i)}

lemma closed_event (u : Point d) (J : Finset (Fin d)) : IsClosed (event u J) := by
  simp only [event, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i).abs).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i))

lemma flip_event (u : Point d) {i : Fin d} {J : Finset (Fin d)} (hi : i ∉ J) :
    reflect (fun j => decide (j = i)) '' (high (event u J) i 0) = low (event u J) i 0 := by
  let e := fun j => decide (j = i)
  have he (x : Point d) : reflect e x ∈ event u J ↔ x ∈ event u J := by
    have hab (j) : |reflect e x j| = |x j| := by
      by_cases hj : j=i <;> simp [reflect,e,hj]
    have hj (j) (hj : j ∈ J) : reflect e x j = x j := by
      simp [reflect,e,show j ≠ i by rintro rfl; contradiction]
    simp only [event,mem_ofPred_eq,hab]
    exact and_congr_right fun _ => forall_congr' fun j =>
      forall_congr' fun h => by rw [hj j h]
  rw [Set.image_eq_preimage_of_inverse (f := reflect e) (g := reflect e)
    (reflect_twice e) (reflect_twice e)]
  ext x
  change reflect e x ∈ event u J ∧ 0 ≤ reflect e x i ↔ x ∈ event u J ∧ x i ≤ 0
  rw [he,show reflect e x i = -x i by simp [reflect,e],neg_nonneg]

lemma event_mass (u : Point d) (J : Finset (Fin d)) :
    G.uniform.real (event u ∅) = 2 ^ J.card * G.uniform.real (event u J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    let A := event u J
    have hh : MeasurableSet (high A i 0) :=
      ((closed_event u J).inter (isClosed_le continuous_const (continuous_apply i))).measurableSet
    have hm : G.uniform (low A i 0) = G.uniform (high A i 0) := by
      rw [show low A i 0 = _ from (flip_event u hi).symm]
      exact G.uniform_signs _ _
    have ha : ∀ᵐ x ∂G.uniform, x i ≠ 0 :=
      by
        rw [ae_iff,G.uniform_apply]
        rw [measure_mono_null inter_subset_left (ae_iff.mp (off_plane i 0)), mul_zero]
    have he : low A i 0 =ᵐ[G.uniform] A \ high A i 0 := by
      filter_upwards [ha] with x hx
      simp only [low,high,mem_inter_iff,mem_ofPred_eq,mem_sdiff]
      grind
    rw [measure_congr he] at hm
    have hh' := measure_inter_add_sdiff A hh (μ := G.uniform)
    rw [inter_eq_right.mpr (show high A i 0 ⊆ A from inter_subset_left),hm] at hh'
    have h := congrArg ENNReal.toReal hh'
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    have hu : event u (insert i J) = high A i 0 := by
      ext x
      simp [high, A, event, and_left_comm,and_comm]
    rw [ih,hu, Finset.card_insert_of_notMem hi,pow_succ]
    change 2^J.card * (G.uniform A).toReal = _
    rw [← h, ← two_mul,mul_assoc]
    rfl

def surv (u : Point d) := G.uniform.real (event u ∅)

theorem surv_zero : surv G 0 = 1 := by
  have he : event (0 : Point d) ∅ = univ := eq_univ_of_forall (fun _ => ⟨fun _ => abs_nonneg _,by simp⟩)
  simp [surv,he]

theorem surv_log (u v : Point d) (hu : 0 ≤ u) (hv : 0 ≤ v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) :
    surv G u ^ a * surv G v ^ b ≤ surv G (a • u + b • v) := by
  let S (w : Point d) := event w Finset.univ ∩ G.carrier
  have hs (w) : IsCompact (S w) := G.compact.inter_left (closed_event w _)
  have he (w) : surv G w = (2:ℝ)^d * G.uniform.real (S w) := by
    have hh := event_mass G w Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hh
    unfold surv
    rw [hh]
    simp only [S,measureReal_def,G.uniform_apply,inter_assoc,inter_self]
  rw [he,he,he, Real.mul_rpow (by positivity) measureReal_nonneg,Real.mul_rpow (by positivity) measureReal_nonneg,
    mul_mul_mul_comm,← Real.rpow_add (by positivity),hab,Real.rpow_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [measureReal_def, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ((G.uniform_logConcave solved _ _
    (hs u) (hs v) a b ha hb hab).trans (measure_mono ?_))
  rintro _ ⟨x,⟨⟨hx,hx'⟩,hxK⟩,y,⟨⟨hy,hy'⟩,hyK⟩,rfl⟩
  have hxy (i) : a*u i + b*v i ≤ a*x i + b*y i := by
    have h₁ := hx i
    have h₂ := hy i
    rw [abs_of_nonneg (hx' i (Finset.mem_univ _))] at h₁
    rw [abs_of_nonneg (hy' i (Finset.mem_univ _))] at h₂
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha.le) (mul_le_mul_of_nonneg_left h₂ hb.le)
  exact ⟨⟨fun i => (hxy i).trans (le_abs_self _), fun i _ =>
    le_trans (add_nonneg (mul_nonneg ha.le (hu i)) (mul_nonneg hb.le (hv i))) (hxy i)⟩,
    G.convex hxK hyK ha.le hb.le hab⟩

theorem surv_ray (u : Point d) (hu : 0 ≤ u) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    surv G u ^ t ≤ surv G (t • u) := by
  simpa only [surv_zero,Real.one_rpow,one_mul,smul_zero,zero_add] using
    surv_log G 0 u le_rfl hu (sub_pos.mpr ht') ht (sub_add_cancel _ _)

def coordTail (i : Fin d) (s : ℝ) := G.uniform.real {x | s ≤ |x i|}

theorem coordTail_surv (i : Fin d) (s : ℝ) :
    coordTail G i s = surv G (Pi.single i s) := by
  unfold coordTail surv
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨?_,by simp⟩
    intro j
    by_cases hj : j = i
    · simpa only [hj,Pi.single_eq_same] using (show s ≤ |x i| from hx)
    · rw [Pi.single_eq_of_ne hj]
      exact abs_nonneg _
  · intro h
    simpa only [Pi.single_eq_same,mem_ofPred_eq] using h.1 i

theorem coordTail_submul (i : Fin d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    coordTail G i (s+t) ≤ coordTail G i s * coordTail G i t := by
  have hp := add_pos hs ht
  have h (r : ℝ) (hr : 0 < r) (hr' : r < s+t) :
      coordTail G i (s+t) ^ (r/(s+t)) ≤ coordTail G i r := by
    rw [coordTail_surv,coordTail_surv]
    have hn : (0 : Point d) ≤ Pi.single i (s+t) := fun j => by
      by_cases hj : j=i <;> simp [hj, hp.le]
    have e : (r/(s+t)) • (Pi.single i (s+t) : Point d) = Pi.single i r := by
      ext j
      by_cases hj : j=i <;> simp [hj,div_mul_cancel₀ _ hp.ne']
    exact (surv_ray G _ hn (div_pos hr hp) ((div_lt_one hp).mpr hr')).trans_eq (congrArg (surv G) e)
  refine le_trans ?_ (mul_le_mul (h s hs (by linarith)) (h t ht (by linarith))
    (Real.rpow_nonneg measureReal_nonneg _) measureReal_nonneg)
  rw [← Real.rpow_add_of_nonneg (by exact measureReal_nonneg) (by positivity) (by positivity),
    ← add_div,div_self hp.ne',Real.rpow_one]

lemma coordTail_int (i : Fin d) (M : ℝ) : IntegrableOn (coordTail G i) (Ioc 0 M) := by
  have ha : Antitone (coordTail G i) :=
    fun _ _ h => measureReal_mono (fun _ hx => h.trans hx)
  exact (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).mono' ha.measurable.aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (by exact measureReal_nonneg)]
      exact measureReal_le_one)

theorem triangle_area (x M : ℝ) (hx : 0 ≤ x) (hM : x ≤ M) :
    (∫ s in Ioc 0 M, max (x-s) 0) = x^2/2 := by
  have he : ∀ s ∈ Ioc 0 M, max (x-s) 0 = (Ioc 0 x).indicator (fun s => x-s) s := by
    intro s hs
    by_cases h : s ≤ x
    · rw [indicator_of_mem (show s ∈ Ioc 0 x from ⟨hs.1,h⟩),max_eq_left (by linarith)]
    · rw [indicator_of_notMem (show s ∉ Ioc 0 x from fun e => h e.2),max_eq_right (by linarith)]
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_right hM)]
  have hi : IntegrableOn (fun s : ℝ => s) (Ioc 0 x) :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  rw [integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hi, setIntegral_const,
    Real.volume_real_Ioc_of_le hx, smul_eq_mul, ← intervalIntegral.integral_of_le hx,integral_id]
  ring

lemma uniform_eq (hv : volume G.carrier = 1) : G.uniform = volume.restrict G.carrier := by
  simp [Body.uniform,hv]

def meanPoint (x : Point d) : Point d := fun i => |x i|
def means : Point d := fun i => ∫ x, |x i| ∂G.uniform

lemma coord_moment (hv : volume G.carrier = 1) (i : Fin d) :
    (∫ x, x i ^ 2 ∂G.uniform) ≤ 2*(means G i)^2 := by
  obtain ⟨M,hM⟩ := G.compact.isBounded.exists_norm_le
  have hb : ∀ᵐ x ∂G.uniform, |x i| ≤ M := by
    rw [uniform_eq G hv]
    filter_upwards [ae_restrict_mem G.compact.measurableSet] with x hx
    exact (norm_le_pi_norm x i).trans (hM x hx)
  have hi : Integrable (fun x : Point d => |x i|) G.uniform := by
    rw [uniform_eq G hv]
    exact (continuous_apply i).abs.continuousOn.integrableOn_compact G.compact
  have hnn : 0 ≤ᵐ[G.uniform] (fun x : Point d => |x i|) := ae_of_all _ fun _ => abs_nonneg _
  have he : means G i = (∫ s in Ioc 0 M, coordTail G i s) := hi.integral_eq_integral_Ioc_meas_le hnn hb
  let v := (volume : Measure ℝ).restrict (Ioc 0 M)
  have : IsFiniteMeasure v := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let F (x : Point d) (s : ℝ) := max (|x i| - s) 0
  have hF : Integrable (Function.uncurry F) (G.uniform.prod v) := by
    apply (integrable_const M).mono' (show Continuous (Function.uncurry F) by
      unfold F Function.uncurry; fun_prop).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
      Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ s ∂v, s ∈ Ioc 0 M from ae_restrict_mem measurableSet_Ioc)] with p hp hq
    change ‖max (|p.1 i| - p.2) 0‖ ≤ M
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hq.1]) ((abs_nonneg _).trans hp)
  have hs (s : ℝ) (hs : 0 < s) : (∫ x, F x s ∂G.uniform) ≤ coordTail G i s * means G i := by
    have hu : Integrable (fun x => F x s) G.uniform := by
      rw [uniform_eq G hv]
      exact (show Continuous (fun x => F x s) by unfold F; fun_prop).continuousOn.integrableOn_compact G.compact
    have h₀ : 0 ≤ᵐ[G.uniform] (fun x => F x s) := ae_of_all _ fun _ => le_max_right _ _
    have h₁ : (fun x => F x s) ≤ᵐ[G.uniform] (fun _ => M) := hb.mono fun x hx =>
      max_le (by linarith) ((abs_nonneg _).trans hx)
    rw [hu.integral_eq_integral_Ioc_meas_le h₀ h₁,he,← integral_const_mul]
    have eq : ∀ t ∈ Ioc 0 M, G.uniform.real {x | t ≤ F x s} = coordTail G i (s+t) := by
      intro t ht
      unfold coordTail
      congr 1
      ext x
      simp only [mem_ofPred_eq,F,le_max_iff,not_le.mpr ht.1,or_false]
      constructor <;> intro <;> linarith
    rw [setIntegral_congr_fun measurableSet_Ioc eq]
    have hme : Antitone (fun t => coordTail G i (s+t)) :=
      fun _ _ h => measureReal_mono (fun _ hx => (add_le_add_right h s).trans hx)
    refine integral_mono_ae ?_ ((coordTail_int G i M).const_mul _) ?_
    · exact (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).mono'
        hme.measurable.aestronglyMeasurable (ae_of_all _ fun _ => by
          rw [Real.norm_of_nonneg (by exact measureReal_nonneg)]
          exact measureReal_le_one)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using coordTail_submul G i hs ht.1
  have hp := integral_mono_ae hF.integral_prod_right ((coordTail_int G i M).mul_const (means G i))
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs' => hs s hs'.1)
  erw [← integral_integral_swap (f := F) hF,integral_mul_const,← he] at hp
  have hq : (∫ x, ∫ s, F x s ∂v ∂G.uniform) = (∫ x, x i^2 ∂G.uniform)/2 := by
    rw [← integral_div]
    refine integral_congr_ae (hb.mono fun x hx => ?_)
    exact (triangle_area _ _ (abs_nonneg _) hx).trans (by rw [sq_abs])
  linarith

theorem meanPoint_mem (x : Point d) (hx : x ∈ G.carrier) : meanPoint x ∈ G.carrier := by
  let e (i : Fin d) := decide (x i < 0)
  have he : meanPoint x = reflect e x := by
    funext j
    by_cases hj : x j < 0
    · simp [meanPoint,reflect,e,hj,abs_of_neg hj]
    · simp [meanPoint,reflect,e,hj,abs_of_nonneg (le_of_not_gt hj)]
  rw [he]
  exact G.signs e x hx

theorem means_mem (hv : volume G.carrier = 1) : means G ∈ G.carrier := by
  have hi : Integrable meanPoint G.uniform := by
    rw [uniform_eq G hv]
    exact (show Continuous (meanPoint (d:=d)) from
      continuous_pi fun i => (continuous_apply i).abs).continuousOn.integrableOn_compact G.compact
  have hm : ∀ᵐ x ∂G.uniform, meanPoint x ∈ G.carrier := by
    rw [uniform_eq G hv]
    exact (ae_restrict_mem G.compact.measurableSet).mono (meanPoint_mem G)
  have he : means G = ∫ x, meanPoint x ∂G.uniform := by
    funext i
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => ℝ) i).integral_comp_comm hi
  rw [he]
  exact G.convex.integral_mem G.compact.isClosed hm hi

theorem box_mem {x y : Point d} (hx : x ∈ G.carrier) (hy : ∀ i, |y i| ≤ x i) :
    y ∈ G.carrier := by
  let z (s : Finset (Fin d)) : Point d := fun j => if j ∈ s then y j else x j
  have h (s : Finset (Fin d)) : z s ∈ G.carrier := by
    induction s using Finset.induction_on with
    | empty => simpa [z] using hx
    | @insert i s hi ih =>
      have he : z (insert i s) = Function.update (z s) i (y i) := by
        funext j
        by_cases hj : j=i <;> simp [z,hj]
      rw [he]
      change y i ∈ G.coordSection i (z s)
      rw [G.coordSection_eq_Icc i (G.coordSection_nonempty i ih),mem_Icc,← abs_le]
      apply le_trans (hy i)
      have hh := G.le_halfLength i (z := z s) (t := z s i)
        (by simpa [Body.coordSection] using ih)
      rwa [show z s i = x i by simp [z,hi]] at hh
  simpa [z] using h Finset.univ

theorem scale_bound (hd : 0 < d) (hv : volume G.carrier = 1) {L : ℝ}
    (hc : ScalarCovariance (volume.restrict G.carrier) L) : L^2 ≤ 1/2 := by
  by_contra! h
  have hp (i : Fin d) : 1/2 < means G i := by
    have hh := coord_moment G hv i
    have hn : 0 ≤ means G i := integral_nonneg fun _ => abs_nonneg _
    rw [uniform_eq G hv, scalarCovariance_coord hc] at hh
    nlinarith
  have hn : -(means G) ≤ means G := fun i => neg_le_self (by linarith [hp i] : 0 ≤ means G i)
  have he : Icc (-(means G)) (means G) ⊆ G.carrier := by
    intro x hx
    exact box_mem G (means_mem G hv) fun i => abs_le.mpr ⟨hx.1 i,hx.2 i⟩
  have hh := measureReal_mono he G.compact.measure_lt_top.ne (μ := volume)
  rw [measureReal_def, Real.volume_Icc_pi_toReal hn,measureReal_def,hv,ENNReal.toReal_one] at hh
  have ht : 1 < ∏ i, (means G i - (-means G) i) := by
    have hl (i : Fin d) : 1 < means G i - (-means G) i := by simp only [Pi.neg_apply]; linarith [hp i]
    simpa using Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ) (f := fun _ => (1:ℝ))
      (fun _ _ => one_pos) (fun i _ => hl i) ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  exact ht.not_ge hh

def poly (x : ℝ) := 3 - 2*x^2

theorem poly_int {s : ℝ} (hs : 0 ≤ s) : (∫ y in Icc (-s) s, poly y) = 6*s-4*s^3/3 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hs)]
  unfold poly
  erw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ => 2*x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow,smul_eq_mul]
  norm_num
  ring

theorem poly_int_bound {s : ℝ} (hs : 0 ≤ s) : (∫ y in Icc (-s) s, poly y) ≤ 2*Real.sqrt 6 := by
  rw [poly_int hs]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hn := Real.sqrt_nonneg 6
  nlinarith [mul_nonneg (sq_nonneg (2*s - Real.sqrt 6)) (add_nonneg hs hn),congrArg (· * s) h,
    congrArg (· * Real.sqrt 6) h]

theorem band_int {r : ℝ} (hr : 0 ≤ r) (hr' : 3*r ≤ Real.sqrt 6) (s : ℝ) (hs : 0 ≤ s) :
    (∫ y in Icc (-s) s, r * poly y) ≤
    ∫ y in Icc (-s) s, (Ioo (-r) r).indicator (fun _ => Real.sqrt 6) y := by
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
  have h : Ioo (-(min r s)) (min r s) ⊆ Icc (-s) s ∩ Ioo (-r) r := by
    intro x hx
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [hx.1,hx.2,min_le_left r s,min_le_right r s]
  have hm := measureReal_mono h (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
    (μ := volume)
  rw [Real.volume_real_Ioo_of_le (neg_le_self (le_min hr hs))] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))
  rcases le_total r s with hle | hle
  · rw [min_eq_left hle]
    exact (mul_le_mul_of_nonneg_left (poly_int_bound hs) hr).trans_eq (by ring)
  · rw [min_eq_right hle,poly_int hs]
    nlinarith [mul_le_mul_of_nonneg_right hr' hs, mul_nonneg hr (pow_nonneg hs 3)]

def select (u : Point d) (J : Finset (Fin d)) := {x : Point d | ∀ i ∈ J, u i ≤ |x i|}

theorem select_meas (u : Point d) (J : Finset (Fin d)) : MeasurableSet (select u J) := by
  simp only [select,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (continuous_apply i).abs.measurable

def pr (u : Point d) (J : Finset (Fin d)) := G.uniform.real (select u J)

theorem band_loss (hv : volume G.carrier = 1) (u : Point d) {i : Fin d}
    {J : Finset (Fin d)} (hi : i ∉ J)
    (hi2 : (∫ x in G.carrier, x i ^ 2) ≤ 1/2) (hr : 0 ≤ u i) (hr' : 3*u i ≤ Real.sqrt 6) :
    u i * (3 * pr G u J - 1) ≤ Real.sqrt 6 * (pr G u J - pr G u (insert i J)) := by
  let F (x : Point d) := (select u J).indicator (fun _ => (1:ℝ)) x
  let B (y : ℝ) := (Ioo (-(u i)) (u i)).indicator (fun _ => Real.sqrt 6) y
  let μ := volume.restrict G.carrier
  have : IsProbabilityMeasure μ := ⟨by simp [μ,hv]⟩
  have hf (x) : 0 ≤ F x := indicator_nonneg (fun _ _ => zero_le_one) x
  have hf' (x : Point d) (y) : F (Function.update x i y) = F x := by
    have hh : Function.update x i y ∈ select u J ↔ x ∈ select u J := by
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    unfold F indicator; split_ifs <;> grind
  have hl (x : Point d) : F x * (u i * poly (x i)) =
      (select u J).indicator (fun x => u i * poly (x i)) x := by
    by_cases h : x ∈ select u J <;> simp [F,h]
  have hb (x : Point d) : F x * B (x i) =
      (select u J \ select u (insert i J)).indicator (fun _ => Real.sqrt 6) x := by
    have he : x ∈ select u J \ select u (insert i J) ↔ x ∈ select u J ∧ x i ∈ Ioo (-(u i)) (u i) := by
      simp only [mem_sdiff,select,mem_ofPred_eq, Finset.forall_mem_insert,mem_Ioo,← abs_lt]
      grind
    unfold F B indicator
    split_ifs <;> grind
  have hli : IntegrableOn (fun x => F x * (u i * poly (x i))) G.carrier := by
    simp_rw [hl]
    apply Integrable.indicator _ (select_meas u J)
    exact (show Continuous (fun x : Point d => u i * poly (x i)) by unfold poly; fun_prop).continuousOn.integrableOn_compact G.compact
  have hh := (select_meas u J).diff (select_meas u (insert i J))
  have hbi : Integrable (fun x => F x * B (x i)) μ := by
    simp_rw [hb]
    exact (integrable_const _).indicator hh
  have h := G.coordinate_comparison i F (fun y => u i * poly y) B hf hf' hli hbi (band_int hr hr')
  rw [pr,pr,uniform_eq G hv]
  change (∫ x, F x * (u i * poly (x i)) ∂μ) ≤ ∫ x, F x * B (x i) ∂μ at h
  simp_rw [hl,hb] at h
  rw [integral_indicator (select_meas u J), integral_indicator hh, setIntegral_const,smul_eq_mul,
    measureReal_sdiff (show select u (insert i J) ⊆ select u J from fun _ hx j hj =>
      hx j (Finset.mem_insert_of_mem hj)) (select_meas _ _),
    mul_comm _ (Real.sqrt _),integral_const_mul] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr) h
  have hi : Integrable (fun x : Point d => x i ^ 2) μ :=
    ((continuous_apply i).pow 2).continuousOn.integrableOn_compact G.compact
  unfold poly
  rw [integral_sub (integrable_const _) (hi.restrict.const_mul 2),setIntegral_const,
    smul_eq_mul,integral_const_mul,mul_comm _ (3:ℝ)]
  apply sub_le_sub_left
  linarith [(setIntegral_le_integral (s := select u J) hi (ae_of_all _ fun _ => sq_nonneg _)).trans hi2]

theorem total_loss (hv : volume G.carrier = 1) (u : Point d) (hu : 0 ≤ u)
    (hu' : ∀ i, 3 * u i ≤ Real.sqrt 6)
    (h2 : ∀ i, (∫ x in G.carrier, x i ^ 2) ≤ 1/2) (J : Finset (Fin d)) :
    (∑ i ∈ J, u i) * (3 * pr G u J - 1) ≤ Real.sqrt 6 * (1 - pr G u J) := by
  induction J using Finset.induction_on with
  | empty =>
    have e : select u ∅ = univ := eq_univ_of_forall (fun _ => by simp [select])
    simp [pr,e]
  | @insert i J hi ih =>
    have hm : pr G u (insert i J) ≤ pr G u J :=
      measureReal_mono (fun _ hx j hj => hx j (Finset.mem_insert_of_mem hj))
    have hb := band_loss G hv u hi (h2 i) (hu i) (hu' i)
    rw [Finset.sum_insert hi]
    have hn : 0 ≤ u i + ∑ j ∈ J, u j := add_nonneg (hu i) (Finset.sum_nonneg fun j _ => hu j)
    linarith only [hb,ih,mul_le_mul_of_nonneg_left hm hn]

lemma surv_as_pr (u : Point d) : surv G u = pr G u Finset.univ := by
  unfold surv pr
  simp [event,select]

open Filter Topology
theorem surv_exp (hv : volume G.carrier = 1) (u : Point d) (hu : 0 ≤ u)
    (h2 : ∀ i, (∫ x in G.carrier, x i ^ 2) ≤ 1/2) :
    surv G u ≤ Real.exp (-(2/Real.sqrt 6) * ∑ i, u i) := by
  rcases le_or_gt (surv G u) 0 with hz|hp
  · exact hz.trans (Real.exp_pos _).le
  let c := Real.log (surv G u)
  let A := ∑ i, u i
  have hn : 0 ≤ A := Finset.sum_nonneg fun i _ => hu i
  have hs : 0 < Real.sqrt 6 := by positivity
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, (2+3*c*t)*A ≤ -(Real.sqrt 6)*c := by
    have H : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 3*(t*u i) ≤ Real.sqrt 6 := by
      apply eventually_all.mpr
      intro i
      have h : ∀ᶠ t : ℝ in 𝓝[>] 0, 3*(t*u i) < Real.sqrt 6 :=
        (show Continuous (fun t : ℝ => 3*(t*u i)) by fun_prop).continuousWithinAt
          (gt_mem_nhds (show 3*(0*u i) < Real.sqrt 6 by simp))
      exact h.mono fun _ h => le_of_lt h
    filter_upwards [H,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with t ht ht0 ht1
    have hpos : 0 < t := ht0
    have hlow : c*t + 1 ≤ pr G (t • u) Finset.univ := by
      rw [← surv_as_pr]
      refine (Real.add_one_le_exp _).trans ?_
      rw [show Real.exp (c*t) = surv G u ^ t from (Real.rpow_def_of_pos hp t).symm]
      exact surv_ray G u hu hpos ht1
    have hh := total_loss G hv (t • u) (fun i => mul_nonneg hpos.le (hu i)) ht h2 Finset.univ
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum] at hh
    change t*A * _ ≤ _ at hh
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hh,mul_le_mul_of_nonneg_left hlow (mul_nonneg hpos.le hn),
      mul_le_mul_of_nonneg_left hlow hs.le]
  have h := le_of_tendsto
    (show Tendsto (fun t : ℝ => (2+3*c*t)*A) (𝓝[>] 0) (𝓝 ((2+3*c*0)*A)) from
      (show Continuous (fun t : ℝ => (2+3*c*t)*A) by fun_prop).continuousWithinAt) ht
  rw [← Real.log_le_iff_le_exp hp, neg_mul,div_mul_eq_mul_div,← neg_div,le_div_iff₀ hs]
  change c * _ ≤ -(2*A)
  linarith

theorem joint : Unconditional.JointUpperTail := by
  intro d hd G hG J u hu
  obtain ⟨hv,L,_,hcov⟩ := hG
  have hh (i : Fin d) : (∫ x in G.carrier, x i ^ 2) ≤ 1/2 :=
    (scalarCovariance_coord hcov i).trans_le (scale_bound G hd hv hcov)
  let v : Point d := fun i => if i ∈ J then u i else 0
  have hn : 0 ≤ v := by
    intro i
    change 0 ≤ if i ∈ J then u i else 0
    split <;> simp [hu]
  have he : event v ∅ = ⋂ i ∈ J, {x : Point d | u i ≤ |x i|} := by
    ext x
    simp only [event,mem_ofPred_eq,mem_iInter,Finset.notMem_empty,
      IsEmpty.forall_iff,implies_true,and_true]
    constructor
    · intro h i hi
      simpa [v,hi] using h i
    · intro h i
      by_cases hi : i ∈ J
      · simpa [v,hi] using h i hi
      · simp [v,hi]
  have es : ∑ i, v i = ∑ i ∈ J, u i := by
    simp [v]
  have h := surv_exp G hv v hn hh
  rwa [surv,he,uniform_eq G hv,es] at h

end PilotLean.A

namespace PilotLean.A.Peak
open Filter Topology
variable {d : ℕ} (N : Law d) (i : Fin d)

def half (s : ℝ) := {x : Point d | s ≤ x i}
def tail (t : ℝ) := N.μ.real {x | t ≤ |x i|}

theorem half_meas (s : ℝ) : MeasurableSet (half i s) :=
  measurableSet_le measurable_const (measurable_pi_apply i)

lemma half_mass (s : ℝ) : N.μ (half i s) = N.μ {x | x i ≤ -s} := by
  let e : Fin d → Bool := fun _ => true
  have he : reflect e '' half i s = {x | x i ≤ -s} := by
    rw [Set.image_eq_preimage_of_inverse (f := reflect e) (g := reflect e)
      (reflect_twice e) (reflect_twice e)]
    ext x
    simp [half,reflect,e]; constructor <;> intro <;> linarith
  rw [← he,N.signs e _ (half_meas i s)]

theorem half_zero : 1 ≤ 2*N.μ (half i 0) := by
  have he : half i 0 ∪ {x | x i ≤ -(0:ℝ)} = univ :=
    eq_univ_of_forall fun x => by simpa [half] using le_total 0 (x i)
  have hh := measure_union_le (μ:=N.μ) (half i 0) {x | x i ≤ -(0:ℝ)}
  rwa [he,measure_univ,← half_mass,← two_mul] at hh

theorem tail_half {s : ℝ} (hs : 0 < s) : tail N i s = (2*N.μ (half i s)).toReal := by
  have he : {x : Point d | s ≤ |x i|} = half i s ∪ {x | x i ≤ -s} := by
    ext x
    simp [half,le_abs]; grind
  rw [tail,measureReal_def,he,measure_union _ (measurableSet_le (measurable_pi_apply i) measurable_const),
    ← half_mass,← two_mul]
  exact disjoint_left.mpr fun x (hx : s ≤ x i) (hx' : x i ≤ -s) => by linarith

theorem half_submul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    N.μ (half i 0) * N.μ (half i (s+t)) ≤ N.μ (half i s) * N.μ (half i t) := by
  rw [(half_meas i 0).measure_eq_iSup_isCompact N.μ, (half_meas i (s+t)).measure_eq_iSup_isCompact N.μ]
  simp only [ENNReal.iSup_mul, ENNReal.mul_iSup, iSup_le_iff]
  intro B hB hL A hA hK
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp
  rcases B.eq_empty_or_nonempty with rfl|hb
  · simp
  have H (r : ℝ) (hr : 0 < r) (hr' : r < s+t) :
      N.μ A ^ (1-r/(s+t)) * N.μ B ^ (r/(s+t)) ≤ N.μ (half i r) := by
    have hp := add_pos hs ht
    have hq := (div_lt_one hp).mpr hr'
    have h₀ := div_pos hr hp
    refine (N.logConcave A B hK ha hL hb _ h₀ hq).trans (measure_mono ?_)
    rintro z ⟨x,hx,y,hy,rfl⟩
    have hx₀ : 0 ≤ x i := hA hx
    have hy₀ : s+t ≤ y i := hB hy
    change r ≤ (1-r/(s+t))*x i + (r/(s+t))*y i
    exact le_add_of_nonneg_of_le (mul_nonneg (by linarith) hx₀)
      ((div_mul_cancel₀ _ hp.ne').symm.le.trans (mul_le_mul_of_nonneg_left hy₀ h₀.le))
  have h := mul_le_mul (H s hs (by linarith)) (H t ht (by linarith)) bot_le bot_le
  have hs₀ : 0 ≤ 1 - s/(s+t) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have ht₀ : 0 ≤ 1 - t/(s+t) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  rw [mul_mul_mul_comm,← ENNReal.rpow_add_of_nonneg _ _ hs₀ ht₀,
    ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    show (1-s/(s+t))+(1-t/(s+t)) = 1 by field_simp; ring,
    ← add_div,div_self (by positivity),ENNReal.rpow_one,ENNReal.rpow_one] at h
  exact h

theorem submul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    tail N i (s+t) ≤ tail N i s * tail N i t := by
  rw [tail_half N i (add_pos hs ht),tail_half N i hs,tail_half N i ht,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (by finiteness)
  rw [mul_mul_mul_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bot_le
  calc
    _ ≤ (2 * N.μ (half i 0)) * N.μ (half i (s+t)) := le_mul_of_one_le_left bot_le (half_zero N i)
    _ ≤ 2*(N.μ (half i s)*N.μ (half i t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (half_submul N i hs ht) bot_le

lemma infinite_triangle (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun s => max (a-s) 0) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), max (a-s) 0) = a^2/2 := by
  let f (s : ℝ) := max (a-s) 0
  have he : f = (Iic a).indicator f := by
    funext x
    by_cases h : x ≤ a
    · exact (indicator_of_mem h _).symm
    · rw [indicator_of_notMem h]
      exact max_eq_right (by linarith)
  change IntegrableOn f _ ∧ (∫ s in Ioi (0:ℝ), f s) = _
  rw [he,integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,inter_comm (Iic a), setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic]
  exact ⟨(show Continuous f by unfold f; fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc |>.mono_set Ioc_subset_Icc_self, triangle_area a a ha le_rfl⟩

variable {N} {σ : ℝ}
theorem moment (hσ : 0 < σ) (hc : ScalarCovariance N.μ σ) :
    Integrable (fun x => |x i|) N.μ ∧ (2/3)*σ ≤ ∫ x, |x i| ∂N.μ := by
  have h2 := scalarCovariance_coord hc i
  have hi : Integrable (fun x => x i ^ 2) N.μ := Integrable.of_integral_ne_zero (by rw [h2]; positivity)
  have hi' : Integrable (fun x => |x i|) N.μ := by
    exact (hi.add (integrable_const 1)).mono' (continuous_apply i).abs.aestronglyMeasurable
      (ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs,abs_abs,Pi.add_apply]
        nlinarith [sq_abs (x i),sq_nonneg (|x i| - 1)])
  let m := ∫ x, |x i| ∂N.μ
  have hm : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  have he : m = (∫ s in Ioi 0, tail N i s) :=
    hi'.integral_eq_integral_meas_le (ae_of_all _ fun _ => abs_nonneg _)
  have hm' : m ≠ 0 := by
    intro hz
    have hz' := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi').mp hz
    have hz'' : (∫ x, x i ^ 2 ∂N.μ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz'] with x hx
      simp only [Pi.zero_apply,abs_eq_zero] at hx
      simp [hx]
    linarith [sq_pos_of_pos hσ]
  let v := (volume : Measure ℝ).restrict (Ioi 0)
  have ht : Integrable (tail N i) v := Integrable.of_integral_ne_zero (he ▸ hm')
  let F (x : Point d) (s : ℝ) := max (|x i| - s) 0
  have hF : Integrable (Function.uncurry F) (N.μ.prod v) := by
    apply (integrable_prod_iff (show Continuous (Function.uncurry F) by
      unfold F Function.uncurry; fun_prop).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (infinite_triangle _ (abs_nonneg (x i))).1,?_⟩
    refine (hi.div_const 2).congr (ae_of_all _ fun x => ?_)
    change x i ^ 2 / 2 = ∫ s, ‖max (|x i|-s) 0‖ ∂v
    simp_rw [Real.norm_of_nonneg (le_max_right _ (0:ℝ))]
    exact ((infinite_triangle _ (abs_nonneg (x i))).2.trans (by rw [sq_abs])).symm
  have hs (s : ℝ) (hs : 0 < s) : (∫ x, F x s ∂N.μ) ≤ tail N i s * m := by
    have hu : Integrable (fun x => F x s) N.μ := by
      refine hi'.mono' (show Continuous (fun x => F x s) by unfold F; fun_prop).aestronglyMeasurable ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) (abs_nonneg _)
    have h₀ : 0 ≤ᵐ[N.μ] (fun x => F x s) := ae_of_all _ fun _ => le_max_right _ _
    rw [hu.integral_eq_integral_meas_le h₀,he,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
      (ht.const_mul (tail N i s)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    change 0 < t at ht0
    have heq : {x | t ≤ F x s} = {x | s+t ≤ |x i|} := by
      ext x
      simp only [mem_ofPred_eq,F,le_max_iff,not_le.mpr ht0,or_false]
      constructor <;> intro <;> linarith
    simp only [heq]
    exact submul N i hs ht0
  have hp := integral_mono_ae hF.integral_prod_right (ht.mul_const m)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs' => hs s hs')
  erw [← integral_integral_swap (f := F) hF,integral_mul_const,← he] at hp
  have hq : (∫ x, ∫ s, F x s ∂v ∂N.μ) = σ^2/2 := by
    rw [← h2,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact (infinite_triangle _ (abs_nonneg (x i))).2.trans (by rw [sq_abs])
  refine ⟨hi',?_⟩
  change _ ≤ m
  nlinarith

variable {ρ : Point d → ℝ} (h : LogDensity N ρ)
include h

theorem density_set {S : Set (Point d)} (hs : MeasurableSet S) :
    N.μ.real S = ∫ x in S, ρ x := by
  rw [← integral_indicator_one hs, h.law, densityLaw,
    integral_withDensity_eq_integral_toReal_smul h.usc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx, ENNReal.toReal_ofReal (h.nonneg _)]

theorem density_integral : (∫ x, ρ x) = 1 := by
  simpa using (density_set h MeasurableSet.univ).symm

theorem root_lower (x : Point d) :
    ρ 0 * ρ x ≤ ρ ((1/2:ℝ) • x)^2 := by
  have hh := h.logConcave 0 x (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_zero,zero_add,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hh
  have h2 := pow_le_pow_left₀ (by positivity) hh 2
  rwa [mul_pow,Real.sq_sqrt (h.nonneg _),Real.sq_sqrt (h.nonneg _)] at h2

theorem level_mass (hd : 0 < d) {K : Body d}
    (hK : K.carrier = {x | ρ 0 / 64^d ≤ ρ x}) : N.μ.real K.carrierᶜ ≤ 1/4 := by
  have hbound (x : Point d) (hx : x ∈ K.carrierᶜ) : ρ x ≤ (8^d:ℝ)⁻¹ * ρ ((1/2:ℝ) • x) := by
    rw [hK,mem_compl_iff,mem_ofPred_eq, not_le,lt_div_iff₀ (by positivity)] at hx
    rw [le_inv_mul_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (h.nonneg _)
    rw [mul_pow,← pow_mul,mul_comm d, pow_mul,show (8:ℝ)^2=64 by norm_num]
    refine le_trans ?_ (root_lower h _)
    nlinarith [mul_le_mul_of_nonneg_right hx.le (h.nonneg x)]
  have hi : Integrable ρ := Integrable.of_integral_ne_zero ((density_integral h).trans_ne one_ne_zero)
  have hj : Integrable (fun x => (8^d:ℝ)⁻¹ * ρ ((1/2:ℝ) • x)) :=
    (hi.comp_smul (by norm_num : (1/2:ℝ) ≠ 0)).const_mul _
  rw [density_set h K.compact.measurableSet.compl]
  refine (setIntegral_mono_on hi.integrableOn hj.integrableOn K.compact.measurableSet.compl hbound).trans ?_
  refine (setIntegral_le_integral hj (ae_of_all _ fun x => mul_nonneg (by positivity) (h.nonneg _))).trans ?_
  rw [integral_const_mul,volume.integral_comp_smul_of_nonneg _ _ (hR:= by norm_num),
    density_integral h,smul_eq_mul,mul_one, Module.finrank_pi,Fintype.card_fin,
    ← mul_inv,← mul_pow]
  norm_num
  have h4 : (4:ℝ) ≤ 4^d := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hd
  simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) h4

omit h
theorem level_mean {K : Body d} (hm : N.μ.real K.carrierᶜ ≤ 1/4)
    (hσ : 0 < σ) (hc : ScalarCovariance N.μ σ) :
    σ/6 ≤ ∫ x in K.carrier, |x i| ∂N.μ := by
  obtain ⟨hi,hlo⟩ := moment i hσ hc
  have h2 := scalarCovariance_coord hc i
  have h2i : Integrable (fun x => x i ^ 2) N.μ :=
    Integrable.of_integral_ne_zero (by rw [h2]; positivity)
  have he (x : Point d) : |x i| ≤ x i ^ 2 / (4*σ) + σ := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (x i),sq_nonneg (|x i| - 2*σ)]
  have hh := integral_mono (hi.restrict (s:=K.carrierᶜ))
    ((h2i.restrict.div_const (4*σ)).add (integrable_const σ)) he
  simp only [Pi.add_apply] at hh
  erw [integral_add (h2i.restrict.div_const (4*σ)) (integrable_const σ),
    integral_div,setIntegral_const,smul_eq_mul] at hh
  have hb : (∫ x in K.carrierᶜ, x i ^ 2 ∂N.μ)/(4*σ) ≤ σ/4 := by
    rw [div_le_iff₀ (by positivity)]
    exact (setIntegral_le_integral h2i (ae_of_all _ fun _ => sq_nonneg _)).trans_eq (by rw [h2]; ring)
  rw [← integral_add_compl K.compact.measurableSet hi] at hlo
  linarith [mul_le_mul_of_nonneg_right hm hσ.le]

theorem level_contains {K : Body d} (hm : N.μ.real K.carrierᶜ ≤ 1/4)
    (hσ : 0 < σ) (hc : ScalarCovariance N.μ σ) :
    Icc (fun _ => -(σ/6)) (fun _ => σ/6) ⊆ K.carrier := by
  have hi : IntegrableOn meanPoint K.carrier N.μ :=
    (show Continuous (meanPoint (d:=d)) from
      continuous_pi fun i => (continuous_apply i).abs).continuousOn.integrableOn_compact K.compact
  have hm' (x : Point d) : K.carrier.indicator meanPoint x ∈ K.carrier := by
    by_cases hx : x ∈ K.carrier
    · rw [indicator_of_mem hx]
      exact meanPoint_mem K x hx
    · rw [indicator_of_notMem hx]
      exact K.zero_mem
  have hmem := K.convex.integral_mem K.compact.isClosed (ae_of_all N.μ hm')
    (hi.integrable_indicator K.compact.measurableSet)
  rw [integral_indicator K.compact.measurableSet] at hmem
  intro y hy
  refine box_mem K hmem fun j => ?_
  have he : (∫ x in K.carrier, |x j| ∂N.μ) = (∫ x in K.carrier, meanPoint x ∂N.μ) j :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => ℝ) j).integral_comp_comm hi
  rw [← he]
  exact (abs_le.mpr ⟨hy.1 j,hy.2 j⟩).trans (level_mean j hm hσ hc)

theorem peak : BobkovPeak 192 := by
  intro d hd N _ ρ h σ hσ hc
  have hp := h.peak_pos
  have hs : ρ 0 / 64^d ∈ Ioo (0:ℝ) (ρ 0) :=
    ⟨by positivity,div_lt_self hp (one_lt_pow₀ (by norm_num) hd.ne')⟩
  obtain ⟨K,hK⟩ := h.levels _ hs
  have hh := level_contains (level_mass h hd hK) hσ hc
  let l : Point d := fun _ => -(σ/6)
  let r : Point d := fun _ => σ/6
  have hlr : l ≤ r := fun _ => neg_le_self (by positivity : 0 ≤ σ/6)
  have he : (volume (Icc l r)).toReal = (σ/3)^d := by
    rw [Real.volume_Icc_pi_toReal hlr]
    simp only [l,r,show σ/6 - -(σ/6) = σ/3 by ring,Finset.prod_const, Finset.card_univ,Fintype.card_fin]
  have hl : ∀ x ∈ Icc l r, ρ 0 / 64^d ≤ ρ x := by
    rw [hK] at hh
    exact fun _ hx => hh hx
  have H := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤)
    ((h.levelLower measurableSet_Icc hl).trans prob_le_one)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1.le, he, ENNReal.toReal_one] at H
  rw [div_pow,le_div_iff₀ (by positivity)]
  rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity),one_mul,← mul_pow] at H
  norm_num at H
  exact H

theorem peak_exists : ∃ C : ℝ, 0 < C ∧ BobkovPeak C := ⟨192,by norm_num,peak⟩

theorem geometry_of_borell (hb : BorellDensity) : GeometryResults :=
  GeometryResults.mk solved hb peak_exists joint

end PilotLean.A.Peak

end
