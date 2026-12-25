module

public import Unconditional.Proofs.AlmostOrthogonality
public import Unconditional.Proofs.ScalarInterpolation
public import Unconditional.Proofs.FractionalSymbols

@[expose] public section

/-! The heat maximal inequality for finite families of times. -/

noncomputable section
namespace PilotLean.D.Global
open PilotLean.Phase
open MeasureTheory Filter Unconditional Unconditional.Reduction Set ProbabilityTheory ColumnCalc
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace Real Topology
variable {d : ℕ} {p t s : ℝ} {μ : Measure (Point d)} [IsProbabilityMeasure μ]
abbrev Fn (d : ℕ) := Point d → ℝ
variable {f g : Fn d}

structure Nice (f : Fn d) : Prop where
  meas : Measurable f
  int : Integrable f
  bdd : ∃ K : ℝ, ∀ x, |f x| ≤ K

def av (μ : Measure (Point d)) (t : ℝ) (f : Fn d) (x : Point d) :=
  ∫ y, f (x - t • y) ∂μ
def H (t : ℝ) (f : Fn d) := av (scoreMeasure d 1) (Real.sqrt t) f

theorem Nice.add (h : Nice f) (k : Nice g) : Nice (f+g) := by
  obtain ⟨A,hA⟩ := h.bdd
  obtain ⟨B,hB⟩ := k.bdd
  exact ⟨h.meas.add k.meas,h.int.add k.int,A+B,fun x =>
    (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

theorem Nice.sub (h : Nice f) (k : Nice g) : Nice (f-g) := by
  obtain ⟨A,hA⟩ := h.bdd
  obtain ⟨B,hB⟩ := k.bdd
  exact ⟨h.meas.sub k.meas,h.int.sub k.int,A+B,fun x =>
    (abs_sub _ _).trans (add_le_add (hA x) (hB x))⟩

theorem Nice.abs (h : Nice f) : Nice (fun x => |f x|) := by
  obtain ⟨A,hA⟩ := h.bdd
  exact ⟨h.meas.norm,h.int.abs,A,fun x => by simpa using hA x⟩

theorem Nice.maxi (h : Nice f) (k : Nice g) : Nice (fun x => max (f x) (g x)) := by
  obtain ⟨A,hA⟩ := h.bdd
  obtain ⟨B,hB⟩ := k.bdd
  refine ⟨h.meas.max k.meas,?_,max A B,fun x => ?_⟩
  · apply (h.int.abs.add k.int.abs).mono' (h.meas.max k.meas).aestronglyMeasurable
    filter_upwards with x
    simp only [Real.norm_eq_abs,Pi.add_apply]
    rcases le_total (f x) (g x) with he|he
    · rw [max_eq_right he]; exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [max_eq_left he]; exact le_add_of_nonneg_right (abs_nonneg _)
  · rcases le_total (f x) (g x) with he|he
    · rw [max_eq_right he]; exact le_max_of_le_right (hB x)
    · rw [max_eq_left he]; exact le_max_of_le_left (hA x)

theorem Nice.intPow (h : Nice f) (hp : 1 ≤ p) : Integrable (fun x => |f x|^p) := by
  obtain ⟨A,hA⟩ := h.bdd
  refine (h.int.abs.mul_const (A^(p-1))).mono' (h.meas.norm.pow_const p).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ = |f x| * |f x| ^ (p-1) := by
      conv_lhs => rw [← sub_add_cancel p 1,Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) zero_le_one,
        Real.rpow_one,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hA x)
      (by linarith)) (abs_nonneg _)

theorem Nice.slice (h : Nice f) (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    (t : ℝ) (x : Point d) : Integrable (fun y => f (x - t • y)) μ := by
  obtain ⟨A,hA⟩ := h.bdd
  exact (integrable_const A).mono' (h.meas.comp (by fun_prop : Measurable
    (fun y : Point d => x - t • y))).aestronglyMeasurable (ae_of_all _ fun _ => hA _)

theorem Nice.prod (h : Nice f) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun z : Point d × Point d => f (z.1 - t • z.2)) (volume.prod μ) := by
  refine (integrable_prod_iff' (h.meas.comp (by fun_prop : Measurable
    (fun z : Point d × Point d => z.1 - t • z.2))).aestronglyMeasurable).mpr ?_
  refine ⟨ae_of_all _ fun y => (measurePreserving_sub_right volume (t • y)).integrable_comp_of_integrable h.int, ?_⟩
  change Integrable (fun y => ∫ x, ‖f (x - t • y)‖) μ
  have ee (y : Point d) : (∫ x, ‖f (x - t • y)‖) = ∫ x, ‖f x‖ := integral_sub_right_eq_self (fun x => ‖f x‖) _
  simp_rw [ee]
  exact integrable_const _

theorem Nice.av (h : Nice f) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (t : ℝ) :
    Nice (av μ t f) := by
  obtain ⟨A,hA⟩ := h.bdd
  have hm := h.meas.comp (by fun_prop : Measurable
    (fun z : Point d × Point d => z.1 - t • z.2))
  refine ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    (h.prod μ t).integral_prod_left,A, fun x => ?_⟩
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (h.slice μ t x).norm
    (integrable_const A) (fun _ => hA _)).trans ?_)
  simp

theorem Nice.heat (h : Nice f) (t : ℝ) : Nice (H t f) := h.av _ _

theorem Hmono (t : ℝ) (h : Nice f) (k : Nice g) (e : f ≤ g) : H t f ≤ H t g :=
  fun x => integral_mono (h.slice _ _ x) (k.slice _ _ x) fun _ => e _

theorem Hpos (t : ℝ) (e : 0 ≤ f) : 0 ≤ H t f :=
  fun x => integral_nonneg fun y => e (x - Real.sqrt t • y)

theorem Hzero (f : Fn d) : H 0 f = f := by ext; simp [H,av]

theorem dot_dual (L : StrongDual ℝ (Point d)) :
    ∃ ξ : Point d, ∀ x, L x = -2 * π * dot x ξ := by
  refine ⟨fun i => L (Pi.single i 1) / (-2 * π),fun x => ?_⟩
  have e : x = ∑ i, x i • (Pi.single i 1 : Point d) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [e,map_sum]
  rw [dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  field_simp

theorem eq_law {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {u : Ω → Point d} (hu : Measurable u) (r : ℝ)
    (he : ∀ ξ : Point d, (∫ y, Complex.exp (↑(-2 * π * dot (u y) ξ) * Complex.I) ∂ρ) =
      dilatedPhase (scoreMeasure d 1) r ξ) :
    ρ.map u = (scoreMeasure d 1).map (r • ·) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply,charFunDual_apply,integral_map hu.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  obtain ⟨ξ,hξ⟩ := dot_dual L
  simp_rw [hξ]
  exact he ξ

theorem Hplus (h : Nice f) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    H s (H t f) = H (s+t) f := by
  let G := scoreMeasure d 1
  let u := fun z : Point d × Point d => Real.sqrt s • z.1 + Real.sqrt t • z.2
  have hm : Measurable u := by unfold u; fun_prop
  have hL : (G.prod G).map u = G.map (Real.sqrt (s+t) • ·) := by
    refine eq_law hm _ ?_
    intro ξ
    have e (x y : Point d) : dot (x+y) ξ = dot x ξ + dot y ξ := by
      simp [dot,add_mul,Finset.sum_add_distrib]
    dsimp only [u]
    simp_rw [e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    rw [integral_prod_mul (fun x : Point d => Complex.exp (↑(-2 * π * dot (√s • x) ξ) * Complex.I))
      (fun y : Point d => Complex.exp (↑(-2 * π * dot (√t • y) ξ) * Complex.I))]
    change dilatedPhase G (Real.sqrt s) ξ * dilatedPhase G (Real.sqrt t) ξ = _
    unfold G
    rw [score_phase,score_phase,score_phase,← Complex.ofReal_mul,← Real.exp_add,
      mul_pow,mul_pow,mul_pow,Real.sq_sqrt hs,Real.sq_sqrt ht,Real.sq_sqrt (add_nonneg hs ht)]
    ring_nf
  funext x
  have hme : Measurable (fun z => f (x-z)) := h.meas.comp (measurable_const.sub measurable_id)
  have e := congrArg (fun m => ∫ z, f (x-z) ∂m) hL
  rw [integral_map hm.aemeasurable hme.aestronglyMeasurable,
    integral_map (by fun_prop) hme.aestronglyMeasurable] at e
  obtain ⟨K,hK⟩ := h.bdd
  have hi : Integrable (fun z => f (x-u z)) (G.prod G) :=
    (integrable_const K).mono' (hme.comp hm).aestronglyMeasurable (ae_of_all _ fun _ => hK _)
  rw [integral_prod _ hi] at e
  simp only [u, ← sub_sub] at e
  exact e

theorem Nice.mem (h : Nice f) (hp : 1 ≤ p) : MemLp f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  rw [← integrable_norm_rpow_iff h.meas.aestronglyMeasurable (by positivity) (by finiteness),
    ENNReal.toReal_ofReal hp0.le]
  exact h.intPow hp

theorem Hsym (t : ℝ) (hm : Measurable f) :
    av (scoreMeasure d 1) (-Real.sqrt t) f = H t f := by
  have he : (scoreMeasure d 1).map (-Real.sqrt t • ·) =
      (scoreMeasure d 1).map (Real.sqrt t • ·) := by
    refine eq_law (by fun_prop) _ ?_
    intro ξ
    change dilatedPhase _ _ _ = _
    rw [score_phase,score_phase,neg_mul,neg_sq]
  funext x
  have hme : Measurable (fun z => f (x-z)) := hm.comp (measurable_const.sub measurable_id)
  have e := congrArg (fun m => ∫ z, f (x-z) ∂m) he
  rw [integral_map (by fun_prop) hme.aestronglyMeasurable,
    integral_map (by fun_prop) hme.aestronglyMeasurable] at e
  exact e

theorem Hpair (t : ℝ) (hf : Nice f) (hg : Measurable g) (K : ℝ) (hk : ∀ x, |g x| ≤ K) :
    (∫ x, H t f x * g x) = ∫ x, f x * H t g x := by
  let G := scoreMeasure d 1
  let r := Real.sqrt t
  let A (x y : Point d) := f (x - r • y) * g x
  let B (x y : Point d) := f x * g (x - -r • y)
  have hi : Integrable (Function.uncurry A) (volume.prod G) :=
    (hf.prod G r).mul_bdd (hg.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hk z.1)
  have hf' : Integrable (fun z : Point d × Point d => f z.1) (volume.prod G) :=
    (show MeasurePreserving Prod.fst (volume.prod G) (volume : Measure (Point d)) from
      ⟨measurable_fst, by simp [Measure.map_fst_prod]⟩).integrable_comp_of_integrable hf.int
  have hj : Integrable (Function.uncurry B) (volume.prod G) :=
    hf'.mul_bdd (hg.comp (by fun_prop : Measurable
      (fun z : Point d × Point d => z.1 - -r • z.2))).aestronglyMeasurable
      (ae_of_all _ fun z => hk _)
  rw [← Hsym t hg]
  unfold H av
  simp_rw [← integral_mul_const,← integral_const_mul]
  change (∫ x, ∫ y, A x y ∂G) = ∫ x, ∫ y, B x y ∂G
  rw [integral_integral_swap hi,integral_integral_swap hj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_sub_right_eq_self (fun x => B x y) (r • y)]
  simp [A,B,neg_smul]

theorem Hmass (t : ℝ) (h : Nice f) : (∫ x, H t f x) = ∫ x, f x := by
  simpa [H,av] using Hpair t h (g:=fun _ => 1) measurable_const 1 (by simp)

theorem Nice.powNice (h : Nice f) (e : 0 ≤ f) (hp : 1 ≤ p) : Nice (fun x => f x ^ p) := by
  obtain ⟨A,hA⟩ := h.bdd
  have he (x) : |f x| = f x := abs_of_nonneg (e x)
  refine ⟨h.meas.pow_const p,by simpa only [he] using h.intPow hp,A^p,fun x => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (e x) _)]
  exact Real.rpow_le_rpow (e x) ((le_abs_self _).trans (hA x)) (by linarith)

theorem Nice.smallPow (h : Nice f) (e : 0 ≤ f) (hp : 0 ≤ p) :
    ∃ B : ℝ, ∀ x, |f x ^ p| ≤ B := by
  obtain ⟨A,hA⟩ := h.bdd
  refine ⟨A^p,fun x => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (e x) _)]
  exact Real.rpow_le_rpow (e x) ((le_abs_self _).trans (hA x)) hp

theorem Hpow (t : ℝ) (hf : Nice f) (e : 0 ≤ f) (hp : 1 ≤ p) :
    (fun x => H t f x ^ p) ≤ H t (fun x => f x ^ p) := by
  intro x
  exact (convexOn_rpow hp).map_integral_le (f:=fun y => f (x - Real.sqrt t • y)) (μ:=scoreMeasure d 1) (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
    isClosed_Ici (ae_of_all _ fun _ => e _) (hf.slice _ _ x) ((hf.powNice e hp).slice _ _ x)

theorem Hpdec (t : ℝ) (hf : Nice f) (e : 0 ≤ f) (hp : 1 ≤ p) :
    (∫ x, H t f x ^ p) ≤ ∫ x, f x ^ p := by
  have h := hf.powNice e hp
  exact (integral_mono ((hf.heat t).powNice (Hpos t e) hp).int (h.heat t).int
    (Hpow t hf e hp)).trans_eq (Hmass t h)

theorem cross_int (hf : Nice f) (hg : Nice g) (eg : 0 ≤ g) (hp : 0 ≤ p) :
    Integrable (fun x => f x * g x ^ p) := by
  obtain ⟨K,hK⟩ := hg.smallPow eg hp
  exact hf.int.mul_bdd (hg.meas.pow_const p).aestronglyMeasurable (ae_of_all _ hK)

theorem cross (t : ℝ) (hf : Nice f) (ef : 0 ≤ f) (hg : Nice g) (eg : 0 ≤ g)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∫ x, H t f x * g x ^ p) ≤ ∫ x, f x * H t g x ^ p := by
  obtain ⟨K,hK⟩ := hg.smallPow eg hp
  rw [Hpair t hf (hg.meas.pow_const p) K hK]
  have hk (x : Point d) : Integrable (fun y => (g (x - Real.sqrt t • y)) ^ p) (scoreMeasure d 1) :=
    (integrable_const K).mono' ((hg.meas.comp (by fun_prop : Measurable
      (fun y : Point d => x - Real.sqrt t • y))).pow_const p).aestronglyMeasurable
      (ae_of_all _ fun _ => hK _)
  have he (x : Point d) : H t (fun z => g z ^ p) x ≤ H t g x ^ p :=
    (Real.concaveOn_rpow hp hp').le_map_integral (f:=fun y => g (x - Real.sqrt t • y))
      (Real.continuous_rpow_const hp).continuousOn isClosed_Ici (ae_of_all _ fun _ => eg _)
      (hg.slice _ _ x) (hk x)
  refine integral_mono ?_ (cross_int hf (hg.heat t) (Hpos t eg) hp)
    (fun x => mul_le_mul_of_nonneg_left (he x) (ef x))
  have hm := ((hg.meas.comp (by fun_prop : Measurable
    (fun z : Point d × Point d => z.1 - Real.sqrt t • z.2))).pow_const p).stronglyMeasurable
  refine hf.int.mul_bdd (c:=K) (hm.integral_prod_right' (ν:=scoreMeasure d 1)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  exact (norm_integral_le_integral_norm _).trans ((integral_mono (hk x).norm
    (integrable_const K) (fun _ => hK _)).trans (by simp))

theorem tangent {x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p * (x * y^(p-1)) ≤ x^p + (p-1) * y^p := by
  have h := Real.HolderConjugate.conjExponent hp
  have H := Real.young_inequality_of_nonneg hx (Real.rpow_nonneg hy (p-1)) h
  rw [← Real.rpow_mul hy,h.sub_one_mul_conj] at H
  refine (mul_le_mul_of_nonneg_left H h.pos.le).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ h.pos.ne', ← mul_div_assoc, mul_comm p, mul_div_assoc,
      show p / p.conjExponent = p-1 from (div_eq_iff h.symm.pos.ne').mpr h.sub_one_mul_conj.symm,mul_comm]

theorem max_step {x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p-1) * (max x y)^p - p * (x * (max x y)^(p-1)) ≤
      (p-1) * y^p - p * (x * y^(p-1)) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h]
  have e : x * x^(p-1) = x^p := by
    conv_rhs => rw [← sub_add_cancel p 1, Real.rpow_add_of_nonneg hx (by linarith) zero_le_one,
      Real.rpow_one,mul_comm]
  rw [e]
  linarith [tangent hp hx hy]

theorem recursion (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    (S : Finset ℝ) (a : ℝ) (ha : 0 ≤ a) (hs : ∀ t ∈ S, a ≤ t) :
    ∃ G : Fn d, Nice G ∧ 0 ≤ G ∧ H a f ≤ G ∧ (∀ t ∈ S, H (2*t-a) f ≤ G) ∧
      (p-1) * (∫ x, G x ^ p) ≤ p * (∫ x, H a f x * G x ^ (p-1)) := by
  induction S using Finset.induction_on_min generalizing a with
  | empty =>
    refine ⟨H a f,hf.heat _,Hpos _ ef,le_rfl,by simp,?_⟩
    have e (x) : H a f x * H a f x ^ (p-1) = H a f x ^ p := by
      conv_rhs => rw [← sub_add_cancel p 1, Real.rpow_add_of_nonneg (Hpos a ef x) (by linarith) zero_le_one,
        Real.rpow_one,mul_comm]
    simp_rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun x => Real.rpow_nonneg (Hpos a ef x) _)
  | insert b S hb ih =>
    have hab := hs b (Finset.mem_insert_self _ _)
    have hba := sub_nonneg.mpr hab
    obtain ⟨G,hG,eG,hbG,hd,hi⟩ := ih b (ha.trans hab) (fun t ht => (hb t ht).le)
    let X := H a f
    let Y := H (b-a) G
    have hx : Nice X := hf.heat _
    have hy : Nice Y := hG.heat _
    have ex : 0 ≤ X := Hpos _ ef
    have ey : 0 ≤ Y := Hpos _ eG
    let Z := fun x => max (X x) (Y x)
    have hz : Nice Z := hx.maxi hy
    have ez : 0 ≤ Z := fun x => le_max_of_le_left (ex x)
    refine ⟨Z,hz,ez,fun _ => le_max_left _ _,?_,?_⟩
    · intro t ht
      have hbt : b ≤ t := (Finset.mem_insert.mp ht).elim (fun h => h.ge) (fun ht => (hb t ht).le)
      have hd' : H (2*t-b) f ≤ G := by
        rcases Finset.mem_insert.mp ht with rfl|ht
        · rw [show 2*t-t = t by ring]
          exact hbG
        · exact hd t ht
      have h := Hmono (b-a) (hf.heat _) hG hd'
      rw [Hplus hf hba (by linarith),show b-a+(2*t-b) = 2*t-a by ring] at h
      exact fun x => le_max_of_le_right (h x)
    · have hq : 0 ≤ p-1 := by linarith
      have hv := cross (b-a) hx ex hG eG hq (by linarith)
      unfold X at hv
      rw [Hplus hf hba ha, sub_add_cancel] at hv
      have hw := Hpdec (b-a) hG eG hp.le
      have hstep := integral_mono
        ((((hz.powNice ez hp.le).int).const_mul (p-1)).sub ((cross_int hx hz ez hq).const_mul p))
        ((((hy.powNice ey hp.le).int).const_mul (p-1)).sub ((cross_int hx hy ey hq).const_mul p))
        (fun x => max_step hp (ex x) (ey x))
      simp only [Pi.sub_apply] at hstep
      rw [integral_sub ((hz.powNice ez hp.le).int.const_mul _) ((cross_int hx hz ez hq).const_mul _),
        integral_sub ((hy.powNice ey hp.le).int.const_mul _) ((cross_int hx hy ey hq).const_mul _),
        integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at hstep
      exact sub_nonpos.mp (hstep.trans (sub_nonpos.mpr
        ((mul_le_mul_of_nonneg_left hw hq).trans (hi.trans (mul_le_mul_of_nonneg_left hv (by linarith))))))

def heatC (p : ℝ) := (2:ℝ)^p/(p-1)

theorem heat_max (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    (S : Finset ℝ) (hs : ∀ t ∈ S, 0 ≤ t) :
    ∃ G : Fn d, Nice G ∧ 0 ≤ G ∧ (∀ t ∈ S, H t f ≤ G) ∧
      (∫ x, G x ^ p) ≤ heatC p * (∫ x, f x ^ p) := by
  obtain ⟨G,hG,eG,_,hd,hi⟩ := recursion hp hp' hf ef (S.image (· / 2)) 0 le_rfl (by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact div_nonneg (hs _ hu) (by norm_num))
  rw [Hzero] at hi
  refine ⟨G,hG,eG,?_,?_⟩
  · intro t ht
    simpa only [sub_zero,show 2*(t/2)=t by ring] using hd (t/2) (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
  have hc := cross_int hf hG eG (by linarith : 0 ≤ p-1)
  have ha := (hf.powNice ef hp.le).int.const_mul ((2:ℝ)^p)
  have hb := (hG.powNice eG hp.le).int.const_mul (p-1)
  have ht := integral_mono (hc.const_mul (2*p)) (ha.add hb) (fun x => by
    have h := tangent hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (ef x)) (eG x)
    change p * (2 * f x * G x ^ (p-1)) ≤ (2*f x)^p + (p-1)*G x^p at h
    rw [Real.mul_rpow (by norm_num) (ef x)] at h
    simp only [Pi.add_apply]
    linarith)
  simp only [Pi.add_apply] at ht
  rw [integral_add ha hb,integral_const_mul,integral_const_mul,integral_const_mul] at ht
  rw [heatC,div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < p-1)]
  linarith

def R (p x y : ℝ) := x^p + (p-1)*y^p - p*(x*y^(p-1))

theorem lower {x y : ℝ} (hp : 1 < p) (hp' : p ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p-1) * (x^(p/2) - y^(p/2))^2 ≤ R p x y := by
  have hp0 : 0 < p := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by exact div_nonneg (by linarith) hp0.le : 0 ≤ (2-p)/p)
    (by exact div_nonneg (by linarith) hp0.le : 0 ≤ 2*(p-1)/p)
    (Real.rpow_nonneg hx p) (mul_nonneg (Real.rpow_nonneg hx (p/2)) (Real.rpow_nonneg hy (p/2)))
    (by field_simp; ring)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx,← Real.rpow_mul hx,
    ← Real.rpow_mul hy, show p*((2-p)/p) = 2-p by field_simp,
    show p/2*(2*(p-1)/p) = p-1 by field_simp,← mul_assoc,
    ← Real.rpow_add_of_nonneg hx (by linarith) (by linarith),show 2-p+(p-1)=1 by ring,Real.rpow_one] at h
  have h' := mul_le_mul_of_nonneg_left h hp0.le
  rw [mul_add, ← mul_assoc p ((2-p)/p), mul_div_cancel₀ _ hp0.ne', ← mul_assoc p (2*(p-1)/p), mul_div_cancel₀ _ hp0.ne'] at h'
  have e (z : ℝ) (hz : 0 ≤ z) : (z^(p/2))^2 = z^p := by
    rw [← Real.rpow_mul_natCast hz]; norm_num
  rw [R,sub_sq,e x hx,e y hy]
  linarith

theorem sep {x y δ : ℝ} (hp : 1 < p) (hp' : p ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hδ : 0 < δ) (he : δ*x < x-y) :
    δ^2 * |x-y|^p ≤ 4 * (x^(p/2) - y^(p/2))^2 := by
  have h : 0 ≤ δ*x := mul_nonneg hδ.le hx
  have hx' : 0 < x := by linarith
  have h₁ : y ≤ (1-δ)*x := by linarith
  have hδ' := nonneg_of_mul_nonneg_left (hy.trans h₁) hx'
  have h₂ := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ -δ)
    (by linarith : 0 ≤ p/2) (by linarith)
  rw [← sub_eq_add_neg] at h₂
  have h₃ := (Real.rpow_le_rpow hy h₁ (by linarith : 0 ≤ p/2))
  rw [Real.mul_rpow hδ' hx] at h₃
  have h₄ : δ*x^(p/2) ≤ 2*(x^(p/2)-y^(p/2)) := by
    have hu : (1-δ)^(p/2) ≤ 1 - δ/2 := by nlinarith
    linarith [h₃.trans (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hx (p/2)))]
  rw [abs_of_pos (h.trans_lt he)]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h.trans he.le)
    (sub_le_self x hy) (by linarith : 0 ≤ p)) (sq_nonneg δ)).trans ?_
  have h₅ := pow_le_pow_left₀ (by positivity) h₄ 2
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hx] at h₅
  norm_num at h₅
  exact h₅

def big (δ : ℝ) (f g : Fn d) (x : Point d) :=
  if δ * max (f x) (g x) < |f x - g x| then f x - g x else 0

theorem big_nice (δ : ℝ) (hf : Nice f) (hg : Nice g) : Nice (big δ f g) := by
  obtain ⟨K,hK⟩ := (hf.sub hg).bdd
  have hm := measurableSet_lt ((measurable_const (a:=δ)).mul (hf.meas.max hg.meas))
    (hf.meas.sub hg.meas).norm
  have he : big δ f g = {x | δ * max (f x) (g x) < |f x - g x|}.indicator (f-g) := rfl
  rw [he]
  refine ⟨(hf.sub hg).meas.indicator hm, (hf.sub hg).int.indicator hm, K,fun x => ?_⟩
  rw [← he,big]
  split
  · exact hK x
  · simpa only [abs_zero] using (abs_nonneg _).trans (hK x)

def E (p : ℝ) (f : Fn d) := ∫ x, |f x|^p

theorem Epos (p : ℝ) (f : Fn d) : 0 ≤ E p f := integral_nonneg fun _ => by positivity

theorem Eeq (p : ℝ) (ef : 0 ≤ f) : E p f = ∫ x, f x ^ p := by
  unfold E
  simp_rw [show ∀ x, |f x| = f x from fun x => abs_of_nonneg (ef x)]

theorem big_bound (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    {δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    E p (big δ f (H t f)) ≤ 4 / ((p-1)*δ^2) * (E p f - E p (H t f)) := by
  have hG := hf.heat t
  have eG := Hpos t ef
  have hp0 : 0 < p := by linarith
  have hpt : 0 ≤ p-1 := by linarith
  have ht' : 0 ≤ t/2 := by linarith
  have hcross := cross (t/2) hf ef (hf.heat (t/2)) (Hpos (t/2) ef) hpt (by linarith)
  rw [Hplus hf ht' ht',add_halves] at hcross
  have hmul {z : ℝ} (hz : 0 ≤ z) : z * z^(p-1) = z^p := by
    conv_rhs => rw [← sub_add_cancel p 1,Real.rpow_add_of_nonneg hz hpt zero_le_one,
      Real.rpow_one,mul_comm]
  simp_rw [fun x => hmul (Hpos (t/2) ef x)] at hcross
  have hdec := Hpdec (t/2) (hf.heat (t/2)) (Hpos (t/2) ef) hp.le
  rw [Hplus hf ht' ht',add_halves] at hdec
  have hA := (hf.powNice ef hp.le).int
  have hB := ((hG.powNice eG hp.le).int).const_mul (p-1)
  have hC := (cross_int hf hG eG hpt).const_mul p
  have hR : Integrable (fun x => R p (f x) (H t f x)) := (hA.add hB).sub hC
  have hR' : (∫ x, R p (f x) (H t f x)) ≤ E p f - E p (H t f) := by
    rw [Eeq p ef,Eeq p eG]
    have hAB : Integrable (fun x => f x ^ p + (p-1)*H t f x ^ p) := hA.add hB
    unfold R
    rw [integral_sub hAB hC, integral_add hA hB,integral_const_mul,integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left (hdec.trans hcross) hp0.le]
  have hK : 0 < (p-1)*δ^2 := mul_pos (by linarith) (by positivity)
  refine (integral_mono ((big_nice δ hf hG).intPow hp.le) (hR.const_mul (4/((p-1)*δ^2))) ?_).trans ?_
  · intro x
    have e : 0 ≤ f x := ef x
    have e' : 0 ≤ H t f x := eG x
    have hh := lower hp hp' e e'
    dsimp only [big]
    rw [div_mul_eq_mul_div,le_div_iff₀ hK]
    split
    next ht =>
      have hs : δ^2 * |f x - H t f x|^p ≤ 4 * (f x^(p/2) - H t f x^(p/2))^2 := by
        rcases le_total (H t f x) (f x) with h|h
        · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)] at ht
          exact sep hp hp' e e' hδ ht
        · rw [max_eq_right h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at ht
          rw [abs_sub_comm,sub_sq_comm]
          exact sep hp hp' e' e hδ ht
      linarith [mul_le_mul_of_nonneg_left hs hpt]
    next =>
      rw [abs_zero, Real.zero_rpow hp0.ne',zero_mul]
      exact mul_nonneg (by norm_num) ((mul_nonneg hpt (sq_nonneg _)).trans hh)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hR' (by positivity)

end PilotLean.D.Global
end
