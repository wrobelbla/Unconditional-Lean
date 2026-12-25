module

public import Unconditional.Proofs.HeatMaximal

@[expose] public section

/-! Norms and contractions for finite grids of scales. -/

noncomputable section
namespace PilotLean.D.Global
open PilotLean.Phase
open MeasureTheory Filter Unconditional Unconditional.Reduction Set ProbabilityTheory ColumnCalc
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace Real Topology
variable {d : ℕ} {p t s : ℝ} {μ : Measure (Point d)} [IsProbabilityMeasure μ]
variable {f g : Fn d}

def N (p : ℝ) (f : Fn d) := (eLpNorm f (ENNReal.ofReal p) volume).toReal

theorem Npos (p : ℝ) (f : Fn d) : 0 ≤ N p f := ENNReal.toReal_nonneg

theorem NE (hp : 1 ≤ p) (h : Nice f) : N p f ^ p = E p f := by
  have hp0 : 0 < p := by linarith
  rw [N,(h.mem hp).eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness),
    ENNReal.toReal_ofReal hp0.le,ENNReal.toReal_ofReal (by positivity),← Real.rpow_mul
      (integral_nonneg (fun _ => by positivity)),inv_mul_cancel₀ hp0.ne',Real.rpow_one]
  rfl

theorem Nadd (hp : 1 ≤ p) (hf : Nice f) (hg : Nice g) :
    N p (f+g) ≤ N p f + N p g := by
  rw [N,N,N,← ENNReal.toReal_add (hf.mem hp).eLpNorm_ne_top (hg.mem hp).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(hf.mem hp).eLpNorm_ne_top,(hg.mem hp).eLpNorm_ne_top⟩)
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp))

theorem Nice.smul (c : ℝ) (hf : Nice f) : Nice (c • f) := by
  obtain ⟨A,hA⟩ := hf.bdd
  refine ⟨measurable_const.mul hf.meas,hf.int.const_mul c,|c| * A,fun x => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)

theorem Nsmul {c : ℝ} (hc : 0 ≤ c) (p : ℝ) (f : Fn d) : N p (c • f) = c * N p f := by
  rw [N,N,eLpNorm_const_smul,ENNReal.toReal_mul,← ofReal_norm,ENNReal.toReal_ofReal
    (norm_nonneg _),Real.norm_eq_abs,abs_of_nonneg hc]

theorem Nmono (hp : 1 ≤ p) (hf : Nice f) (hg : Nice g) (e : ∀ x, |f x| ≤ g x) :
    N p f ≤ N p g := ENNReal.toReal_mono (hg.mem hp).eLpNorm_ne_top
      (eLpNorm_mono hf.meas.aestronglyMeasurable (fun x => (e x).trans (le_abs_self _)))

theorem nice_zero : Nice (0 : Fn d) := ⟨measurable_const,integrable_zero _ _ _,0,by simp⟩

theorem Nzero (p : ℝ) : N p (0 : Fn d) = 0 := by simp [N]

theorem heatN (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    (S : Finset ℝ) (hs : ∀ t ∈ S, 0 ≤ t) :
    ∃ G : Fn d, Nice G ∧ 0 ≤ G ∧ (∀ t ∈ S, H t f ≤ G) ∧
      N p G ≤ (heatC p)^(1/p) * N p f := by
  obtain ⟨G,hG,eG,hd,hi⟩ := heat_max hp hp' hf ef S hs
  have hp0 : 0 < p := by linarith
  have hc : 0 < heatC p := div_pos (by positivity) (by linarith)
  refine ⟨G,hG,eG,hd,?_⟩
  apply (Real.rpow_le_rpow_iff (Npos _ _) (mul_nonneg (by positivity) (Npos _ _)) hp0).mp
  rw [Real.mul_rpow (by positivity) (Npos _ _),← Real.rpow_mul hc.le,one_div,
    inv_mul_cancel₀ hp0.ne',Real.rpow_one,NE hp.le hG,NE hp.le hf,Eeq _ ef,Eeq _ eG]
  exact hi

theorem Edec (hp : 1 ≤ p) (hf : Nice f) (ef : 0 ≤ f) (hs : 0 ≤ s) (hst : s ≤ t) :
    E p (H t f) ≤ E p (H s f) := by
  have h := Hpdec (t-s) (hf.heat s) (Hpos s ef) hp
  rw [Hplus hf (sub_nonneg.mpr hst) hs,sub_add_cancel] at h
  rwa [Eeq _ (Hpos t ef),Eeq _ (Hpos s ef)]

def r (k : ℤ) := (2:ℝ)^k
def τ (a : ℝ) (k : ℤ) := a * (r k)^2

theorem rp (k : ℤ) : 0 < r k := by unfold r; positivity
theorem tp (k : ℤ) {a : ℝ} (ha : 0 < a) : 0 < τ a k := mul_pos ha (pow_pos (rp k) _)
theorem tm (k : ℤ) {a b : ℝ} (ha : a ≤ b) : τ a k ≤ τ b k :=
  mul_le_mul_of_nonneg_right ha (sq_nonneg _)

theorem jump {k l : ℤ} (h : k < l) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 4*a) :
    τ b k ≤ τ a l := by
  have hu : r k * 2 ≤ r l := by
    unfold r
    rw [← zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) h
  refine (tm k hb).trans ?_
  unfold τ
  rw [show 4*a*r k^2 = a*(r k*2)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := rp k; positivity) hu _) ha.le

theorem energy_sum (hp : 1 ≤ p) (hf : Nice f) (ef : 0 ≤ f)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 4*a) (I : Finset ℤ)
    (hs : 0 ≤ s) (h : ∀ k ∈ I, s ≤ τ a k) :
    (∑ k ∈ I, (E p (H (τ a k) f) - E p (H (τ b k) f))) ≤ E p (H s f) := by
  induction I using Finset.induction_on_min generalizing s with
  | empty => rw [Finset.sum_empty]; exact Epos _ _
  | insert k I hk ih =>
    rw [Finset.sum_insert (by intro h; exact (hk k h).false)]
    exact (add_le_add le_rfl (ih (tp k (ha.trans_le hab)).le
      (fun l hl => jump (hk l hl) ha hb))).trans (by
        rw [sub_add_cancel]; exact Edec hp hf ef hs (h k (Finset.mem_insert_self _ _)))

def Band (a b : ℝ) (f : Fn d) (k : ℤ) := H (τ a k) f - H (τ b k) f

theorem big_sum (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 4*a) (I : Finset ℤ) :
    (∑ k ∈ I, E p (big δ (H (τ a k) f) (H (τ b k) f))) ≤ 4 / ((p-1)*δ^2) * E p f := by
  have H := energy_sum hp.le hf ef ha hab hb I le_rfl (fun k _ => (tp k ha).le)
  rw [Hzero] at H
  have hpos : 0 < p-1 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 4 / ((p-1)*δ^2)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hu := big_bound hp hp' (hf.heat (τ a k)) (Hpos _ ef) hδ (sub_nonneg.mpr (tm k hab))
  rwa [Hplus hf (sub_nonneg.mpr (tm k hab)) (tp k ha).le,sub_add_cancel] at hu

abbrev Grid (d : ℕ) := ℤ → ℚ → Fn d
variable {I : Finset ℤ} {T : Finset ℚ} {F G : Grid d} {A B : ℝ}
def Major (p : ℝ) (I : Finset ℤ) (T : Finset ℚ) (F : Grid d) (A : ℝ) : Prop :=
  ∃ g : Fn d, Nice g ∧ 0 ≤ g ∧ N p g ≤ A ∧ ∀ k ∈ I, ∀ t ∈ T, ∀ x, |F k t x| ≤ g x

theorem Major.weaken (h : Major p I T F A) (e : A ≤ B) : Major p I T F B := by
  obtain ⟨g,hg,eg,hn,hd⟩ := h
  exact ⟨g,hg,eg,hn.trans e,hd⟩

theorem Major.add (hp : 1 ≤ p) (h : Major p I T F A) (h' : Major p I T G B) :
    Major p I T (F+G) (A+B) := by
  obtain ⟨g,hg,eg,hn,hd⟩ := h
  obtain ⟨f,hf,ef,hm,he⟩ := h'
  exact ⟨g+f,hg.add hf,add_nonneg eg ef,(Nadd hp hg hf).trans (add_le_add hn hm),
    fun k hk t ht x => (abs_add_le _ _).trans (add_le_add (hd k hk t ht x) (he k hk t ht x))⟩

theorem Major.sub (hp : 1 ≤ p) (h : Major p I T F A) (h' : Major p I T G B) :
    Major p I T (F-G) (A+B) := by
  obtain ⟨g,hg,eg,hn,hd⟩ := h
  obtain ⟨f,hf,ef,hm,he⟩ := h'
  exact ⟨g+f,hg.add hf,add_nonneg eg ef,(Nadd hp hg hf).trans (add_le_add hn hm),
    fun k hk t ht x => (abs_sub _ _).trans (add_le_add (hd k hk t ht x) (he k hk t ht x))⟩

theorem union_N {ι : Type} [DecidableEq ι] (hp : 1 ≤ p) (J : Finset ι) (G : ι → Fn d)
    (hg : ∀ i ∈ J, Nice (G i)) :
    ∃ v : Fn d, Nice v ∧ 0 ≤ v ∧ (∀ i ∈ J, ∀ x, |G i x| ≤ v x) ∧
        E p v ≤ ∑ i ∈ J, E p (G i) ∧
        (∀ x y, 0 ≤ y → (∀ i ∈ J, |G i x| ≤ y) → v x ≤ y) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨0,nice_zero,le_rfl,by simp,by simp [E,Real.zero_rpow (by linarith : p ≠ 0)],
      fun _ _ h _ => h⟩
  | @insert i J hi ih =>
    obtain ⟨v,hv,ev,hd,he,hmin⟩ := ih (fun j hj => hg _ (Finset.mem_insert_of_mem hj))
    have hg' := hg i (Finset.mem_insert_self _ _)
    let w := fun x => max |G i x| (v x)
    have hw : Nice w := hg'.abs.maxi hv
    have ew : 0 ≤ w := fun x => le_max_of_le_right (ev x)
    refine ⟨w,hw,ew,?_,?_,fun x y hy ht => max_le (ht i (Finset.mem_insert_self _ _))
      (hmin x y hy (fun j hj => ht _ (Finset.mem_insert_of_mem hj)))⟩
    · intro j hj x
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact le_max_left _ _
      · exact le_max_of_le_right (hd j hj x)
    · rw [Finset.sum_insert hi]
      refine le_trans ?_ (add_le_add (le_refl (E p (G i))) he)
      unfold E
      rw [← integral_add (hg'.intPow hp) (hv.intPow hp)]
      apply integral_mono (hw.intPow hp) ((hg'.intPow hp).add (hv.intPow hp))
      intro x
      dsimp only [w]
      rcases le_total |G i x| (v x) with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
      · rw [max_eq_left h,abs_abs]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p)

theorem major_sum (hp : 1 ≤ p) (ha : 0 ≤ A) (D : ℤ → ℝ)
    (h : ∀ k ∈ I, ∃ g : Fn d, Nice g ∧ N p g ≤ D k ∧ ∀ t ∈ T, ∀ x, |F k t x| ≤ g x)
    (e : ∑ k ∈ I, (D k)^p ≤ A^p) : Major p I T F A := by
  classical
  have H (k) : ∃ g : Fn d, Nice g ∧ (k ∈ I → N p g ≤ D k ∧ ∀ t ∈ T, ∀ x, |F k t x| ≤ g x) := by
    by_cases hk : k ∈ I
    · obtain ⟨g,hg,hn,hd⟩ := h k hk
      exact ⟨g,hg,fun _ => ⟨hn,hd⟩⟩
    exact ⟨0,nice_zero,fun h => (hk h).elim⟩
  choose g hg hk using H
  obtain ⟨v,hv,ev,hd,he,_⟩ := union_N hp I g (fun i _ => hg i)
  refine ⟨v,hv,ev,?_,fun k h t ht x => ((hk k h).2 t ht x).trans
    ((le_abs_self _).trans (hd k h x))⟩
  apply (Real.rpow_le_rpow_iff (Npos _ _) ha (by linarith : 0 < p)).mp
  rw [NE hp hv]
  refine he.trans ((Finset.sum_le_sum ?_).trans e)
  intro k h
  rw [← NE hp (hg k)]
  exact Real.rpow_le_rpow (Npos _ _) (hk k h).1 (by linarith)

theorem Major.to_best (hp : 1 ≤ p) (hf : ∀ k ∈ I, ∀ t ∈ T, Nice (F k t)) :
    ∃ A : ℝ, 0 ≤ A ∧ Major p I T F A ∧ ∀ B, Major p I T F B → A ≤ B := by
  obtain ⟨v,hv,ev,hd,_,hmin⟩ := union_N hp (I ×ˢ T) (fun kt => F kt.1 kt.2)
    (fun kt hk => hf _ (Finset.mem_product.mp hk).1 _ (Finset.mem_product.mp hk).2)
  refine ⟨N p v,Npos _ _,⟨v,hv,ev,le_rfl,fun k hk t ht => hd (k,t)
    (Finset.mem_product.mpr ⟨hk,ht⟩)⟩,?_⟩
  rintro B ⟨g,hg,eg,hn,h⟩
  refine (Nmono hp hv hg ?_).trans hn
  intro x
  rw [abs_of_nonneg (ev x)]
  exact hmin x _ (eg x) (fun kt hk => h _ (Finset.mem_product.mp hk).1 _ (Finset.mem_product.mp hk).2 x)

theorem av_eq (f : Fn d) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (t : ℝ) :
    avg μ (fun x => (f x : ℂ)) t = fun x => (av μ t f x : ℂ) := by
  funext x
  rw [avg,av,integral_complex_ofReal]

def Av (μ : Measure (Point d)) (t : ℝ) : Act d := fun f => avg μ f t
def P (s : ℝ) : Act d := Av (scoreMeasure d 1) (Real.sqrt s)
def cutter (l : Bool) (s : ℝ) : Act d := if l then P s else id - P s
def Z (μ : Measure (Point d)) (l : Bool) (s t : ℝ) : Act d :=
  fun f => Av μ t (cutter l s f) - P 1 (cutter l s f)

def RepOp (p : ℝ) (U : ColumnCalc.End d p) (L : Act d) : Prop :=
  ∀ (f : X d p) (g : Point d → ℂ), ⇑f =ᵐ[volume] g → ⇑(U f) =ᵐ[volume] L g

def HasOp (p : ℝ) (L : Act d) := ∃ U : ColumnCalc.End d p, RepOp p U L

theorem has_av (hp : 1 < p) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (t : ℝ) :
    HasOp p (Av μ t) := by
  obtain ⟨U,hU⟩ := weighted_young hp μ (fun y => t • y) (fun _ => 1)
    (by fun_prop) (integrable_const _)
  refine ⟨U, fun f g hfg => ?_⟩
  simpa only [one_mul,Av,avg] using! hU f g hfg

theorem HasOp.minus {L M : Act d} (h : HasOp p L) (k : HasOp p M) : HasOp p (L-M) := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := k
  exact ⟨U-V,fun f g e => (Lp.coeFn_sub _ _).trans ((hU f g e).sub (hV f g e))⟩

set_option maxHeartbeats 600000 in
theorem has_Z (hp : 1 < p) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (l : Bool) (s t : ℝ) :
    HasOp p (Z μ l s t) := by
  have hh (u) : HasOp p (P (d:=d) u) := has_av hp _ _
  have hid : HasOp p (id : Act d) := ⟨ContinuousLinearMap.id ℂ _,fun _ _ h => h⟩
  have hcut : HasOp p (cutter (d:=d) l s) := by
    unfold cutter
    split
    · exact hh s
    · exact hid.minus (hh s)
  obtain ⟨U,hU⟩ := hcut
  obtain ⟨V,hV⟩ := (has_av hp μ t).minus (hh 1)
  exact ⟨V.comp U,fun f g e => hV (U f) _ (hU f g e)⟩

theorem av_contr (hp : 1 < p) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (t : ℝ)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (Av μ t f) (ENNReal.ofReal p) volume ∧
    eLpNorm (Av μ t f) (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hF,hFe⟩ := random_translation (μ:=μ) hp0 hf (u:=fun y => t • y) (by fun_prop)
  have hm : AEStronglyMeasurable (Av μ t f) volume := hF.aestronglyMeasurable.integral_prod_right'
  suffices hn : eLpNorm (Av μ t f) (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume from
    ⟨hn.trans_lt hf.eLpNorm_lt_top,hn⟩
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [norm_pow_eq hp0 hm,← hFe,norm_pow_slices hp0 hF.aestronglyMeasurable]
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow _ hp0.le
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_eNorm_le_eLpNorm_one).trans (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.one_le_ofReal.mpr hp.le)))

theorem cut_contr (hp : 1 < p) (l : Bool) (s : ℝ)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (cutter l s f) (ENNReal.ofReal p) volume ∧
    eLpNorm (cutter l s f) (ENNReal.ofReal p) volume ≤ 2 * eLpNorm f (ENNReal.ofReal p) volume := by
  have h : MemLp (P s f) (ENNReal.ofReal p) volume ∧
      eLpNorm (P s f) (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume :=
    av_contr hp _ _ hf
  unfold cutter
  rw [two_mul]
  split
  · exact ⟨h.1,h.2.trans (le_add_self)⟩
  · exact ⟨hf.sub h.1,(eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp.le)).trans
      (add_le_add le_rfl h.2)⟩

end PilotLean.D.Global
end
