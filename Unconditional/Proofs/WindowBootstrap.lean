module

public import Unconditional.Proofs.DyadicWindows

@[expose] public section

/-! Bootstrap the finite-grid bound and choose a summable scale. -/

noncomputable section
namespace PilotLean.D.Global
open PilotLean.Phase
open MeasureTheory Filter Unconditional Unconditional.Reduction Set ProbabilityTheory ColumnCalc
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace Real Topology
variable {d : ℕ} {p t s : ℝ} {μ : Measure (Point d)} [IsProbabilityMeasure μ]
variable {f g : Fn d}
variable {I : Finset ℤ} {T : Finset ℚ} {F G : Grid d} {A B : ℝ} {l : Bool} {u : ℝ}

variable {M δ a b ρ : ℝ}

def mainGrid (μ : Measure (Point d)) (f : Fn d) : Grid d :=
  fun k t => av μ (r k * (t:ℝ)) f
def Good (p : ℝ) (I : Finset ℤ) (T : Finset ℚ) (μ : Measure (Point d)) (M : ℝ) : Prop :=
  ∀ f : Fn d, Nice f → 0 ≤ f → Major p I T (mainGrid μ f) (M * N p f)

theorem sub_av (μ : Measure (Point d)) [IsProbabilityMeasure μ] (t : ℝ)
    (hf : Nice f) (hg : Nice g) :
    av μ t (f-g) = av μ t f - av μ t g := by
  funext x
  exact integral_sub (hf.slice μ t x) (hg.slice μ t x)

theorem sub_H (t : ℝ) (hf : Nice f) (hg : Nice g) :
    H t (f-g) = H t f - H t g := sub_av _ _ hf hg

theorem sub_V (μ : Measure (Point d)) [IsProbabilityMeasure μ] (k : ℤ) (t : ℚ)
    (hf : Nice f) (hg : Nice g) :
    V μ k t (f-g) = V μ k t f - V μ k t g := by
  rw [V,V,V,sub_av _ _ hf hg,sub_H _ hf hg,sub_sub_sub_comm]

theorem sub_W (μ : Measure (Point d)) [IsProbabilityMeasure μ] (l : Bool)
    (s : ℝ) (k : ℤ) (t : ℚ) (hf : Nice f) (hg : Nice g) :
    W μ l s k t (f-g) = W μ l s k t f - W μ l s k t g := by
  have he : U l (τ s k) (f-g) = U l (τ s k) f - U l (τ s k) g := by
    unfold U
    split
    · exact sub_H _ hf hg
    · rw [sub_H _ hf hg,sub_sub_sub_comm]
  rw [W,W,W,he,sub_V _ _ _ (hf.U' _ _) (hg.U' _ _)]

theorem av_dom (μ : Measure (Point d)) [IsProbabilityMeasure μ] (t : ℝ)
    (hf : Nice f) (hg : Nice g) (h : ∀ x, |f x| ≤ δ * g x) (x : Point d) :
    |av μ t f x| ≤ δ * av μ t g x := by
  unfold av
  rw [← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hf.slice μ t x).norm ((hg.slice μ t x).const_mul _) fun _ => h _)

def J (p : ℝ) := (heatC p)^(1/p)
theorem Jpos (hp : 1 < p) : 0 < J p := by
  have h : 0 < p-1 := by linarith
  unfold J heatC
  positivity

theorem heatG (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    (I : Finset ℤ) (a : ℝ) (ha : 0 < a) :
    ∃ G : Fn d, Nice G ∧ 0 ≤ G ∧ (∀ k ∈ I, H (τ a k) f ≤ G) ∧ N p G ≤ J p * N p f := by
  obtain ⟨G,hG,eG,hd,hn⟩ := heatN hp hp' hf ef (I.image (τ a)) (by
    intro x h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact (tp k ha).le)
  exact ⟨G,hG,eG,fun k hk => hd _ (Finset.mem_image.mpr ⟨k,hk,rfl⟩),hn⟩

theorem small_uniform (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    (hδ : 0 < δ) (hg : Good p I T μ M) (hM : 0 ≤ M) (hs : 0 < s) (l : Bool)
    (v : ℤ → Fn d) (hv : ∀ k, Nice (v k))
    (hd : ∀ k ∈ I, ∀ x, |v k x| ≤ δ*f x) :
    Major p I T (fun k t => W μ l s k t (v k)) (δ * ((M+J p) * ((1+J p)*N p f))) := by
  obtain ⟨g,hg',eg,hg1,hg2⟩ := heatG hp hp' hf ef I s hs
  have hfg := hf.add hg'
  have efg := add_nonneg ef eg
  obtain ⟨w,hw,ew,hw1,hw2⟩ := heatG hp hp' hfg efg I 1 zero_lt_one
  obtain ⟨z,hz,ez,hz1,hz2⟩ := hg (f+g) hfg efg
  refine ⟨δ • (z+w),(hz.add hw).smul δ,fun x => mul_nonneg hδ.le (add_nonneg (ez x) (ew x)),?_,?_⟩
  · rw [Nsmul hδ.le]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    refine ((Nadd hp.le hz hw).trans (add_le_add hz1 hw2)).trans ?_
    rw [← add_mul,add_mul (1:ℝ),one_mul]
    exact mul_le_mul_of_nonneg_left ((Nadd hp.le hf hg').trans (add_le_add le_rfl hg2))
      (add_nonneg hM (Jpos hp).le)
  intro k hk t ht x
  have he (y) : |H (τ s k) (v k) y| ≤ δ * g y :=
    (av_dom _ _ (hv k) hf (hd k hk) y).trans
      (mul_le_mul_of_nonneg_left (hg1 k hk y) hδ.le)
  have he' (y) : |U l (τ s k) (v k) y| ≤ δ * (f+g) y := by
    rw [Pi.add_apply, mul_add,U]
    split
    · exact (he y).trans (le_add_of_nonneg_left (mul_nonneg hδ.le (ef y)))
    · exact (abs_sub _ _).trans (add_le_add (hd k hk y) (he y))
  have hu := (hv k).U' l (τ s k)
  have hz' := (le_abs_self _).trans (hz2 k hk t ht x)
  change |av μ (r k * (t:ℝ)) (U l (τ s k) (v k)) x - H (τ 1 k) (U l (τ s k) (v k)) x| ≤
    δ*(z x + w x)
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add
    ((av_dom _ _ hu hfg he' x).trans (mul_le_mul_of_nonneg_left hz' hδ.le))
    ((av_dom _ _ hu hfg he' x).trans (mul_le_mul_of_nonneg_left (hw1 k hk x) hδ.le)))

theorem part (hp : 1 < p) (h : Win (Z μ l s) p A) (ha : 0 ≤ A) (ht : InWin T)
    (v : ℤ → Fn d) (hv : ∀ k, Nice (v k)) (hB : 0 ≤ B)
    (hb : ∑ k ∈ I, E p (v k) ≤ B^p) :
    Major p I T (fun k t => W μ l s k t (v k)) (A*B) := by
  refine major_sum hp.le (mul_nonneg ha hB) (fun k => A*N p (v k))
    (fun k _ => scale_win hp h ha ht k (hv k)) ?_
  rw [Real.mul_rpow ha hB]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A^p))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Real.mul_rpow ha (Npos _ _),NE hp.le (hv k)]

def costB (p ε : ℝ) := (4 / ((p-1)*ε^2))^(1/p)
theorem big_cost {ε z : ℝ} (hp : 1 < p) (hε : 0 < ε) (hz : 0 < z) (hz' : z ≤ 1) :
    4 / ((p-1)*(ε*z)^2) ≤ (costB p ε / z^2)^p := by
  have hh : 0 < p-1 := by linarith
  have h₀ : 0 < p := by linarith
  rw [costB,Real.div_rpow (by positivity) (sq_nonneg _),one_div,Real.rpow_inv_rpow (by positivity) h₀.ne',
    mul_pow ε,← mul_assoc,← div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_self_of_le_one (sq_nonneg z) (by nlinarith) hp.le)

def coeffB (p ε B M : ℝ) :=
  B * costB p ε + ε * ((M+J p) * ((1+J p) * (2*J p)))

theorem block {ε z : ℝ} (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    (hε : 0 < ε) (hg : Good p I T μ M) (hM : 0 ≤ M) (hs : 0 < s) (ht : InWin T)
    (hb : 0 < B) (hz : 0 < z) (hz' : z ≤ 1) (h : Win (Z μ l s) p (B*z^3))
    (ha : 0 < a) (hab : a ≤ b) (hab' : b ≤ 4*a) :
    Major p I T (fun k t => W μ l s k t (Band a b f k)) (coeffB p ε B M * z * N p f) := by
  let v (k : ℤ) := big (ε*z) (H (τ a k) f) (H (τ b k) f)
  have hv (k) : Nice (v k) := big_nice _ (hf.heat _) (hf.heat _)
  have hc : 0 < costB p ε := by
    have : 0 < p-1 := by linarith
    unfold costB
    positivity
  have hb' : ∑ k ∈ I, E p (v k) ≤ ((costB p ε / z^2) * N p f)^p := by
    rw [Real.mul_rpow (by positivity) (Npos _ _),NE hp.le hf]
    exact (big_sum hp hp' hf ef (mul_pos hε hz) ha hab hab' I).trans
      (mul_le_mul_of_nonneg_right (big_cost hp hε hz hz') (Epos _ _))
  have hl := part hp h (by positivity) ht v hv (mul_nonneg (by positivity) (Npos _ _)) hb'
  obtain ⟨x,hx,ex,hdx,hnx⟩ := heatG hp hp' hf ef I a ha
  obtain ⟨y,hy,ey,hdy,hny⟩ := heatG hp hp' hf ef I b (ha.trans_le hab)
  let w := fun k => Band a b f k - v k
  have hu (k) : Nice (Band a b f k) := (hf.heat _).sub (hf.heat _)
  have hw (k) : Nice (w k) := (hu k).sub (hv k)
  have hw' (k) (hk : k ∈ I) (i) : |w k i| ≤ ε*z*(x+y) i := by
    simp only [w,v,Band,Pi.sub_apply,big,Pi.add_apply]
    split
    · rw [sub_self,abs_zero]; exact mul_nonneg (by positivity) (add_nonneg (ex i) (ey i))
    next he =>
      rw [sub_zero]
      exact (le_of_not_gt he).trans (mul_le_mul_of_nonneg_left
        (max_le ((hdx k hk i).trans (le_add_of_nonneg_right (ey i)))
          ((hdy k hk i).trans (le_add_of_nonneg_left (ex i)))) (by positivity))
  have hw'' := small_uniform hp hp' (hx.add hy) (add_nonneg ex ey)
    (mul_pos hε hz) hg hM hs l w hw hw'
  have he : (fun k t => W μ l s k t (v k)) + (fun k t => W μ l s k t (w k)) =
      (fun k t => W μ l s k t (Band a b f k)) := by
    funext k t
    dsimp only [Pi.add_apply,w]
    rw [sub_W _ _ _ _ _ (hu k) (hv k),add_sub_cancel]
  have H := Major.add hp.le hl hw''
  rw [he] at H
  refine H.weaken ?_
  have hJ := Jpos hp
  have hxy : N p (x+y) ≤ 2 * J p * N p f :=
    (Nadd hp.le hx hy).trans ((add_le_add hnx hny).trans_eq (by ring))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 1+J p))
      (by positivity : 0 ≤ M+J p)) (by positivity : 0 ≤ ε*z))).trans_eq ?_
  unfold coeffB
  field_simp

def scale (n : ℕ) (l : Bool) := if l then (2:ℝ)^n else ((2:ℝ)^n)⁻¹
def BlockGrid (μ : Measure (Point d)) (f : Fn d) (l : Bool) (s a b : ℝ) : Grid d :=
  fun k t => W μ l s k t (Band a b f k)
def Y (μ : Measure (Point d)) (f : Fn d) (s : ℝ) : Grid d :=
  fun k t => V μ k t (H (τ s k) f)
def Y₀ (μ : Measure (Point d)) (f : Fn d) : Grid d := fun k t => V μ k t f

theorem collapse (hf : Nice f)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (k : ℤ) :
    H (τ s k) (H (τ a k) f) = H (τ (s+a) k) f := by
  rw [Hplus hf (s:=τ s k) (t:=τ a k) (mul_nonneg hs (sq_nonneg _)) (mul_nonneg ha (sq_nonneg _)),τ,τ,τ,add_mul]

theorem low_block (hf : Nice f) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    BlockGrid μ f true s a b = Y μ f (s+a) - Y μ f (s+b) := by
  funext k t
  change V μ k t (H (τ s k) (H (τ a k) f - H (τ b k) f)) = _
  rw [sub_H _ (hf.heat _) (hf.heat _),collapse hf hs ha,collapse hf hs hb,
    sub_V _ _ _ (hf.heat _) (hf.heat _)]
  rfl

theorem high_block (hf : Nice f) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    BlockGrid μ f false s a b =
    (Y μ f a - Y μ f b) - (Y μ f (s+a) - Y μ f (s+b)) := by
  funext k t
  change V μ k t ((H (τ a k) f - H (τ b k) f) - H (τ s k) (H (τ a k) f - H (τ b k) f)) = _
  rw [sub_H _ (hf.heat _) (hf.heat _),collapse hf hs ha,collapse hf hs hb,
    sub_V _ _ _ ((hf.heat _).sub (hf.heat _)) ((hf.heat _).sub (hf.heat _)),
    sub_V _ _ _ (hf.heat _) (hf.heat _),sub_V _ _ _ (hf.heat _) (hf.heat _)]
  rfl

def Ztail (μ : Measure (Point d)) (f : Fn d) (s : ℝ) :=
  (Y₀ μ f - Y μ f s) - (Y μ f s - Y μ f (2*s))

theorem stepZ (hp : 1 ≤ p) (hf : Nice f) (hs : 0 < s)
    (h : ∀ a b, 0 < a → a ≤ b → b ≤ 4*a → Major p I T (BlockGrid μ f false s a b) A) :
    Major p I T (Ztail μ f (2*s) - Ztail μ f s) (3*A) := by
  have h₁ := h s (2*s) hs (by linarith) (by linarith)
  have h₂ := h (2*s) (3*s) (by linarith) (by linarith) (by linarith)
  rw [high_block hf μ hs.le hs.le (by linarith),← two_mul,
    show s+2*s=3*s by ring] at h₁
  rw [high_block hf μ hs.le (by linarith) (by linarith),show s+2*s=3*s by ring,
    show s+3*s=2*(2*s) by ring] at h₂
  have H := Major.add hp (Major.add hp h₁ h₁) h₂
  unfold Ztail
  convert H using 1
  · abel
  · ring

theorem stepY (hf : Nice f) (hs : 0 < s)
    (h : ∀ a b, 0 < a → a ≤ b → b ≤ 4*a → Major p I T (BlockGrid μ f true s a b) A) :
    Major p I T (Y μ f (2*s) - Y μ f (2*(2*s))) A := by
  have h₁ := h s (3*s) hs (by linarith) (by linarith)
  rw [low_block hf μ hs.le hs.le (by linarith),← two_mul,show s+3*s=2*(2*s) by ring] at h₁
  exact h₁

theorem telescope (hp : 1 ≤ p) (hf : Nice f) (hA : 0 ≤ A) (hr : 0 < ρ) (hr' : ρ < 1)
    (h : ∀ (n : ℕ) (l : Bool) a b, 0 < a → a ≤ b → b ≤ 4*a →
      Major p I T (BlockGrid μ f l (scale n l) a b) (A * ρ^n)) (n : ℕ) :
    Major p I T ((Y₀ μ f - Ztail μ f (scale n false)) - Y μ f (2*scale n true))
      (4*A+4*A*(∑ i ∈ Finset.range n, ρ^i)) := by
  have hh (n : ℕ) := stepZ hp hf (by unfold scale; simp : 0 < scale n false) (h n false)
  have hl (n : ℕ) := stepY hf (by unfold scale; simp : 0 < scale n true) (h n true)
  induction n with
  | zero =>
    have H := Major.add hp (hh 0) (hl 0)
    simp only [scale,Bool.false_eq_true,ite_false,ite_true,pow_zero,inv_one,mul_one] at H ⊢
    convert H using 1
    · unfold Ztail
      abel
    · simp; ring
  | succ n ih =>
    have e₁ : 2*scale (n+1) false = scale n false := by
      simp only [scale,Bool.false_eq_true,ite_false,pow_succ]; field_simp
    have e₂ : scale (n+1) true = 2*scale n true := by simp [scale,pow_succ,mul_comm]
    have H := Major.add hp (Major.add hp ih (hh (n+1))) (hl n)
    rw [e₁] at H
    rw [e₂]
    have hh' := H.weaken (B:=4*A+4*A*(∑ i ∈ Finset.range (n+1), ρ^i)) (by
      rw [Finset.sum_range_succ,pow_succ]
      nlinarith [mul_nonneg (by positivity : 0 ≤ A * ρ^n) (sub_nonneg.mpr hr'.le)])
    convert hh' using 1
    abel

def tailCost (p : ℝ) (I : Finset ℤ) (f : Fn d) :=
  ((I.card : ℝ) * E p f) ^ (1/p)

theorem part_tail (hp : 1 < p) (h : Win (Z μ l s) p A) (ha : 0 ≤ A) (ht : InWin T)
    (hf : Nice f) (ef : 0 ≤ f) (ha' : 0 < a) :
    Major p I T (fun k t => W μ l s k t (H (τ a k) f)) (A*tailCost p I f) := by
  have he := Epos p f
  refine part hp h ha ht _ (fun k => hf.heat _) (by unfold tailCost; positivity) ?_
  rw [tailCost,one_div,Real.rpow_inv_rpow (by positivity) (by linarith : p ≠ 0)]
  refine (Finset.sum_le_sum (s:=I) (g:=fun _ => E p f) ?_).trans_eq (by simp)
  intro k _
  have hh := Edec hp.le hf ef le_rfl (tp k ha').le
  rwa [Hzero] at hh

theorem tails (hp : 1 < p) (ht : InWin T) (hf : Nice f) (ef : 0 ≤ f) (ha : 0 ≤ A)
    (hs : 0 < s) (hb : 0 < b) (h₁ : Win (Z μ true s) p A) (h₂ : Win (Z μ false b) p A) :
    Major p I T (Ztail μ f b + Y μ f (2*s)) (3*A*tailCost p I f) := by
  have he := Epos p f
  have hy := part_tail (I:=I) hp h₁ ha ht hf ef hs
  have hz := part_tail (I:=I) hp h₂ ha ht hf ef hb
  have hx : Major p I T (fun k t => W μ false b k t f) (A*tailCost p I f) := by
    refine part hp h₂ ha ht (fun _ => f) (fun _ => hf) (by unfold tailCost; positivity) ?_
    rw [tailCost,one_div,Real.rpow_inv_rpow (by positivity) (by linarith : p ≠ 0)]
    simp
  have H := Major.add hp.le (Major.sub hp.le hx hz) hy
  convert H using 1
  · funext k t
    simp only [Ztail,Y₀,Y,W,U,Bool.false_eq_true,ite_true,ite_false,Pi.add_apply,Pi.sub_apply,
      sub_V μ k t hf (hf.heat _),collapse hf hs.le hs.le,collapse hf hb.le hb.le,← two_mul,
      sub_V μ k t (hf.heat _) (hf.heat _)]
  · ring

def GeoWin (μ : Measure (Point d)) (p B ρ : ℝ) :=
  ∀ (n : ℕ) (l : Bool), Win (Z μ l (scale n l)) p (B*(ρ^n)^3)

def weightSum (ρ : ℝ) := 4 + 4*(1-ρ)⁻¹

theorem limit_major (hp : 1 < p) (hp' : p ≤ 2) (hf : Nice f) (ef : 0 ≤ f)
    (ht : InWin T) (hB : 0 < B) (hr : 0 < ρ) (hr' : ρ < 1)
    (hg : Good p I T μ M) (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) (hw : GeoWin μ p B ρ) :
    Major p I T (Y₀ μ f) (weightSum ρ * coeffB p ε B M * N p f) := by
  let A := coeffB p ε B M * N p f
  have hp0 : 0 < p-1 := by linarith
  have hJ := Jpos hp
  have hA : 0 ≤ A := by
    have := Npos p f
    unfold A coeffB costB
    positivity
  have hs (n : ℕ) (l : Bool) : 0 < scale n l := by unfold scale; split <;> positivity
  have hb (n : ℕ) (l : Bool) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 4*a) :
      Major p I T (BlockGrid μ f l (scale n l) a b) (A * ρ^n) := by
    unfold A
    rw [mul_right_comm]
    exact block hp hp' hf ef hε hg hM (hs n l) ht hB (pow_pos hr _) (pow_le_one₀ hr.le hr'.le)
      (hw n l) ha hab hb
  obtain ⟨K,_,hk,hmin⟩ := Major.to_best (I:=I) (T:=T) (F:=Y₀ μ f) hp.le (fun k _ t _ => hf.V' μ k t)
  have he (n : ℕ) : K ≤ weightSum ρ * A + 3*(B*(ρ^n)^3)*tailCost p I f := by
    have hm := telescope hp.le hf hA hr hr' hb n
    have ht' := tails (I:=I) hp ht hf ef (by positivity) (hs n true) (hs n false)
      (hw n true) (hw n false)
    have h := Major.add hp.le hm ht'
    rw [sub_sub,sub_add_cancel] at h
    refine (hmin _ h).trans (add_le_add ?_ le_rfl)
    rw [weightSum,add_mul,mul_right_comm (4:ℝ) (1-ρ)⁻¹]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [geom_sum_eq hr'.ne,← neg_div_neg_eq,neg_sub,neg_sub,← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr.le _)) (by linarith)
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
  have hu : Tendsto (fun n : ℕ => weightSum ρ * A + 3*(B*(ρ^n)^3)*tailCost p I f) atTop
      (𝓝 (weightSum ρ*A)) := by
    simpa using (tendsto_const_nhds (x:=weightSum ρ*A)).add
      (((tendsto_const_nhds (x:=(3:ℝ))).mul ((tendsto_const_nhds (x:=B)).mul
      (hv.pow 3))).mul (tendsto_const_nhds (x:=tailCost p I f)))
  rw [mul_assoc]
  exact hk.weaken (le_of_tendsto_of_tendsto tendsto_const_nhds hu (Eventually.of_forall he))

theorem improve (hp : 1 < p) (hp' : p ≤ 2) (ht : InWin T) (hB : 0 < B)
    (hr : 0 < ρ) (hr' : ρ < 1) (hg : Good p I T μ M) (hM : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hw : GeoWin μ p B ρ) :
    Good p I T μ (weightSum ρ * coeffB p ε B M + J p) := by
  intro f hf ef
  have hu := limit_major hp hp' hf ef ht hB hr hr' hg hM hε hw
  obtain ⟨v,hv,ev,hd,hn⟩ := heatG hp hp' hf ef I 1 zero_lt_one
  have hh : Major p I T (fun k _ => H (τ 1 k) f) (J p * N p f) := by
    refine ⟨v,hv,ev,hn,fun k hk _ _ x => ?_⟩
    rw [abs_of_nonneg (Hpos _ ef x)]
    exact hd k hk x
  rw [add_mul]
  convert Major.add hp.le hu hh using 1
  funext k t
  exact (sub_add_cancel _ _).symm

theorem Eav (hp : 1 ≤ p) (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    (hf : Nice f) (ef : 0 ≤ f) (t : ℝ) : E p (av μ t f) ≤ E p f := by
  let g := fun x => f x ^ p
  have hg : Nice g := hf.powNice ef hp
  have he : 0 ≤ av μ t f := fun x => integral_nonneg fun y => ef (x - t • y)
  rw [Eeq _ he,Eeq _ ef]
  have hi : (∫ x, av μ t g x) = ∫ x, g x := by
    unfold av
    rw [integral_integral_swap (f:=fun x y => g (x - t • y)) (hg.prod μ t)]
    simp_rw [integral_sub_right_eq_self]
    simp
  refine (integral_mono ((hf.av μ t).powNice he hp).int (hg.av μ t).int ?_).trans_eq hi
  intro x
  exact (convexOn_rpow hp).map_integral_le (f:=fun y => f (x - t • y)) (μ:=μ)
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn isClosed_Ici
      (ae_of_all _ fun _ => ef _) (hf.slice _ _ x) (hg.slice _ _ x)

set_option maxHeartbeats 600000 in
theorem rough (hp : 1 < p) (μ : Measure (Point d)) [IsProbabilityMeasure μ] (I : Finset ℤ)
    (T : Finset ℚ) : ∃ M : ℝ, 0 ≤ M ∧ Good p I T μ M := by
  let S := I ×ˢ T
  refine ⟨(S.card:ℝ)^(1/p), by positivity, ?_⟩
  intro f hf ef
  obtain ⟨v,hv,ev,hd,he,_⟩ := union_N hp.le S (fun kt => mainGrid μ f kt.1 kt.2)
    (fun _ _ => hf.av μ _)
  refine ⟨v,hv,ev,?_,fun k hk t ht => hd (k,t) (Finset.mem_product.mpr ⟨hk,ht⟩)⟩
  have hp0 : 0 < p := by linarith
  apply (Real.rpow_le_rpow_iff (Npos _ _) (mul_nonneg (by positivity) (Npos _ _)) hp0).mp
  rw [NE hp.le hv, Real.mul_rpow (by positivity) (Npos _ _), NE hp.le hf,
    one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']
  refine he.trans ((Finset.sum_le_sum (g:=fun _ => E p f) (fun kt _ => Eav hp.le μ hf ef (r kt.1 * (kt.2:ℝ)))).trans_eq ?_)
  simp

omit [IsProbabilityMeasure μ] in
theorem Good.mono (hg : Good p I T μ M) (h : M ≤ B) : Good p I T μ B :=
  fun f hf ef => (hg f hf ef).weaken (mul_le_mul_of_nonneg_right h (Npos _ _))

theorem bootstrap (hp : 1 < p) (hp' : p ≤ 2) (hB : 0 < B) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (μ : Measure (Point d)), IsProbabilityMeasure μ →
      GeoWin μ p B ρ → ∀ (I : Finset ℤ) (T : Finset ℚ), InWin T → Good p I T μ C := by
  have hJ := Jpos hp
  have hW : 0 < weightSum ρ := by
    have h : 0 < 1-ρ := by linarith
    unfold weightSum
    positivity
  let ε := (2 * weightSum ρ * ((1+J p) * (2*J p)))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hcost : 0 < costB p ε := by
    have h : 0 < p-1 := by linarith
    unfold costB
    positivity
  let C := weightSum ρ * (B * costB p ε) + J p/2 + J p
  have hc : 0 < C := by unfold C; positivity
  have eq (M : ℝ) : weightSum ρ * coeffB p ε B M + J p = C + M/2 := by
    unfold C coeffB ε
    field_simp
    ring
  refine ⟨2*C+1,by positivity,?_⟩
  intro d μ hμ hw I T ht
  obtain ⟨M,hM,hg⟩ := rough hp μ I T
  have hstep (n : ℕ) : Good p I T μ (2*C+M*((2:ℝ)⁻¹)^n) := by
    induction n with
    | zero => rw [pow_zero,mul_one]; exact hg.mono (by linarith)
    | succ n ih =>
      have h := improve hp hp' ht hB hr hr' ih (by positivity) hε hw
      rw [eq] at h
      exact h.mono (by rw [pow_succ]; linarith)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num)).const_mul M
  rw [mul_zero] at he
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  exact (hstep n).mono (by linarith)

end PilotLean.D.Global
end
