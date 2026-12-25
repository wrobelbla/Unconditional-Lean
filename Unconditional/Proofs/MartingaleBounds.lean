module

public import Unconditional.Proofs.Burkholder

@[expose] public section

/-! Estimates for conditional expectations and martingale differences. -/

-- Towers
noncomputable section
namespace PilotLean.C.Tower
open MeasureTheory Unconditional Unconditional.Noise Unconditional.Martingale PilotLean.C.Bell
open scoped ENNReal RealInnerProductSpace
variable {d : ℕ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {p : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {ι : Type} [LinearOrder ι] [Fintype ι]

abbrev Base (d : ℕ) := Point d × Point d
def refresh (s : Finset (Fin d)) (w : Base d × Point d) : Base d :=
  (w.1.1,resample s w.1.2 w.2)

theorem measure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : Finset (Fin d)) :
    MeasurePreserving (refresh s) ((space d ρ).prod (product d ρ)) (space d ρ) :=
  refresh_preserving ρ s

omit [Fact (1 ≤ r)] in
theorem projects {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset (Fin d)} {f f' : Lp E r (space d ρ)}
    (h : ⇑f' =ᵐ[space d ρ] fun x => ∫ z, f (refresh s (x,z)) ∂product d ρ) :
    Projects (refresh s) (product d ρ) f f' := by
  refine ⟨h,?_⟩
  have H := (measure ρ s).quasiMeasurePreserving.ae h
  have HF : ∀ᵐ w ∂(space d ρ).prod (product d ρ),
      f' w.1 = ∫ z, f (refresh s (w.1,z)) ∂product d ρ :=
    Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [H,HF] with w he he'
  have he'' : f' (refresh s w) = ∫ z, f (refresh s (refresh s w,z)) ∂product d ρ := he
  rw [he'',he']
  congr 1
  funext z
  congr 1
  simp only [refresh,Prod.mk.injEq,true_and]
  funext i
  by_cases hi : i ∈ s <;> simp [resample,hi]

abbrev Act (d : ℕ) (ρ : Measure ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] := Module.End ℝ (Y d ρ r)
abbrev Family (d : ℕ) (ρ : Measure ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] := Finset (Fin d) → Act d ρ r
variable {P : Family d ρ r}

theorem unique (hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    (s : Finset (Fin d)) (f : Y d ρ r) : P s f = PilotLean.C.P d ρ hp hr s f := by
  apply Lp.ext
  exact (hP s f f (.refl _ _)).trans (P_apply d ρ hp hr s f f (.refl _ _)).symm

def basis (i : ι) := ContinuousLinearMap.toSpanSingleton ℂ
    (EuclideanSpace.single i (1 : ℂ))
def vec (f : ι → Y d ρ r) : Lp (EuclideanSpace ℂ ι) r (space d ρ) :=
  ∑ i, (basis i).compLp (f i)

omit [IsProbabilityMeasure ρ] [Fact (1 ≤ r)] in
theorem coord (f : ι → Y d ρ r) :
    ∀ᵐ x ∂space d ρ, ∀ i, vec f x i = f i x := by
  filter_upwards [sum_clm basis f] with x hx
  intro i
  rw [show vec f x = ∑ j, basis j (f j x) from hx]
  change (EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ)
    (∑ j, basis j (f j x)) = _
  rw [map_sum]
  change ∑ j, (f j x • EuclideanSpace.single j (1 : ℂ)) i = _
  simp [PiLp.smul_apply,PiLp.single_apply]

theorem scalar_proj (hP : Resampling P) (s : Finset (Fin d))
    {f f' : Y d ρ r} (h : P s f = f') :
    Projects (refresh s) (product d ρ) f f' := by
  subst f'
  exact projects (hP s f f (.refl _ _))

set_option maxHeartbeats 600000 in
theorem vec_proj (_hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    (s : Finset (Fin d)) {f f' : ι → Y d ρ r} (h : ∀ i, P s (f i) = f' i) :
    Projects (refresh s) (product d ρ) (vec f) (vec f') := by
  apply projects
  have he : ∀ᵐ x ∂space d ρ, ∀ i, f' i x = ∫ z, f i (refresh s (x,z)) ∂product d ρ :=
    ae_all_iff.mpr fun i => (scalar_proj hP s (h i)).1
  have hc := (measure ρ s).quasiMeasurePreserving.ae (coord f)
  filter_upwards [he,coord f',Measure.ae_ae_of_ae_prod hc,
    slice_integrable hr (measure ρ s) (vec f)] with x he hx hc hi
  ext i : 1
  have hL := (EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).integral_comp_comm hi
  rw [hx,he]
  refine Eq.trans ?_ hL
  exact integral_congr_ae (hc.mono fun z hz => (hz i).symm)

omit [IsProbabilityMeasure ρ] [Fact (1 ≤ r)] in
theorem diag_dom {f f' g g' : ι → Y d ρ r} (h : ∀ i, g i = g' i ∨ (g i = f i ∧ g' i = f' i)) :
    ∀ᵐ x ∂space d ρ, ‖vec g x - vec g' x‖ ≤ ‖vec f x - vec f' x‖ := by
  filter_upwards [coord f,coord f',coord g,coord g'] with x hf hf' hg hg'
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [PiLp.sub_apply,PiLp.sub_apply,hf,hf',hg,hg']
  rcases h i with h|⟨h₁,h₂⟩
  · rw [h,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  · rw [h₁,h₂]

omit [IsProbabilityMeasure ρ] [Fact (1 ≤ r)] in
theorem single_dom {f f' : Y d ρ r} {g g' : ι → Y d ρ r} (i : ι)
    (hi : g i - g' i = f - f') (h : ∀ j, j ≠ i → g j = g' j) :
    ∀ᵐ x ∂space d ρ, ‖vec g x - vec g' x‖ ≤ ‖f x - f' x‖ := by
  have he := Lp.coeFn_sub (g i) (g' i)
  rw [hi] at he
  filter_upwards [coord g,coord g',he,Lp.coeFn_sub f f'] with x hg hg' he he'
  have hu : ∑ j, ‖(vec g x - vec g' x) j‖ ^ 2 = ‖f x - f' x‖^2 := by
    rw [Finset.sum_eq_single i]
    · rw [PiLp.sub_apply,hg,hg']
      exact congrArg (fun z : ℂ => ‖z‖^2) (he.symm.trans he')
    · intro j _ hj
      simp only [PiLp.sub_apply,hg,hg',h j hj,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    · simp
  rw [EuclideanSpace.norm_eq,hu,Real.sqrt_sq (norm_nonneg _)]

def diag (u : Finset ι) (T : ι → Act d ρ r) (R : Act d ρ r) (f : ι → Y d ρ r)
    (i : ι) := if i ∈ u then T i (f i) else R (f i)

def proj (R : Act d ρ r) (f : ι → Y d ρ r) (i : ι) := R (f i)

omit [IsProbabilityMeasure ρ] in
theorem coarser_left {R S : Act d ρ r} (h : Coarser R S) (f : Y d ρ r) :
    R (S f) = R f := DFunLike.congr_fun h.1 f

omit [IsProbabilityMeasure ρ] in
theorem coarser_right {R S : Act d ρ r} (h : Coarser R S) (f : Y d ρ r) :
    S (R f) = R f := DFunLike.congr_fun h.2 f

theorem stein_step (hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    (T : ι → Act d ρ r) (i : ι) (u : Finset ι) (R : Act d ρ r)
    (hi : T i ∈ Set.range P)
    (hu : ∀ j ∈ u, Coarser (T j) (T i)) (hR : Coarser (T i) R) (f : ι → Y d ρ r) :
    Pot p (vec (proj R f)) (vec (diag (insert i u) T R f)) ≤
      Pot p (vec (proj (T i) f)) (vec (diag u T (T i) f)) := by
  obtain ⟨s,hs⟩ := hi
  refine step hp hr (measure ρ s) (vec_proj hp hr hP s ?_) (vec_proj hp hr hP s ?_)
    (diag_dom ?_)
  · intro j
    rw [hs]
    exact coarser_left hR _
  · intro j
    rw [hs]
    by_cases hj : j ∈ u
    · simp only [diag,hj,Finset.mem_insert,or_true,ite_true]
      exact coarser_right (hu j hj) _
    by_cases he : j = i
    · subst j
      simp only [diag,Finset.mem_insert_self,ite_true,ite_eq_right hj]
      have hpr : P = PilotLean.C.P d ρ hp hr := by
        funext v
        apply LinearMap.ext
        exact unique hp hr hP v
      have hid : Projections P := hpr.symm ▸ P_projections d ρ hp hr
      rw [← hs]
      exact DFunLike.congr_fun (hid.idempotent s) _
    · simp only [diag,Finset.mem_insert,hj,he,or_false,ite_false]
      exact coarser_left hR _
  · intro j
    by_cases hj : j ∈ u
    · left; simp [diag,hj]
    by_cases he : j = i
    · left; subst j; simp [diag,hj]
    · right; simp [diag,hj,he,proj]

theorem stein_aux (hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    (T : ι → Act d ρ r) (ht : ∀ i, T i ∈ Set.range P)
    (ho : ∀ i j, i ≤ j → Coarser (T i) (T j)) (f : ι → Y d ρ r)
    (u : Finset ι) (R : Act d ρ r) (hR : ∀ i ∈ u, Coarser (T i) R) :
    Pot p (vec (proj R f)) (vec (diag u T R f)) ≤ 0 := by
  induction u using Finset.induction_on_max generalizing R with
  | empty =>
    have he : diag ∅ T R f = proj R f := by funext i; simp [diag,proj]
    rw [he]
    exact integral_nonpos fun _ => U_nonpos hp (norm_nonneg _) le_rfl
  | insert i u h ih =>
    have h' (j) (hj : j ∈ u) := ho j i (h j hj).le
    exact (stein_step hp hr hP T i u R (ht i) h' (hR i (Finset.mem_insert_self _ _)) f).trans
      (ih (T i) h')

omit [IsProbabilityMeasure ρ] [Fact (1 ≤ r)] in
theorem vec_eq (s : Finset (Fin d)) (f : s → Y d ρ r) : vectorLpNorm s f = ‖vec f‖ := by
  unfold vectorLpNorm vec
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he (a b : DecidableEq s) :
      @EuclideanSpace.single s ℂ _ a i 1 = @EuclideanSpace.single s ℂ _ b i 1 :=
    congrArg (fun c => @EuclideanSpace.single s ℂ _ c i 1) (Subsingleton.elim a b)
  unfold basis
  exact congrArg (fun e => (ContinuousLinearMap.toSpanSingleton ℂ e).compLp (f i)) (he _ _)

set_option maxHeartbeats 600000 in
theorem stein (hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    (s : Finset (Fin d)) : SteinEstimate P s (vectorLpNorm s) (constant p) := by
  intro T ht ho f
  have H := stein_aux hp hr hP T ht ho f Finset.univ 1 (by
    intro i _
    exact ⟨mul_one _,one_mul _⟩)
  have he : proj (1 : Act d ρ r) f = f := by rfl
  have hh : diag Finset.univ T 1 f = fun j => T j (f j) := by funext i; simp [diag]
  rw [he,hh] at H
  rw [vec_eq,vec_eq]
  exact bound hp hr H

def ds (u : Finset ι) (T V : ι → Act d ρ r) (y : Y d ρ r)
    (i : ι) := if i ∈ u then (T i - V i) y else 0

theorem frozen (hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    {R S : Act d ρ r} (h : Coarser R S) (hR : R ∈ Set.range P)
    (f : Y d ρ r) (g : ι → Y d ρ r) (hg : ∀ i, R (g i) = g i) :
    Pot p (S f) (vec g) ≤ Pot p (R f) (vec g) := by
  obtain ⟨s,rfl⟩ := hR
  refine step hp hr (measure ρ s) (scalar_proj hP s (coarser_left h f))
    (vec_proj hp hr hP s hg) ?_
  exact Filter.Eventually.of_forall fun x => by rw [sub_self,norm_zero]; exact norm_nonneg _

theorem move (hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    (T V : ι → Act d ρ r) (i : ι) (u : Finset ι) (hi : i ∉ u)
    (hV : V i ∈ Set.range P) (hco : Coarser (V i) (T i))
    (hu : ∀ j ∈ u, Coarser (T j) (V i)) (hv : ∀ j, Coarser (V j) (T j)) (y : Y d ρ r) :
    Pot p (T i y) (vec (ds (insert i u) T V y)) ≤ Pot p (V i y) (vec (ds u T V y)) := by
  obtain ⟨s,hs⟩ := hV
  refine step hp hr (measure ρ s) (scalar_proj hP s ?_) (vec_proj hp hr hP s ?_)
    (single_dom i ?_ ?_)
  · rw [hs]
    exact coarser_left hco _
  · intro j
    rw [hs]
    by_cases hj : j = i
    · subst j
      simp only [ds,Finset.mem_insert_self,ite_true,ite_eq_right hi,LinearMap.sub_apply,map_sub]
      rw [coarser_left hco]
      have hpr : P = PilotLean.C.P d ρ hp hr := by
        funext v
        apply LinearMap.ext
        exact unique hp hr hP v
      have hid : Projections P := hpr.symm ▸ P_projections d ρ hp hr
      have he : V i (V i y) = V i y := by rw [← hs]; exact DFunLike.congr_fun (hid.idempotent s) _
      rw [he,sub_self]
    by_cases hj' : j ∈ u
    · simp only [ds,hj',Finset.mem_insert,or_true,ite_true,LinearMap.sub_apply,map_sub]
      have he : V i (V j y) = V j y := by
        calc
          _ = V i (T j (V j y)) := by rw [coarser_right (hv j)]
          _ = _ := by rw [coarser_right (hu j hj'),coarser_right (hv j)]
      rw [coarser_right (hu j hj'),he]
    · simp [ds,hj,hj']
  · simp [ds,hi]
  · intro j hj
    simp [ds,hj]

set_option maxHeartbeats 600000 in
theorem difference_aux (hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    (T V : ι → Act d ρ r) (ht : ∀ i, T i ∈ Set.range P) (hv : ∀ i, V i ∈ Set.range P)
    (hco : ∀ i, Coarser (V i) (T i)) (ho : ∀ i j, i < j → Coarser (T j) (V i))
    (y : Y d ρ r) (u : Finset ι) (R : Act d ρ r) (hR : ∀ i ∈ u, Coarser (T i) R) :
    Pot p (R y) (vec (ds u T V y)) ≤ 0 := by
  induction u using Finset.induction_on_min generalizing R with
  | empty =>
    have he : vec (ds ∅ T V y) = 0 := by
      apply Lp.ext
      filter_upwards [coord (ds ∅ T V y),Lp.coeFn_zero (EuclideanSpace ℂ ι) r (space d ρ),
        Lp.coeFn_zero ℂ r (space d ρ)] with x hx hz hz'
      ext i : 1
      rw [hx,hz,show ds ∅ T V y i = 0 by simp [ds],hz']
      rfl
    rw [he]
    apply integral_nonpos_of_ae
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ ι) r (space d ρ)] with x hx
    simp only [hx,Pi.zero_apply,norm_zero]
    exact U_nonpos hp le_rfl (norm_nonneg _)
  | insert i u h ih =>
    have h' (j) (hj : j ∈ u) := ho i j (h j hj)
    have hi : i ∉ u := fun hmem => (h i hmem).false
    refine le_trans (frozen hp hr hP (hR i (Finset.mem_insert_self _ _)) (ht i) y _ ?_)
      ((move hp hr hP T V i u hi (hv i) (hco i) h' hco y).trans (ih (V i) h'))
    intro j
    by_cases hj : j ∈ insert i u
    · simp only [ds,ite_true,hj,LinearMap.sub_apply,map_sub]
      have hpr : P = PilotLean.C.P d ρ hp hr := by
        funext v
        apply LinearMap.ext
        exact unique hp hr hP v
      have hid : Projections P := hpr.symm ▸ P_projections d ρ hp hr
      have hT (z : Y d ρ r) : T i (T j z) = T j z := by
        rcases Finset.mem_insert.mp hj with he|hj'
        · subst j
          obtain ⟨s,hs⟩ := ht i
          rw [← hs]
          exact DFunLike.congr_fun (hid.idempotent s) _
        · calc
            _ = T i (V i (T j z)) := by rw [coarser_right (h' j hj')]
            _ = T j z := by rw [coarser_right (hco i),coarser_right (h' j hj')]
      have hV : T i (V j y) = V j y := by
        calc
          _ = T i (T j (V j y)) := by rw [coarser_right (hco j)]
          _ = _ := by rw [hT,coarser_right (hco j)]
      rw [hT,hV]
    · simp [ds,hj]

set_option maxHeartbeats 600000 in
theorem difference (hp : 1 < p) (hr : r = ENNReal.ofReal p) (hP : Resampling P)
    (s : Finset (Fin d)) : DifferenceEstimate P s (vectorLpNorm s) (constant p) := by
  intro T V ht hv hco ho y
  have H := difference_aux hp hr hP T V ht hv hco ho y Finset.univ 1 (by
    intro i _
    exact ⟨mul_one _,one_mul _⟩)
  have he : ds Finset.univ T V y = fun i => (T i - V i) y := by funext i; simp [ds]
  rw [he] at H
  rw [vec_eq]
  exact bound hp hr H

theorem martingales : Unconditional.ProductMartingales := by
  intro q hq p _ hp
  refine ⟨constant q, constant q,constant_pos hq,constant_pos hq,?_⟩
  intro d ρ _ P hP s
  exact ⟨stein hq hp hP s,difference hq hp hP s⟩

end PilotLean.C.Tower
end
