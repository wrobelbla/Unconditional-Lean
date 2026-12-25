module

public import Unconditional.Proofs.ScalarInterpolation
public import Unconditional.Proofs.Cutoffs

@[expose] public section

/-! Transfer scalar interpolation to Euclidean space by a measure-preserving isometry. -/

namespace PilotLean.D.Interpolation
open MeasureTheory Filter Unconditional
open scoped ENNReal SchwartzMap FourierTransform Topology ContDiff
noncomputable section
abbrev X (d : ℕ) (p : ℝ) := Lp ℂ (lpIndex p) (volume : Measure (Euclid d))
abbrev Op (d : ℕ) (p : ℝ) := MultiplierOp d (lpIndex p)
variable {d : ℕ} {p q : ℝ}
variable {m : Point d → ℂ}

theorem fourier_unique {f g : Euclid d → ℂ}
    (hc : Continuous f) (hi : Integrable f) (hc' : Continuous g) (hi' : Integrable g)
    (he : 𝓕 f =ᵐ[volume] 𝓕 g) : f = g := by
  have hh : 𝓕 (f-g) =ᵐ[volume] (0 : Euclid d → ℂ) := by
    have hadd : 𝓕 ((f-g)+g) = 𝓕 (f-g) + 𝓕 g :=
      VectorFourier.fourierIntegral_add (e := Real.fourierChar) (L := innerₗ (Euclid d))
        Real.continuous_fourierChar (by exact continuous_fst.inner continuous_snd) (hi.sub hi') hi'
    rw [sub_add_cancel] at hadd
    rw [hadd] at he
    filter_upwards [he] with ξ h
    simpa using h
  have hI : Integrable (𝓕 (f-g)) := (integrable_zero _ _ _).congr hh.symm
  have h0 := (hc.sub hc').fourierInv_fourier_eq (hi.sub hi') hI
  apply sub_eq_zero.mp
  rw [← h0]
  funext x
  rw [Real.fourierInv_eq']
  apply integral_eq_zero_of_ae
  filter_upwards [hh] with y hy
  simp [hy]

theorem on_test {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)]
    {U : MultiplierOp d a} {V : MultiplierOp d b}
    (hu : HasSymbol U m) (hv : HasSymbol V m) (f : 𝓢(Euclid d, ℂ)) :
    ⇑(U (f.toLp a volume)) =ᵐ[volume] V (f.toLp b volume) := by
  obtain ⟨g,hg,hig,eg,_,fg⟩ := hu f
  obtain ⟨k,hk,hik,ek,_,fk⟩ := hv f
  have hh : g = k := fourier_unique hg hig hk hik (by
    filter_upwards [fg,fk] with ξ h h' using h.trans h'.symm)
  subst k
  exact eg.trans ek.symm

theorem limit_agree {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)]
    {f : Lp ℂ a (volume : Measure (Euclid d))} {g : Lp ℂ b (volume : Measure (Euclid d))}
    {u : ℕ → Lp ℂ a (volume : Measure (Euclid d))}
    {v : ℕ → Lp ℂ b (volume : Measure (Euclid d))}
    (hu : Tendsto u atTop (𝓝 f)) (hv : Tendsto v atTop (𝓝 g))
    (h : ∀ i, ⇑(u i) =ᵐ[volume] v i) : ⇑f =ᵐ[volume] g := by
  exact tendstoInMeasure_ae_unique ((tendstoInMeasure_of_tendsto_Lp hu).congr_left h)
    (tendstoInMeasure_of_tendsto_Lp hv)

theorem symbol_agree {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)] (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hab : b ≤ a) {U : MultiplierOp d a} {V : MultiplierOp d b}
    (hu : HasSymbol U m) (hv : HasSymbol V m)
    (f : Lp ℂ a (volume : Measure (Euclid d))) (g : Lp ℂ b (volume : Measure (Euclid d)))
    (he : ⇑f =ᵐ[volume] g) : ⇑(U f) =ᵐ[volume] V g := by
  choose A hA using fun i => cutoff_op (a := a) le_rfl (bump d i)
  choose B hB using fun i => cutoff_op hab (bump d i)
  have h₁ := cutoff_tendsto ha f (fun i => A i f) (fun i => hA i f)
  have h₂ := cutoff_tendsto hb g (fun i => B i f) (fun i => by
    refine (hB i f).trans ?_
    filter_upwards [he] with x hx
    rw [hx])
  apply limit_agree (U.continuous.continuousAt.tendsto.comp h₁)
    (V.continuous.continuousAt.tendsto.comp h₂)
  intro i
  obtain ⟨v,hvF,hF⟩ := mem_closure_iff_seq_limit.mp (SchwartzMap.denseRange_toLpCLM (F := ℂ)
    (μ := (volume : Measure (Euclid d))) ha f)
  choose F hhh using hvF
  rw [show v = fun n => (F n).toLp a volume from funext (fun n => (hhh n).symm)] at hF
  apply limit_agree ((U.comp (A i)).continuous.continuousAt.tendsto.comp hF)
    ((V.comp (B i)).continuous.continuousAt.tendsto.comp hF)
  intro n
  let ψ := bump d i
  let k := fun x => (ψ x : ℂ) * F n x
  have hk : HasCompactSupport k := (ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hd : ContDiff ℝ ∞ k := (Complex.ofRealCLM.contDiff.comp ψ.contDiff).mul (F n).smooth'
  let s := hk.toSchwartzMap hd
  have hleft : A i ((F n).toLp a volume) = s.toLp a volume := by
    apply Lp.ext
    refine ((hA i _).trans ?_)
    filter_upwards [(F n).coeFn_toLp a volume,s.coeFn_toLp a volume] with x hx ex
    rw [hx,ex]
    rfl
  have hright : B i ((F n).toLp a volume) = s.toLp b volume := by
    apply Lp.ext
    refine ((hB i _).trans ?_)
    filter_upwards [(F n).coeFn_toLp a volume,s.coeFn_toLp b volume] with x hx ex
    rw [hx,ex]
    rfl
  change ⇑(U (A i ((F n).toLp a volume))) =ᵐ[volume] V (B i ((F n).toLp a volume))
  rw [hleft,hright]
  exact on_test hu hv s

def ScalarAgree (U : Op d p) (V : Op d q) : Prop :=
  ∀ (f : X d p) (g : X d q), ⇑f =ᵐ[volume] g → ⇑(U f) =ᵐ[volume] V g

def ScalarBound (U : Op d p) (A : ℝ) : Prop :=
  ∀ f : X d p, eLpNorm (U f) (lpIndex p) volume ≤
    ENNReal.ofReal A * eLpNorm f (lpIndex p) volume

theorem scalar_iff {A : ℝ} (ha : 0 ≤ A) (U : Op d p) :
    ScalarBound U A ↔ ∀ f, ‖U f‖ ≤ A * ‖f‖ := by
  unfold ScalarBound
  apply forall_congr'
  intro f
  rw [← ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  rfl

open Unconditional.ColumnCalc (toPt toEu ptMP euMP)
open PilotLean.B (finite_index)

def toVectors (d : ℕ) (p : ℝ) : Unconditional.ColumnCalc.X d p →ₗᵢ[ℂ] X d p :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (ptMP d)

def toFunctions (d : ℕ) (p : ℝ) : X d p →ₗᵢ[ℂ] Unconditional.ColumnCalc.X d p :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (euMP d)

theorem toVectors_toFunctions (f : X d p) : toVectors d p (toFunctions d p f) = f := by
  apply Lp.ext
  have h₁ : ⇑(toVectors d p (toFunctions d p f)) =ᵐ[volume] ⇑(toFunctions d p f) ∘ toPt d :=
    Lp.coeFn_compMeasurePreserving (toFunctions d p f) (ptMP d)
  have h₂ : ⇑(toFunctions d p f) =ᵐ[volume] ⇑f ∘ toEu d :=
    Lp.coeFn_compMeasurePreserving f (euMP d)
  refine h₁.trans ?_
  have h₃ := (ptMP d).quasiMeasurePreserving.ae_eq_comp h₂
  filter_upwards [h₃] with x hx
  simpa only [Function.comp_apply, toEu, toPt, Equiv.symm_apply_apply] using hx

def transport (U : Op d p) : Unconditional.ColumnCalc.End d p :=
  (toFunctions d p).toContinuousLinearMap.comp (U.comp (toVectors d p).toContinuousLinearMap)

theorem transport_agree {U : Op d p} {V : Op d q} (h : ScalarAgree U V) :
    PilotLean.B.ScalarAgree (transport U) (transport V) := by
  intro f g e
  have he : ⇑(toVectors d p f) =ᵐ[volume] toVectors d q g :=
    (Lp.coeFn_compMeasurePreserving f (ptMP d)).trans
      (((ptMP d).quasiMeasurePreserving.ae_eq_comp e).trans
        (Lp.coeFn_compMeasurePreserving g (ptMP d)).symm)
  exact (Lp.coeFn_compMeasurePreserving (U (toVectors d p f)) (euMP d)).trans
    (((euMP d).quasiMeasurePreserving.ae_eq_comp (h _ _ he)).trans
      (Lp.coeFn_compMeasurePreserving (V (toVectors d q g)) (euMP d)).symm)

theorem transport_bound {A : ℝ} (ha : 0 ≤ A) (U : Op d p) :
    PilotLean.B.ScalarBound (transport U) A ↔ ScalarBound U A := by
  rw [PilotLean.B.scalar_iff ha, scalar_iff ha]
  constructor
  · intro h f
    have hh := h (toFunctions d p f)
    change ‖toFunctions d p (U (toVectors d p (toFunctions d p f)))‖ ≤ _ at hh
    rwa [toVectors_toFunctions, LinearIsometry.norm_map, LinearIsometry.norm_map] at hh
  · intro h f
    change ‖toFunctions d p (U (toVectors d p f))‖ ≤ _
    simpa only [LinearIsometry.norm_map] using
      (show ‖toFunctions d p (U (toVectors d p f))‖ ≤ A * ‖toVectors d p f‖ by
        rw [LinearIsometry.norm_map]
        exact h _)

variable {θ : ℝ}
theorem scalar_all (hp : 1 < p) (hq : 1 < q) (hθ : 0 < θ) (hθ' : θ < 1)
    (he : 1/p = (1-θ)/2 + θ/q) {U : Op d 2} {V : Op d q} {W : Op d p}
    (huw : ScalarAgree U W) (hvw : ScalarAgree V W)
    (A B : ℝ) (ha : 0 < A) (hb : 0 < B) (hu : ScalarBound U A) (hv : ScalarBound V B) :
    ScalarBound W (A ^ (1-θ) * B ^ θ) := by
  apply (transport_bound (by positivity) W).mp
  exact PilotLean.B.General.scalar_general hp (by norm_num) hq hθ.le hθ'.le he
    (transport_agree huw) (transport_agree hvw) ha hb
    ((transport_bound ha.le U).mpr hu) ((transport_bound hb.le V).mpr hv)

theorem agree_all {U : Op d p} {V : Op d q} (hu : HasSymbol U m) (hv : HasSymbol V m) :
    ScalarAgree U V := by
  rcases le_total (lpIndex q) (lpIndex p) with h|h
  · exact symbol_agree (finite_index _) (finite_index _) h hu hv
  · exact fun f g e => (symbol_agree (finite_index _) (finite_index _) h hv hu g f e.symm).symm

theorem interpolate_all (hp : 1 < p) (hq : 1 < q) (ht : 0 < θ) (ht' : θ < 1)
    (he : 1/p = (1-θ)/2 + θ/q) {d : ℕ} {m : Point d → ℂ}
    {U : Op d 2} {V : Op d q} {W : Op d p}
    (hu : HasSymbol U m) (hv : HasSymbol V m) (hw : HasSymbol W m) :
    ‖W‖ ≤ ‖U‖ ^ (1-θ) * ‖V‖ ^ θ := by
  have hs := scalar_all hp hq ht ht' he (agree_all hu hw) (agree_all hv hw)
  have H (ε : ℝ) (hε : 0 < ε) : ‖W‖ ≤ (‖U‖ + ε) ^ (1-θ) * (‖V‖ + ε) ^ θ := by
    have hu' : 0 < ‖U‖ + ε := by positivity
    have hv' : 0 < ‖V‖ + ε := by positivity
    have hk : 0 ≤ (‖U‖ + ε) ^ (1-θ) * (‖V‖ + ε) ^ θ := by positivity
    refine W.opNorm_le_bound hk ((scalar_iff hk W).mp (hs _ _ hu' hv'
      ((scalar_iff hu'.le U).mpr ?_) ((scalar_iff hv'.le V).mpr ?_)))
    · intro f
      exact (U.le_opNorm f).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · intro f
      exact (V.le_opNorm f).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hcont : Continuous (fun ε : ℝ => (‖U‖ + ε) ^ (1-θ) * (‖V‖ + ε) ^ θ) :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 1-θ)).comp
      (continuous_const.add continuous_id)).mul
      ((Real.continuous_rpow_const ht.le).comp (continuous_const.add continuous_id))
  simpa only [add_zero] using ge_of_tendsto
    (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.mono H)

theorem symbols : RieszThorinSymbols := by
  intro p q θ hq hqp hp ht ht' he d m T U V hT hU hV
  have H : ∀ (a : ℝ≥0∞) [Fact (1 ≤ a)], a = lpIndex 2 →
      ∀ V : MultiplierOp d a, HasSymbol V m →
        ‖T‖ ≤ ‖V‖ ^ (1-θ) * ‖U‖ ^ θ := by
    intro a _ ha W hW
    subst a
    exact interpolate_all (hq.trans hqp) hq ht ht' he hW hU hT
  exact H 2 (by norm_num [lpIndex]) V hV

end
end PilotLean.D.Interpolation
