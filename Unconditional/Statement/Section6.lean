module

public import Unconditional.Proofs.MainResults

@[expose] public section

/-! Section 6. The estimates below have no analytic hypotheses.
The second inequality in Lemma 6.1 uses the operator norm at q itself. -/
noncomputable section
namespace PaperCheck.Six
open MeasureTheory Unconditional Unconditional.ColumnCalc PilotLean PilotLean.B.Model

/-- Duality for two realizations of one scalar multiplier.
The pairing with reflection avoids conjugating the symbol. -/
theorem dual_norm_le {d : ℕ} {p q : ℝ} {m : Sym d}
    {U : MultiplierOp d (lpIndex p)} {W : MultiplierOp d (lpIndex q)}
    (h : Real.HolderConjugate q p) (hu : HasSymbol U m) (hw : HasSymbol W m) :
    ‖U‖ ≤ ‖W‖ := by
  apply U_test h (norm_nonneg _)
  intro g f
  obtain ⟨G,hG,hg,hGt⟩ := U_model hu g
  obtain ⟨F,hF,hf,hFt⟩ := U_model hw f
  have eg := (Lp.coeFn_compMeasurePreserving (U (g.toLp _ volume)) (euMP d)).trans
    ((euMP d).quasiMeasurePreserving.ae_eq_comp hg)
  have ef := (Lp.coeFn_compMeasurePreserving (W (f.toLp _ volume)) (euMP d)).trans
    ((euMP d).quasiMeasurePreserving.ae_eq_comp hf)
  have eq : B.Dual.flipPair (test q f)
      (Lp.compMeasurePreserving _ (euMP d) (U (g.toLp _ volume))) =
      B.Dual.flipPair (test p g)
      (Lp.compMeasurePreserving _ (euMP d) (W (f.toLp _ volume))) := by
    rw [flip_model (test_ae _ _) eg (good_schwartz f) hG.1,
        flip_model (test_ae _ _) ef (good_schwartz g) hF.1]
    apply integral_congr_ae
    filter_upwards [hGt,hFt] with ξ h₁ h₂
    rw [h₁,h₂]
    ring
  rw [eq, flip_eq h.symm]
  refine (B.pairing_le h.symm _ _).trans ?_
  rw [LinearIsometry.norm_map, mul_comm ‖W‖, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖(Lp.compMeasurePreservingₗᵢ ℂ _ (euMP d)) (W (f.toLp _ volume))‖ ≤ _
  rw [LinearIsometry.norm_map, test, LinearIsometry.norm_map]
  exact W.le_opNorm _

theorem dual_norm {d : ℕ} {p q : ℝ} {m : Sym d}
    {U : MultiplierOp d (lpIndex p)} {W : MultiplierOp d (lpIndex q)}
    (h : Real.HolderConjugate q p) (hu : HasSymbol U m) (hw : HasSymbol W m) :
    ‖U‖ = ‖W‖ :=
  le_antisymm (dual_norm_le h hu hw) (dual_norm_le h.symm hw hu)

open PilotLean.Check (facts linearInputs)

/-- Lemma 6.1. The columns have the same realization for every q and every subset.
The scalar operator W has the symbol of T_R and acts on L^q. -/
theorem lemma61 :
    ∃ T : Rep, KernelAction T ∧
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ q : ℝ, 2 ≤ q →
    ∃ A B₀ : ℝ, 0 < A ∧ 0 < B₀ ∧
    ∀ (i : Index) (R : ℝ), 1 ≤ R →
    ∃ W : Op q i, HasSymbol W (smoothedSymbol i R 0) ∧
    ∀ s : Finset (Fin i.d),
      V T q s (fun j => grad (core i.G R) j * H s) H₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      V T q s (grad (core i.G R) * proj s)
        (A * Real.sqrt (t⁻¹ * Real.log (2 * R)) + B₀ * t ^ (2 / (q - 1)) * ‖W‖) := by
  obtain ⟨T,ht⟩ := kernel_representation
  have hf := facts ht
  obtain ⟨H₀,hH,hheat⟩ := heat_composed hf
  refine ⟨T,ht,H₀,hH,?_⟩
  intro q hq
  have hq' : 1 < q := by linarith
  let p := q / (q - 1)
  have hp : 1 < p := (lt_div_iff₀ (by linarith : 0 < q - 1)).mpr (by linarith)
  have hqp : 1 / p + 1 / q = 1 := by
    have h₁ : 0 < q - 1 := by linarith
    have h₂ : 0 < q := by linarith
    dsimp [p]
    field_simp
    ring
  have hh : Real.HolderConjugate q p :=
    (Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hqp⟩).symm
  obtain ⟨C,hC,hr⟩ := hf.riesz p q hp hq hqp
  obtain ⟨A,B₀,hA,hB,hpi⟩ := pi_composed hf
    (projection_estimate ht (rota_starr_of_product PilotLean.C.solved PilotLean.C.Tower.martingales))
    (smoothing_estimate ht (double_sum_inputs PilotLean.C.Bourgain.bourgain B.General.diagonal))
    Check.upper hq
  refine ⟨A,B₀*C,hA,mul_pos hB hC,?_⟩
  intro i R hR
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨_,_,u⟩ := smoothed_estimate linearInputs p hp
  obtain ⟨_,_,w⟩ := smoothed_estimate linearInputs q hq'
  obtain ⟨U,_,hu⟩ := u i (lpIndex p) (lpIndex_eq hp.le) R 0 hR' le_rfl zero_le_one
  obtain ⟨W,_,hw⟩ := w i (lpIndex q) (lpIndex_eq hq'.le) R 0 hR' le_rfl zero_le_one
  have he := dual_norm hh hu hw
  have hz : smoothedSymbol i R 0 =
      fun ξ => ↑(Real.sqrt (∑ j, ξ j ^ 2)) * core i.G R ξ := by
    funext ξ
    rw [symbol_at_zero, Complex.ofReal_mul, mul_assoc]
    rfl
  rw [hz] at hu
  have hgrad := (hr i.d (core i.G R) _ hu (finite_grad (gradient_formula i hR'))).1
  rw [he] at hgrad
  refine ⟨W,hw,fun s => ⟨hheat q hq i R hR' s,?_⟩⟩
  intro t ht' ht₁
  rw [mul_right_comm B₀ C, mul_assoc (B₀ * _)]
  exact hpi i R t hR ht' ht₁ _ hgrad s

/-- Corollary 6.2 with the same operator family as in the subpower estimate. -/
theorem corollary62 :
    ∃ F : Operators, Reduction.Symbols F ∧ SecondEstimate F ∧ Reduction.Growth F :=
  Check.operators

/-- The order-one multiplier on L² has an absolute bound, even before
using the product decay. Only the radial estimate at scale 1 is needed. -/
theorem orderOneTwo :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Index) (R : ℝ), 1 ≤ R →
      ∃ U : Op 2 i, HasSymbol U (smoothedSymbol i R 0) ∧ ‖U‖ ≤ C := by
  obtain ⟨a,b,ha,_,hn⟩ := Reduction.normalized Check.geometry.base
  obtain ⟨_,_,u⟩ := smoothed_estimate linearInputs 2 (by norm_num)
  refine ⟨max 2 (Real.sqrt (32 * Real.pi) / a), by positivity, ?_⟩
  intro i R hR
  obtain ⟨U,_,hu⟩ := u i (lpIndex 2) (lpIndex_eq (by norm_num)) R 0
    (zero_lt_one.trans_le hR) le_rfl zero_le_one
  refine ⟨U,hu,B.Heat.two_bound (by positivity) ?_ hu⟩
  intro ξ
  have hd := (D.radial Check.geometry.bm ha (hn i)).decay ξ 1 le_rfl (by norm_num)
  have he : Phase.dilatedPhase i.G.uniform 1 ξ = multiplier i.G ξ := by
    simp only [Phase.dilatedPhase, Body.uniform, i.iso.1, inv_one, one_smul, multiplier]
  rw [he] at hd
  rw [symbol_at_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hd
  refine le_trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr ?_)) ?_
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  · apply Real.sqrt_le_sqrt
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by linarith [Real.pi_gt_three])

/-- The multiplier estimate from the introduction for the whole interval
1 < p < ∞. The reduction of the maximal theorem only uses 1 < p < 2. -/
theorem orderOne :
    ∀ p : ℝ, 1 < p → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Index) (R : ℝ), 1 ≤ R →
      ∃ U : Op p i, HasSymbol U (smoothedSymbol i R 0) ∧ ‖U‖ ≤ C * R ^ ε := by
  intro p hp ε hε
  obtain ⟨F,hs,_,hg⟩ := corollary62
  rcases lt_trichotomy p 2 with h|rfl|h
  · obtain ⟨C,hC,hb⟩ := hg p hp h ε hε
    exact ⟨C,hC,fun i R hR =>
      ⟨F p i R 0,hs p hp h i R 0 hR le_rfl zero_le_one,hb i R hR⟩⟩
  · obtain ⟨C,hC,hb⟩ := orderOneTwo
    refine ⟨C,hC,?_⟩
    intro i R hR
    obtain ⟨U,hu,hN⟩ := hb i R hR
    exact ⟨U,hu,hN.trans (le_mul_of_one_le_right hC.le (Real.one_le_rpow hR hε.le))⟩
  · let q := p / (p - 1)
    have h₁ : 0 < p - 1 := by linarith
    have h₂ : 0 < p := by linarith
    have hq : 1 < q := (lt_div_iff₀ h₁).mpr (by linarith)
    have hq' : q < 2 := (div_lt_iff₀ h₁).mpr (by linarith)
    have hh : Real.HolderConjugate q p := by
      refine Real.holderConjugate_iff.mpr ⟨hq,?_⟩
      dsimp [q]
      field_simp
      ring
    obtain ⟨C,hC,hb⟩ := hg q hq hq' ε hε
    obtain ⟨_,_,u⟩ := smoothed_estimate linearInputs p hp
    refine ⟨C,hC,?_⟩
    intro i R hR
    obtain ⟨U,_,hu⟩ := u i (lpIndex p) (lpIndex_eq hp.le) R 0
      (zero_lt_one.trans_le hR) le_rfl zero_le_one
    exact ⟨U,hu,(dual_norm_le hh hu (hs q hq hq' i R 0 hR le_rfl zero_le_one)).trans (hb i R hR)⟩

end PaperCheck.Six
end
