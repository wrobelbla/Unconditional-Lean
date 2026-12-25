module

public import Unconditional.Statement.AllRadii

@[expose] public section

/- This comparison never invokes the truth of either maximal inequality.
   In particular the real constants p and C are fixed before the comparison. -/
noncomputable section
namespace Compare
open MeasureTheory Set Article Unconditional Filter
open scoped ENNReal
variable {d : ℕ} {p C : ℝ} {μ : Measure (X d)}

theorem hom (c : ℝ) (f : X d → ℂ) :
    maximal μ (c • f) = fun x => ‖c‖ₑ * maximal μ f x := by
  funext x
  simp only [maximal, avg, Pi.smul_apply, integral_smul, eNorm_smul, ENNReal.mul_iSup]

theorem quotient_test (hp : 1 < p)
    (congrM : ∀ {f g : X d → ℂ}, f =ᵐ[volume] g → maximal μ f =ᵐ[volume] maximal μ g) :
    Article.opNorm p (maximal μ) ≤ ENNReal.ofReal C ↔ StrongBound p C μ := by
  have hp0 : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)
  constructor
  · intro test f hf
    have unit : ∀ u : X d → ℂ, MemLp u (ENNReal.ofReal p) volume →
        eLpNorm u (ENNReal.ofReal p) volume ≤ 1 →
        eLpNorm (maximal μ u) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C := by
      intro u hu hb
      have hv : ‖hu.toLp u‖ ≤ 1 := by
        rw [Lp.norm_toLp]
        simpa using (ENNReal.toReal_le_toReal hu.ne ENNReal.one_ne_top).mpr hb
      rw [← eLpNorm_congr_ae (congrM hu.coeFn_toLp)]
      exact (iSup_le_iff.mp (iSup_le_iff.mp test (hu.toLp u))) hv
    suffices h : eLpNorm (maximal μ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume from
      ⟨aestronglyMeasurable_of_eLpNorm_ne_top (h.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)).ne, h⟩
    let N := eLpNorm f (ENNReal.ofReal p) volume
    by_cases hz : N = 0
    · have hfe := (eLpNorm_eq_zero_iff hp0.ne').mp hz
      have hzero : maximal μ 0 = 0 := by ext x; simp [maximal, avg]
      rw [eLpNorm_congr_ae (congrM hfe), hzero]
      simp
    let c : ℝ := N.toReal⁻¹
    have hc : ‖c‖ₑ = N⁻¹ := by
      rw [← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
      simp only [c, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hz hf.ne),
        ENNReal.ofReal_toReal (show N ≠ ⊤ from hf.ne)]
    have hn : eLpNorm (c • f) (ENNReal.ofReal p) volume ≤ 1 := by
      rw [eLpNorm_const_smul, hc]
      exact (ENNReal.inv_mul_cancel hz hf.ne).le
    have he := unit _ (hf.const_smul c) hn
    rw [hom, eLpNorm_const_mul_ennreal_of_pos hp0, hc] at he
    have hall := mul_le_mul_of_nonneg_left he (show 0 ≤ N from bot_le)
    rw [← mul_assoc, ENNReal.mul_inv_cancel hz hf.ne, one_mul, mul_comm N] at hall
    exact hall
  · intro estimate
    refine iSup_le fun f => iSup_le fun hu => ?_
    have h : eLpNorm (⇑f) (ENNReal.ofReal p) volume ≤ 1 := by
      rw [Lp.norm_def] at hu
      exact (ENNReal.toReal_le_toReal (Lp.memLp f).ne ENNReal.one_ne_top).mp (by simpa using hu)
    exact (estimate f (Lp.memLp f)).2.trans
      ((mul_le_mul_of_nonneg_left h bot_le).trans (mul_one _).le)

theorem body_fixed (hp : 1 < p) (G : Body d) :
    Article.opNorm p (maximalG G.carrier) ≤ ENNReal.ofReal C ↔ StrongBound p C G.uniform := by
  rw [op_body]
  exact quotient_test hp fun h => EventuallyEq.of_eq (G.maximal_congr_ae h)

theorem law_fixed (hrep : BorellRepresentation) (hp : 1 < p) (hd : 0 < d) (L : Law d) :
    Article.opNorm p (maximalμ L.μ) ≤ ENNReal.ofReal C ↔ StrongBound p C L.μ :=
  quotient_test hp (law_congr hrep hd L)

theorem bodies_fixed (hp : 1 < p) :
    bodies p ≤ ENNReal.ofReal C ↔
      ∀ d : ℕ, 0 < d → ∀ G : Body d, StrongBound p C G.uniform := by
  simp only [bodies, iSup_le_iff]
  constructor
  · exact fun h d hd G => (body_fixed hp G).mp (h d hd G.carrier (validBody G))
  · exact fun h d hd _ hG => (body_fixed hp (toBody hG)).mpr (h d hd (toBody hG))

theorem laws_fixed (hrep : BorellRepresentation) (hp : 1 < p) :
    laws p ≤ ENNReal.ofReal C ↔
      ∀ d : ℕ, 0 < d → ∀ L : Law d, StrongBound p C L.μ := by
  simp only [laws, iSup_le_iff]
  constructor
  · exact fun h d hd L => (law_fixed hrep hp hd L).mp (h d hd L.μ (validLaw L))
  · exact fun h d hd _ hL => (law_fixed hrep hp hd (toLaw hL)).mpr (h d hd (toLaw hL))

theorem iff11 : Theorem11 ↔ BodyTheorem :=
  forall_congr' fun _ => forall_congr' fun hp => exists_congr fun _ =>
    and_congr_right fun _ => bodies_fixed hp

theorem iff12 (hrep : BorellRepresentation) : Theorem12 ↔ LawTheorem :=
  forall_congr' fun _ => forall_congr' fun hp => exists_congr fun _ =>
    and_congr_right fun _ => laws_fixed hrep hp

end Compare
end
