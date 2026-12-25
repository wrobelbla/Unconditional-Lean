module

public import Unconditional.Statement.NormComparison
public import Unconditional.Proofs.MainResults

@[expose] public section

/- Only here do we supply the project results. The equivalences use no
   maximal inequalities. For the second equivalence we use the proved
   density result solely to justify passing to the Lp quotient. -/
noncomputable section
namespace PaperCheck
open MeasureTheory Article Unconditional
open scoped ENNReal

theorem representation : BorellRepresentation :=
  borellRepresentation_of_density PilotLean.B.Density.borell

theorem fixed11 (p C : ℝ) (hp : 1 < p) :
    bodies p ≤ ENNReal.ofReal C ↔
      ∀ d : ℕ, 0 < d → ∀ G : Body d, StrongBound p C G.uniform :=
  Compare.bodies_fixed hp

theorem fixed12 (p C : ℝ) (hp : 1 < p) :
    laws p ≤ ENNReal.ofReal C ↔
      ∀ d : ℕ, 0 < d → ∀ L : Law d, StrongBound p C L.μ :=
  Compare.laws_fixed representation hp

theorem equivalent11 : Theorem11 ↔ BodyTheorem := Compare.iff11
theorem equivalent12 : Theorem12 ↔ LawTheorem := Compare.iff12 representation

theorem thm11 : Theorem11 := equivalent11.mpr PilotLean.Check.result.1
theorem thm12 : Theorem12 := equivalent12.mpr PilotLean.Check.result.2

theorem joint : Theorem11 ∧ Theorem12 := ⟨thm11, thm12⟩

theorem common : ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
    bodies p ≤ ENNReal.ofReal C ∧ laws p ≤ ENNReal.ofReal C := by
  intro p hp
  obtain ⟨C,hC,h⟩ := thm12 p hp
  refine ⟨C,hC,(fixed11 p C hp).mpr ?_,h⟩
  exact fun d hd G => (fixed12 p C hp).mp h d hd (G.asLaw PilotLean.A.solved)

variable {d : ℕ} {p : ℝ} {f g : X d → ℂ}

theorem integrals11 {G : Set (X d)} (hG : CB G)
    (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ x : X d, ∀ t : ℝ, 0 < t → IntegrableOn (fun y => f (x - t • y)) G volume :=
  Compare.body_integrals hp (Compare.toBody hG) hf

theorem integrals12 (hd : 0 < d) {μ : Measure (X d)} (hμ : LM μ)
    (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, 0 < t → Integrable (fun y => f (x - t • y)) μ :=
  Compare.law_integrals representation hd (Compare.toLaw hμ) hp hf

theorem congr11 {G : Set (X d)} (hG : CB G) (h : f =ᵐ[volume] g) :
    maximalG G f = maximalG G g := by
  have he : maximalG G = maximal (Compare.toBody hG).uniform :=
    Compare.op_body (Compare.toBody hG)
  rw [he]
  exact (Compare.toBody hG).maximal_congr_ae h

theorem congr12 (hd : 0 < d) {μ : Measure (X d)} (hμ : LM μ) (h : f =ᵐ[volume] g) :
    maximalμ μ f =ᵐ[volume] maximalμ μ g :=
  Compare.law_congr representation hd (Compare.toLaw hμ) h

theorem inputs12 (hd : 0 < d) {μ : Measure (X d)} (hμ : LM μ) (h : f =ᵐ[volume] g) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, 0 < t →
      (fun y => f (x - t • y)) =ᵐ[μ] (fun y => g (x - t • y)) :=
  Compare.law_inputs_congr representation hd (Compare.toLaw hμ) h

theorem output12 (hd : 0 < d) {μ : Measure (X d)} (hμ : LM μ)
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    AEStronglyMeasurable (maximalμ μ f) volume ∧ ∀ᵐ x ∂volume, maximalμ μ f x < ⊤ := by
  obtain ⟨C,_,hb⟩ := PilotLean.Check.law p hp
  obtain ⟨hm,he⟩ := hb d hd (Compare.toLaw hμ) f hf
  refine ⟨hm, ?_⟩
  have h0 := ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)
  have hi := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    h0.ne' ENNReal.ofReal_ne_top hm).mp (he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf))
  have hs := ae_lt_top' (hm.eNorm.pow_const (ENNReal.ofReal p).toReal) hi.ne
  filter_upwards [hs] with x hx
  change maximal (Compare.toLaw hμ).μ f x < ⊤
  by_contra! h
  have htop := top_le_iff.mp h
  simp only [htop, eNorm_eq_self, ENNReal.top_rpow_of_pos
    (ENNReal.toReal_pos h0.ne' ENNReal.ofReal_ne_top), lt_self_iff_false] at hx

theorem output11 (hd : 0 < d) {G : Set (X d)} (hG : CB G)
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    Measurable (maximalG G f) ∧ ∀ᵐ x ∂volume, maximalG G f x < ⊤ := by
  let K := Compare.toBody hG
  have he : maximalG G = maximal K.uniform := Compare.op_body K
  rw [he]
  exact ⟨K.measurable_maximal (ENNReal.one_le_ofReal.mpr hp.le) hf,
    (output12 hd (Compare.validLaw (K.asLaw PilotLean.A.solved)) hp hf).2⟩

end PaperCheck
end
