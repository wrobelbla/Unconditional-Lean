module

public import Unconditional.Cosine

@[expose] public section

/-!
# Uniform probability on an unconditional body

The multiplicative Brunn–Minkowski inequality passes to normalized
restrictions of Lebesgue measure to convex bodies.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Unconditional
variable {d : ℕ}


/-- Multiplicative Brunn–Minkowski for compact sets in real coordinate
spaces. No unconditionality or convexity is assumed of the test sets. -/
def BrunnMinkowski : Prop :=
  ∀ d : ℕ, ∀ A B : Set (Point d), IsCompact A → A.Nonempty → IsCompact B → B.Nonempty →
    ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      volume A ^ a * volume B ^ b ≤ volume {z | ∃ x ∈ A, ∃ y ∈ B, z = a • x + b • y}

theorem Body.uniform_apply (G : Body d) (A : Set (Point d)) :
    G.uniform A = (volume G.carrier)⁻¹ * volume (A ∩ G.carrier) := by
  rw [Body.uniform, smul_apply, smul_eq_mul, Measure.restrict_apply' G.compact.measurableSet]

theorem Body.uniform_signs (G : Body d) (ε : Fin d → Bool) (A : Set (Point d)) :
    G.uniform (reflect ε '' A) = G.uniform A := by
  have he : reflect ε '' A = reflect ε ⁻¹' A :=
    congrFun (Set.image_eq_preimage_of_inverse (f := reflect ε) (g := reflect ε)
      (reflect_twice ε) (reflect_twice ε)) A
  rw [G.uniform_apply, G.uniform_apply, he]
  have hi : reflect ε ⁻¹' (A ∩ G.carrier) = reflect ε ⁻¹' A ∩ G.carrier := by
    rw [Set.preimage_inter, G.reflect_preimage]
  rw [← hi, (reflect_preserves ε).measure_preimage_emb (reflectEquiv ε).measurableEmbedding]


/-- The nonempty-set condition is unnecessary for positive exponents. -/
theorem BrunnMinkowski.compact (hBM : BrunnMinkowski) (A B : Set (Point d))
    (hA : IsCompact A) (hB : IsCompact B) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    volume A ^ a * volume B ^ b ≤ volume {z | ∃ x ∈ A, ∃ y ∈ B, z = a • x + b • y} := by
  rcases A.eq_empty_or_nonempty with h | hA'
  · rw [h, measure_empty, ENNReal.zero_rpow_of_pos ha, zero_mul]
    exact bot_le
  rcases B.eq_empty_or_nonempty with h | hB'
  · rw [h, measure_empty, ENNReal.zero_rpow_of_pos hb, mul_zero]
    exact bot_le
  exact hBM d A B hA hA' hB hB' a b ha hb hab

/-- Apply Brunn–Minkowski to A ∩ G and B ∩ G. Convexity ensures that
their weighted Minkowski sum lies in G. The same normalizing factor
occurs on both sides because the sum of the exponents is one. -/
theorem Body.uniform_logConcave (G : Body d) (hBM : BrunnMinkowski)
    (A B : Set (Point d)) (hA : IsCompact A) (hB : IsCompact B)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    G.uniform A ^ a * G.uniform B ^ b ≤
      G.uniform {z | ∃ x ∈ A, ∃ y ∈ B, z = a • x + b • y} := by
  rw [G.uniform_apply, G.uniform_apply, G.uniform_apply,
    ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg a b ha.le hb.le, hab, ENNReal.rpow_one]
  refine mul_le_mul_of_nonneg_left ((hBM.compact _ _ (hA.inter G.compact)
    (hB.inter G.compact) a b ha hb hab).trans (measure_mono ?_)) bot_le
  rintro _ ⟨x, ⟨hx, hxG⟩, y, ⟨hy, hyG⟩, rfl⟩
  exact ⟨⟨x, hx, y, hy, rfl⟩, G.convex hxG hyG ha.le hb.le hab⟩

/-- Uniform probability on an unconditional body as a log-concave law. -/
def Body.asLaw (G : Body d) (hBM : BrunnMinkowski) : Law d where
  μ := G.uniform
  probability := G.uniform_probability
  signs ε A _ := G.uniform_signs ε A
  logConcave A B hA _ hB _ θ hθ hθ' :=
    G.uniform_logConcave hBM A B hA hB (1 - θ) θ (sub_pos.mpr hθ') hθ (sub_add_cancel _ _)

@[simp] theorem Body.asLaw_μ (G : Body d) (hBM : BrunnMinkowski) :
    (G.asLaw hBM).μ = G.uniform := rfl

/-- The implication from Theorem 1.2 to Theorem 1.1 preserves Cₚ. -/
theorem body_of_law (hBM : BrunnMinkowski) (h : LawTheorem) : BodyTheorem := by
  intro p hp
  obtain ⟨C, hC, hbound⟩ := h p hp
  exact ⟨C, hC, fun d hd G => hbound d hd (G.asLaw hBM)⟩

end Unconditional
