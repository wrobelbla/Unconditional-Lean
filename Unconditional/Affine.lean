module

public import Unconditional.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

/-! Affine changes of variables for the averages in §1. -/

namespace Unconditional
open MeasureTheory

variable {d : ℕ}

/-- For every fixed centre and nonzero scale, the affine pullback
belongs to the same Lebesgue space on the integration variable. -/
theorem affine_memLp {q : ENNReal} {f : Point d → ℂ}
    (hf : MemLp f q volume) (x : Point d) {t : ℝ} (ht : t ≠ 0) :
    MemLp (fun y => f (x - t • y)) q volume := by
  let g := fun y => f (x + y)
  have hg : MemLp g q volume :=
    hf.comp_measurePreserving (measurePreserving_add_left volume x)
  have hm : MemLp g q (Measure.map (fun y : Point d => (-t) • y) volume) := by
    rw [Measure.map_addHaar_smul volume (neg_ne_zero.mpr ht)]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have ha : Measurable (fun y : Point d => (-t) • y) :=
    by fun_prop
  simpa only [Function.comp_def, g, neg_smul, sub_eq_add_neg] using
    hm.comp_of_map ha.aemeasurable

/-- Bounded probability densities give integrability at every centre
and scale. The domination by M does not need measurability of ρ. -/
theorem affine_integrable {p M : ℝ} (f : Point d → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hp : 1 < p) (ρ : Point d → ℝ) (_hm : Measurable ρ) (hM : ∀ y, ρ y ≤ M)
    (hprob : IsProbabilityMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρ y))))
    (x : Point d) (t : ℝ) (ht : 0 < t) :
    AEStronglyMeasurable (fun y => f (x - t • y)) volume ∧
    Integrable (fun y => f (x - t • y)) (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) := by
  have ha := affine_memLp hf x ht.ne'
  have hdom : volume.withDensity (fun y => ENNReal.ofReal (ρ y)) ≤
      ENNReal.ofReal M • (volume : Measure (Point d)) := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall (fun y => ENNReal.ofReal_le_ofReal (hM y)))
  exact ⟨ha.aestronglyMeasurable, (ha.of_measure_le_smul ENNReal.ofReal_ne_top hdom).integrable
    (ENNReal.one_le_ofReal.mpr hp.le)⟩

end Unconditional
