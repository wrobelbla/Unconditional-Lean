module

public import Unconditional.Weighted
public import Unconditional.Kernel

@[expose] public section

/-!
# Long sections in Lemma 5.3

Fix a point `x` and a coordinate `i`. In the projected formulation `z`
parametrizes the hyperplane orthogonal to that coordinate, `g z` is the
half-length of the section, and `F z y` stands for `f (x - z - y • eᵢ)`.
The integrability assumptions below are for changes of order in Bochner
integrals. The outer probability or convolution estimate is not assumed.
-/

noncomputable section
namespace Unconditional
open Filter MeasureTheory Set

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {g : Z → ℝ} {F : Z → ℝ → ℂ} {M r h t : ℝ}

/-- The weighted trace at one of the endpoints, with the smoothing kernel. -/
def endpointTerm (g : Z → ℝ) (F : Z → ℝ → ℂ) (r t ε y : ℝ) (z : Z) : ℝ :=
  ‖F z (y - ε * g z)‖ ^ r * varphi t y * min (g z) 1

/-- Integrating the input along a whole section. -/
def sectionTerm (g : Z → ℝ) (F : Z → ℝ → ℂ) (r t : ℝ) (z : Z) (y : ℝ) : ℝ :=
  varphi t y * ∫ s in Icc (-(g z)) (g z), ‖F z (y + s)‖ ^ r

/-- Absolute integrability for the traces and for the two changes of variables
in the kernel comparison. -/
structure TraceConditions (ν : Measure Z) (g : Z → ℝ) (F : Z → ℝ → ℂ) (r t h : ℝ) : Prop where
  measurable : ∀ ε : ℝ, ε = -1 ∨ ε = 1 → ∀ y : ℝ,
    Measurable (fun z => F z (y - ε * g z))
  trace : ∀ ε : ℝ, ε = -1 ∨ ε = 1 → ∀ y : ℝ,
    IntegrableOn (fun z => ‖F z (y - ε * g z)‖ ^ r * min (g z) 1) {z | h ≤ g z} ν
  endpoint : ∀ ε : ℝ, ε = -1 ∨ ε = 1 →
    Integrable (Function.uncurry (endpointTerm g F r t ε))
      (volume.prod (ν.restrict {z | h ≤ g z}))
  bodyIntegral : Integrable (Function.uncurry (sectionTerm g F r t)) (ν.prod volume)
  shift₁ : ∀ z, Integrable (fun p : ℝ × ℝ => ‖F z p.1‖ ^ r * varphi t (p.1 - p.2))
    (volume.prod (volume.restrict (Icc (-(g z)) (g z))))
  shift₂ : ∀ z, Integrable (fun p : ℝ × ℝ => varphi t p.1 * ‖F z (p.1 + p.2)‖ ^ r)
    (volume.prod (volume.restrict (Icc (-(g z)) (g z))))

/-- After applying Hölder, one can sum the kernel comparison over the
projection and extend the nonnegative majorant to all sections. -/
theorem endpoint_to_section (hn : ∀ z, 0 ≤ g z)
    (ht : 0 < t) (ht' : t ≤ 1) (H : TraceConditions ν g F r t h)
    {ε : ℝ} (he : ε = -1 ∨ ε = 1) :
    (∫ y : ℝ, ∫ z in {z | h ≤ g z}, endpointTerm g F r t ε y z ∂ν) ≤
      (9 / t) * ∫ y : ℝ, ∫ z, sectionTerm g F r t z y ∂ν := by
  have hn' : ∀ z, 0 ≤ ∫ y, sectionTerm g F r t z y :=
    fun z => integral_nonneg fun y => mul_nonneg (varphi_nonneg ht y)
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have he' : ∀ y z, 0 ≤ endpointTerm g F r t ε y z :=
    fun y z => mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (varphi_nonneg ht y))
      (le_min (hn z) zero_le_one)
  rw [integral_integral_swap (H.endpoint ε he), ← integral_integral_swap H.bodyIntegral]
  have hi : Integrable (fun z => ∫ y, sectionTerm g F r t z y) ν := H.bodyIntegral.integral_prod_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := {z | h ≤ g z}) hi (Eventually.of_forall hn')) (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.integrableOn.const_mul _) ?_
  · exact Eventually.of_forall fun z => integral_nonneg fun y => he' y z
  · exact Eventually.of_forall fun z =>
      integral_endpoint_fubini (hn z) ht ht' he (fun y => ‖F z y‖ ^ r)
        (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (H.shift₁ z) (H.shift₂ z)

/-- Projected form of Lemma 5.3 with explicit bound. The two traces are
integrated against the same restricted projection measure. On the right
`sectionTerm` integrates over all points of a section. -/
theorem long_section_estimate (hm : Measurable g) (hi : Integrable g ν)
    (hn : ∀ z, 0 ≤ g z) (hu : 2 * (∫ z, g z ∂ν) = 1)
    (hl : SectionLogConcave (sectionTail ν g))
    (hM : ν.real univ ≤ M) (hr : 2 ≤ r) (hh : 0 < h) (hh' : h ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (H : TraceConditions ν g F r t h) :
    (∫ y : ℝ, ‖(∫ z in {z | h ≤ g z}, F z (y - g z) ∂ν) -
        (∫ z in {z | h ≤ g z}, F z (y + g z) ∂ν)‖ ^ r * varphi t y) ≤
      (2 ^ r * sectionWeightFactor M r h) * (18 / t) *
        ∫ y : ℝ, ∫ z, sectionTerm g F r t z y ∂ν := by
  let E := fun ε y => ∫ z in {z | h ≤ g z}, endpointTerm g F r t ε y z ∂ν
  have hE (ε y : ℝ) : E ε y =
      (∫ z in {z | h ≤ g z}, ‖F z (y - ε * g z)‖ ^ r * min (g z) 1 ∂ν) * varphi t y := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    unfold endpointTerm
    ring
  have hI : Integrable (E 1) := (H.endpoint 1 (.inr rfl)).integral_prod_left
  have hJ : Integrable (E (-1)) := (H.endpoint (-1) (.inl rfl)).integral_prod_left
  have hD : 0 ≤ sectionWeightFactor M r h :=
    (Real.rpow_nonneg (integral_nonneg fun z =>
      Real.rpow_nonneg (le_min (hn z) zero_le_one) _) _).trans
      (inverse_weight_moment hm hi hn hu hl hM hr hh hh').2
  have hC : 0 ≤ (2 : ℝ) ^ r * sectionWeightFactor M r h :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) hD
  calc
    _ ≤ ∫ y : ℝ, (2 ^ r * sectionWeightFactor M r h) * (E 1 y + E (-1) y) := by
      refine integral_mono_of_nonneg ?_ ((hI.add hJ).const_mul _) ?_
      · exact Eventually.of_forall fun y =>
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (varphi_nonneg ht y)
      · refine Eventually.of_forall fun y => ?_
        change _ ≤ (2 ^ r * sectionWeightFactor M r h) * (E 1 y + E (-1) y)
        rw [hE, hE, ← add_mul, ← mul_assoc]
        have hs := signed_section_holder hm hi hn hu hl hM hr hh hh'
          (H.measurable 1 (.inr rfl) y) (H.measurable (-1) (.inl rfl) y)
          (H.trace 1 (.inr rfl) y) (H.trace (-1) (.inl rfl) y)
        simpa only [one_mul, neg_one_mul, sub_neg_eq_add] using
          mul_le_mul_of_nonneg_right hs (varphi_nonneg ht y)
    _ = (2 ^ r * sectionWeightFactor M r h) * ((∫ y, E 1 y) + ∫ y, E (-1) y) := by
      rw [integral_const_mul, integral_add hI hJ]
    _ ≤ _ := by
      have hp := endpoint_to_section hn ht ht' H (ε := 1) (.inr rfl)
      have hm' := endpoint_to_section hn ht ht' H (ε := -1) (.inl rfl)
      refine (mul_le_mul_of_nonneg_left (add_le_add hp hm') hC).trans_eq ?_
      ring

end Unconditional
