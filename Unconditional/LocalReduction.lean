module

public import Unconditional.LocalEstimates

@[expose] public section

/-! The three changes of exponent in the local argument are explicit.
The multiplier at r controls the regularized averages at q. Interpolation
gives summable differences at u. The global bound is taken at p > u. -/
noncomputable section
namespace Unconditional.Reduction
open MeasureTheory Filter
open scoped ENNReal Topology

theorem increment_bound {i : Index} {q B a : ℝ} (hq : 1 ≤ q) (hB : 0 < B) (ha : 1 ≤ a)
    (H : ∀ j : ℕ, ScaleBound i (cut (heatScale i j)) q (B * a ^ j)) (j : ℕ) :
    ScaleBound i (windowIncrement i j) q (2 * B * a ^ j) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  intro f hf S
  obtain ⟨g, hg, ng, dg⟩ := H j f hf S
  cases j with
  | zero =>
    refine ⟨g, hg, ng.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le),
      dg⟩
    simp only [pow_zero, mul_one]
    linarith
  | succ n =>
    obtain ⟨h, hh, nh, dh⟩ := H n f hf S
    refine ⟨g+h, hg.add hh, ?_, ?_⟩
    · refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq)).trans
        ((add_le_add ng nh).trans ?_)
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      have hn : B * a ^ n ≤ B * a ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Nat.le_succ n)) hB.le
      linarith
    · filter_upwards [dg, dh] with x hx hy
      intro r
      have he : windowIncrement i (n+1) f (r.val : ℝ) x =
          cut (heatScale i (n+1)) f (r.val : ℝ) x - cut (heatScale i n) f (r.val : ℝ) x := by
        by_cases ht : 1 ≤ (r.val:ℝ) ∧ (r.val:ℝ) ≤ 2 <;>
          simp [windowIncrement, cut, heatIncrement, increment, ht]
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (hx r) (hy r))

private theorem scale_constant {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (θ ε : ℝ) (j : ℕ) :
    (A * ((2:ℝ) ^ (-(1:ℝ)/2)) ^ j) ^ (1-θ) * (2 * B * ((2:ℝ) ^ ε) ^ j) ^ θ =
      (A ^ (1-θ) * (2*B) ^ θ) * ((2:ℝ) ^ (-(1-θ)/2 + θ*ε)) ^ j := by
  rw [Real.mul_rpow hA.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    mul_mul_mul_comm, ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  ring

theorem dyadic_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Index, Symmetric a b i.G.uniform)
    (h : ClassicalEstimates) (hi : FiniteRieszThorin)
    {F : Operators} (hs : Symbols F) (hg : Growth F)
    (p q θ : ℝ) (hq : 1 < q) (hqp : q < p) (hp₂ : p < 2) (hθ : 0 < θ) (hθ' : θ < 1)
    (heq : 1 / p = (1 - θ) / 2 + θ / q) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ i : Index,
      ∀ f : Point i.d → ℂ, MemLp f (ENNReal.ofReal p) volume → ∀ S : Finset ℚ,
        ∃ g : ℕ → Point i.d → ℝ,
          (∀ j, AEStronglyMeasurable (g j) volume) ∧
          (∀ j, eLpNorm (g j) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (K * ((2 : ℝ) ^ (-(1 - θ) / 2 + θ * ε)) ^ j) *
              eLpNorm f (ENNReal.ofReal p) volume) ∧
          ∀ᵐ x ∂volume, ∀ r : Radii S, ∀ j, ‖windowIncrement i j f (r.val : ℝ) x‖ ≤ g j x := by
  obtain ⟨A, hA, H⟩ := h.almost a b ha hb
  obtain ⟨B, hB, H'⟩ := smoothed ha hb hn h hs hg q hq (hqp.trans hp₂) ε hε
  refine ⟨A ^ (1-θ) * (2*B) ^ θ, by positivity, ?_⟩
  intro i f hf S
  have hinc := increment_bound hq.le hB (Real.one_le_rpow (by norm_num) hε.le) (H' i)
  have hk (j : ℕ) := window_interpolation hi p q θ hq hqp hp₂ hθ hθ' heq i j _ _
    (by positivity) (by positivity) (H i.d i.hd _ (hn i) j) (hinc j) f hf S
  simp_rw [scale_constant hA hB] at hk
  choose g hm hn hd using hk
  refine ⟨g, hm, hn, ?_⟩
  filter_upwards [ae_all_iff.mpr hd] with x hx
  exact fun r j => hx j r

theorem local_estimate {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hnorm : ∀ i : Index, Symmetric a c i.G.uniform)
    (h : ClassicalEstimates) (hi : FiniteRieszThorin)
    {F : Operators} (hs : Symbols F) (hg : Growth F)
    (p : ℝ) (hp : 1 < p) (hp₂ : p < 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ i : Index, onWindow i.G.uniform p A := by
  obtain ⟨q, θ, hq, hqp, hθ, hθ', heq, _⟩ := interpolation_parameters hp hp₂
  let ε := (1 - θ) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr hθ') (by norm_num)
  let b := (2 : ℝ) ^ (-(1 - θ) / 2 + θ * ε)
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb' : b < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    have hθε := mul_lt_of_lt_one_left he hθ'
    dsimp [ε] at hθε ⊢
    linarith
  obtain ⟨A, hA, H⟩ := dyadic_bounds ha hc hnorm h hi hs hg p q θ hq hqp hp₂ hθ hθ' heq
    ε he
  refine ⟨A * (1 - b)⁻¹, mul_pos hA (inv_pos.mpr (sub_pos.mpr hb')), ?_⟩
  intro i f hf S
  obtain ⟨g, hm, hn, hdom⟩ := H i f hf S
  apply dyadic_summation hp.le hA.le hb.le hb' (eLpNorm f (ENNReal.ofReal p) volume)
    g hm hn (fun (r : Radii S) x n => cut (heatScale i n) f (r.val : ℝ) x)
    (fun r x => cut (avg i.G.uniform) f (r.val : ℝ) x)
  · intro r
    by_cases ht : 1 ≤ (r.val : ℝ) ∧ (r.val : ℝ) ≤ 2
    · simpa only [cut, ite_eq_left ht] using i.G.measurable_avg_of_ae hf.aestronglyMeasurable r.property.2
    · simp only [cut, ite_eq_right ht]
      exact measurable_const
  · intro r x
    by_cases ht : 1 ≤ (r.val:ℝ) ∧ (r.val:ℝ) ≤ 2
    · simp only [cut, ite_eq_left ht]
      exact tendsto_smoothAvg i.G (scoreMeasure i.d 1) hp f hf r.property.2 x
    · simp only [cut, ite_eq_right ht]
      exact tendsto_const_nhds
  · filter_upwards [hdom] with x hx
    intro r j
    have e : increment (fun n => cut (heatScale i n) f (r.val:ℝ) x) j =
        windowIncrement i j f (r.val:ℝ) x := by
      by_cases ht : 1 ≤ (r.val:ℝ) ∧ (r.val:ℝ) ≤ 2 <;> cases j <;>
        simp [cut, windowIncrement, heatIncrement, increment, ht]
    rw [e]
    exact hx r j

theorem body_of_growth (hgeo : GeometricTheorems) (h : ClassicalEstimates)
    (hi : FiniteRieszThorin) {F : Operators} (hs : Symbols F) (hg : Growth F) :
    BodyTheorem := by
  obtain ⟨a,b,ha,hb,hn⟩ := normalized hgeo
  apply bodyTheorem_of_below_two (fun _ _ G _ hp _ hf =>
    (G.measurable_maximal (ENNReal.one_le_ofReal.mpr hp.le) hf).aestronglyMeasurable)
  intro p hp hp₂
  obtain ⟨u,_,hu,hup,_⟩ := interpolation_parameters hp hp₂
  obtain ⟨A,hA,hlocal⟩ := local_estimate ha hb hn h hi hs hg u hu (hup.trans hp₂)
  obtain ⟨C,hC,H⟩ := h.globalize a b u p A ha hb hu hup hp₂ hA
  refine ⟨C,hC,?_⟩
  intro d hd G
  obtain ⟨G',e,he,hG'⟩ := G.exists_isotropic hd
  let i : Index := ⟨d,hd,G',hG'⟩
  exact (G.strongBound_iff_image G' e he).mpr (H d hd _ (hn i) (hlocal i))

end Unconditional.Reduction
