module

public import Unconditional.SupportUpper
public import Unconditional.ContractHeat

@[expose] public section

/-! The volume-one lower bound for the isotropic scale follows by
integrating the tangent inequality 1 + t ≤ exp t. This argument uses
the normalization of the product Gaussian but no geometric inputs. -/
noncomputable section
namespace Unconditional
open MeasureTheory Real
open scoped ENNReal

set_option maxHeartbeats 600000 in
theorem scale_lower : IsotropicScaleLower ((Real.sqrt (2*Real.pi*Real.exp 1))⁻¹) := by
  intro d hd G hv σ hσ hcov
  let μ : Measure (Point d) := volume.restrict G.carrier
  have : IsProbabilityMeasure μ := ⟨by simp [μ,hv]⟩
  let S (x : Point d) := ∑ i, x i ^ 2
  let T (x : Point d) := (d:ℝ) * (1/2) - π * exp 1 * S x
  have hs : Continuous S := by unfold S; fun_prop
  have ht : Continuous T := by unfold T; fun_prop
  have hi : Integrable T μ := ht.continuousOn.integrableOn_compact G.compact
  have he : Integrable (fun x => exp (T x)) μ :=
    (Real.continuous_exp.comp ht).continuousOn.integrableOn_compact G.compact
  have hgauss (x : Point d) : exp (T x) =
      exp (1/2)^d * exp (-π * exp (1/2)^2 * ∑ i, x i ^ 2) := by
    have hh : exp (1/2)^2 = exp 1 := by rw [sq, ← exp_add]; norm_num
    rw [hh, ← exp_nat_mul, ← exp_add]
    unfold T S
    congr 1
    ring
  have hb : (∫ x, exp (T x) ∂μ) ≤ 1 := by
    have hm := prob_le_one (μ := scoreMeasure d (exp (1/2))) (s := G.carrier)
    rw [DoubleSum.score_density _ (exp_pos _), withDensity_apply _ G.compact.measurableSet] at hm
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun x => (exp_pos _).le), ENNReal.ofReal_one]
    simp_rw [hgauss]
    exact hm
  have hj : (∫ x, T x ∂μ) ≤ 0 := by
    have hh := (integral_mono (hi.add (integrable_const (1:ℝ))) he
      (show (fun x => T x + 1) ≤ (fun x => exp (T x)) from fun x => add_one_le_exp _)).trans hb
    simp only [Pi.add_apply] at hh
    rw [integral_add hi (integrable_const _)] at hh
    simpa using hh
  have hInt (i : Fin d) : Integrable (fun x : Point d => x i ^ 2) μ :=
    ((continuous_apply i).fun_pow 2).continuousOn.integrableOn_compact G.compact
  have hmoment : (∫ x, S x ∂μ) = (d:ℝ) * σ ^ 2 := by
    rw [show S = fun x : Point d => ∑ i, x i ^ 2 from rfl,
      integral_finsetSum (Finset.univ : Finset (Fin d)) (μ := μ) (f := fun i (x : Point d) => x i ^ 2)
        (fun i _ => hInt i)]
    have hi' (i : Fin d) : (∫ x : Point d, x i ^ 2 ∂μ) = σ^2 :=
      scalarCovariance_coord hcov i
    change (∑ i : Fin d, (∫ x : Point d, x i ^ 2 ∂μ)) = (d:ℝ) * σ ^ 2
    simp [hi']
  have hiS : Integrable S μ := hs.continuousOn.integrableOn_compact G.compact
  unfold T at hj
  rw [integral_sub (integrable_const _) (hiS.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, hmoment] at hj
  have hpos : (0:ℝ) < d := by exact_mod_cast hd
  have hmul : 1 ≤ 2 * π * exp 1 * σ ^ 2 := by
    apply le_of_mul_le_mul_left _ hpos
    nlinarith
  apply le_of_sq_le_sq _ hσ.le
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr hmul

end Unconditional
