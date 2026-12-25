module

public import Unconditional.PiPlancherelKernel

@[expose] public section

/-! The L² estimate for finite columns, including density, dimension-free
constants and the change between Euclidean and function coordinates. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap ENNReal RealInnerProductSpace

variable {d : ℕ} {T : Rep} {ι : Type} [Fintype ι]

private theorem index2 : lpIndex 2 = 2 := by rw [lpIndex_eq (by norm_num), ENNReal.ofReal_ofNat]

private theorem norm_sq_integral {α V : Type} [MeasureSpace α] [NormedAddCommGroup V]
    (a : Lp V (lpIndex 2) (volume : Measure α)) :
    ‖a‖ ^ 2 = ∫ x, ‖a x‖ ^ 2 := by
  have ha := Lp.memLp a
  rw [Lp.norm_def, ha.eLpNorm_eq_integral_rpow_norm (by rw [index2]; norm_num)
    (by rw [index2]; norm_num)]
  rw [show (lpIndex 2).toReal = 2 by rw [index2]; norm_num]
  simp only [Real.rpow_two, ← one_div (2:ℝ), ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

private theorem vector_sq_norm (a : ι → X d 2) :
    ‖vectorLp a‖^2 = ∑ i, ‖a i‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun x => ‖a i x‖ ^ 2) := by
    have hh : MemLp (a i : Point d → ℂ) 2 volume := by
      rw [← index2]
      exact Lp.memLp (a i)
    exact hh.norm.integrable_sq
  rw [norm_sq_integral]
  simp_rw [norm_sq_integral (a _)]
  rw [← integral_finsetSum univ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [(asVector_memLp a).coeFn_toLp] with x hx
  change ‖((asVector_memLp a).toLp _) x‖^2 = _
  rw [hx, EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
  rfl

private theorem toEu_sq_norm (a : X d 2) (g : Euclid d → ℂ)
    (hg : Continuous g) (ha : ⇑a =ᵐ[volume] g ∘ toEu d) :
    ‖a‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 := by
  rw [norm_sq_integral, ← (euMP d).map_eq, integral_map (euMP d).measurable.aemeasurable
    (hg.norm.fun_pow 2).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [hx]
  rfl

private theorem energy (h : KernelAction T) (s : Finset (Fin d)) (m : Arr d)
    {K : ℝ} (hK : 0 < K) (hm : ∀ i ∈ s, FiniteSymbol (m i))
    (hbound : ∀ ξ, ∑ i ∈ s, ‖m i ξ‖ ^ 2 ≤ K ^ 2)
    (f : 𝓢(Euclid d, ℂ)) (a : X d 2) (ha : ⇑a =ᵐ[volume] f ∘ toEu d) :
    ∑ i ∈ s, ‖T d 2 (m i) a‖ ^ 2 ≤ (K * ‖a‖) ^ 2 := by
  have hf : Integrable (𝓕 (f : Euclid d → ℂ)) := (SchwartzMap.fourierTransformCLM ℂ f).integrable
  have hf' : MemLp (𝓕 (f : Euclid d → ℂ)) 2 volume := by
    simpa only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe] using
      (SchwartzMap.fourierTransformCLM ℂ f).memLp 2 volume
  let G (i : Fin d) (ξ : Euclid d) := ‖m i (toPt d ξ)‖ ^ 2 * ‖𝓕 (f : Euclid d → ℂ) ξ‖ ^ 2
  have hi (i : Fin d) (his : i ∈ s) :
      ‖T d 2 (m i) a‖^2 = (∫ ξ, G i ξ) ∧ Integrable (G i) := by
    obtain ⟨g,hg,hig,hea,he⟩ := symbol_on_test h (finite_in_kernelSpan (hm i his)) f a ha
    have hb (ξ : Euclid d) : ‖𝓕 g ξ‖ ≤ K * ‖𝓕 (f : Euclid d → ℂ) ξ‖ := by
      rw [he, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact le_of_sq_le_sq ((single_le_sum (f := fun j => ‖m j (toPt d ξ)‖ ^ 2)
        (fun _ _ => sq_nonneg _) his).trans (hbound _)) hK.le
    have hc : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous (L := innerₗ (Euclid d))
        Real.continuous_fourierChar continuous_inner hig
    have hgi := (hf.norm.const_mul K).mono' hc.aestronglyMeasurable (ae_of_all _ hb)
    have hg2 := hf'.of_le_mul hc.aestronglyMeasurable (ae_of_all _ hb)
    have hid : G i = (fun ξ => ‖𝓕 g ξ‖ ^ 2) := by
      funext ξ
      rw [he, norm_mul, mul_pow]
    rw [hid, toEu_sq_norm _ g hg hea, fourier_square_integral hg hig hgi]
    exact ⟨rfl, hg2.norm.integrable_sq⟩
  rw [sum_congr rfl (fun i hi' => (hi i hi').1),
    ← integral_finsetSum s (fun i hi' => (hi i hi').2), mul_pow,
    toEu_sq_norm a f f.continuous ha, ← fourier_square_integral f.continuous f.integrable hf,
    ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun i hi' => (hi i hi').2))
    (hf'.norm.integrable_sq.const_mul _)
  intro ξ
  dsimp only [G]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hbound _) (sq_nonneg _)

theorem column_plancherel (h : KernelAction T) : ColumnPlancherel T := by
  intro d s m K hK hm hbound f
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK.le (norm_nonneg _)), vector_sq_norm,
    univ_eq_attach, sum_attach s (fun i => ‖T d 2 (m i) f‖ ^ 2)]
  let W := Lp ℂ 2 (volume : Measure (Euclid d))
  have hs : ∃ lift : W → X d 2, Continuous lift ∧
      (∀ g : W, ⇑(lift g) =ᵐ[volume] g ∘ toEu d) ∧ ∃ y : W, ⇑y =ᵐ[volume] f ∘ toPt d := by
    have hh (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p = 2)
        (a : Lp ℂ p (volume : Measure (Point d))) :
        ∃ lift : W → Lp ℂ p (volume : Measure (Point d)), Continuous lift ∧
          (∀ g : W, ⇑(lift g) =ᵐ[volume] g ∘ toEu d) ∧ ∃ y : W, ⇑y =ᵐ[volume] a ∘ toPt d := by
      subst p
      refine ⟨Lp.compMeasurePreserving _ (euMP d), ?_, fun g =>
        Lp.coeFn_compMeasurePreserving g (euMP d),
        Lp.compMeasurePreserving _ (ptMP d) a, Lp.coeFn_compMeasurePreserving a (ptMP d)⟩
      exact (Lp.isometry_compMeasurePreserving (E := ℂ) (p := (2 : ℝ≥0∞)) (euMP d)).continuous
    exact hh _ index2 f
  obtain ⟨lift, lift_cont, lift_ae, y, hy⟩ := hs
  have hy' : lift y = f := by
    apply Lp.ext
    exact (lift_ae y).trans ((euMP d).quasiMeasurePreserving.ae_eq_comp hy)
  rw [← hy']
  refine (schwartz_dense_two (V := Euclid d)).induction_on y ?_ ?_
  · exact isClosed_le (continuous_finsetSum s fun i _ =>
      ((T d 2 (m i)).continuous.comp lift_cont).norm.pow 2)
      ((continuous_const.mul lift_cont.norm).pow 2)
  intro g
  exact energy h s m hK hm hbound g _ ((lift_ae _).trans
    ((euMP d).quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2 volume)))

end Unconditional.ColumnCalc
