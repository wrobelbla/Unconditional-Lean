module

public import Unconditional.Operators
public import Unconditional.TestBound

@[expose] public section

/-! Binding the geometric Fourier estimate to the actual L² operator norm. -/
noncomputable section
namespace Unconditional

theorem firstL2_of_decay (h : FourierDecay) : FirstL2 := by
  obtain ⟨C, c, hC, hc, hdec⟩ := h
  intro N _
  have hn : 0 < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  refine ⟨C * (N.factorial : ℝ) * (Real.pi / c) ^ N, by positivity, ?_⟩
  intro i R u hR hu hNu T hT
  rw [← mul_assoc]
  exact first_operator_norm i.G N (zero_lt_one.trans_le hR) hu.le hNu hC.le hc
    (hdec i.d i.hd i.G i.iso) T hT

theorem firstL2_of_distribution (D : ℝ) (hD : 0 < D) (h : DistributionBounds D) :
    FirstL2 :=
  firstL2_of_decay (uniform_multiplier_decay D hD h)

end Unconditional
