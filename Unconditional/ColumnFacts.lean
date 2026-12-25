module

public import Unconditional.ColumnSymbols
public import Unconditional.Linear

@[expose] public section

/-! Classical multiplier and convolution facts used in §6.
The symbol map is only evaluated on finite convolutions and their linear span.
Linearity outside that span can be obtained by extending a Hamel basis. -/
noncomputable section
namespace Unconditional.ColumnCalc
open MeasureTheory Finset
open scoped ENNReal

def grad {d : ℕ} (a : Sym d) : Arr d := fun j ξ => ↑(2*Real.pi*ξ j) * Complex.I * a ξ

def Weighted {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : Ω → Point d) (b : Ω → ℂ) (m : Sym d) : Prop :=
  ∀ ξ : Point d, (∫ y, b y * Complex.exp (↑(-2 * Real.pi * dot (z y) ξ) * Complex.I) ∂μ) = m ξ

def KernelAction (T : Rep) : Prop :=
  ∀ (d : ℕ) (q : ℝ), 1 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : Ω → Point d) (b : Ω → ℂ) (m : Sym d),
    Measurable z → Integrable b μ → Weighted μ z b m →
    ∀ (f : X d q) (g : Point d → ℂ), (f : Point d → ℂ) =ᵐ[volume] g →
      (T d q m f : Point d → ℂ) =ᵐ[volume] fun x => ∫ y, b y * g (x - z y) ∂μ

/-- The subalgebra operations used with finite convolution kernels. -/
inductive FiniteSymbol {d : ℕ} : Sym d → Prop where
  | kernel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (z : Ω → Point d) (b : Ω → ℂ) (m : Sym d) :
      Measurable z → Integrable b μ → Weighted μ z b m → FiniteSymbol m
  | sub {a b : Sym d} : FiniteSymbol a → FiniteSymbol b → FiniteSymbol (a-b)
  | mul {a b : Sym d} : FiniteSymbol a → FiniteSymbol b → FiniteSymbol (a*b)
  | smul (v : ℝ) {a : Sym d} : FiniteSymbol a → FiniteSymbol (v • a)
  | one : FiniteSymbol 1

def FourierProduct (T : Rep) : Prop :=
  ∀ {d : ℕ} {q : ℝ}, 1 < q → ∀ {m n : Sym d}, FiniteSymbol m → FiniteSymbol n →
    ∀ f, T d q (m*n) f = T d q m (T d q n f)

def ColumnPlancherel (T : Rep) : Prop :=
  ∀ {d : ℕ} (s : Finset (Fin d)) (m : Arr d) {K : ℝ}, 0 < K →
    (∀ j ∈ s, FiniteSymbol (m j)) → (∀ ξ, ∑ j ∈ s, ‖m j ξ‖ ^ 2 ≤ K ^ 2) → V T 2 s m K

def ColumnInterpolation (T : Rep) : Prop :=
  ∀ {d : ℕ} (s : Finset (Fin d)) (m : Arr d), (∀ j ∈ s, FiniteSymbol (m j)) →
    ∀ {q r θ A B : ℝ}, 2 ≤ q → q < r → 0 < θ → θ ≤ 1 →
      1/q = θ/2 + (1-θ)/r → 0 < A → 0 < B →
      V T 2 s m A → V T r s m B → V T q s m (A^θ * B^(1-θ))

/-- The two directions of Stein's Riesz inequality with the normalization
2πiξⱼ of a derivative. Scalar multiplier norms at dual exponents agree
by duality followed by reflection and complex conjugation. -/
def RieszComparison (T : Rep) : Prop :=
  ∀ p q : ℝ, 1 < p → 2 ≤ q → 1/p + 1/q = 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (a : Sym d) (U : MultiplierOp d (lpIndex p)),
      HasSymbol U (fun ξ => ↑(Real.sqrt (∑ j, ξ j ^ 2)) * a ξ) →
      (∀ j, FiniteSymbol (grad a j)) →
      V T q univ (grad a) (C * ‖U‖) ∧ (∀ K : ℝ, V T q univ (grad a) K → ‖U‖ ≤ C * K)

/-- Only uniform, body-independent statements of the Fourier calculus. -/
structure FourierFacts (T : Rep) : Prop where
  action : KernelAction T
  product : FourierProduct T
  plancherel : ColumnPlancherel T
  interpolation : ColumnInterpolation T
  riesz : RieszComparison T

end Unconditional.ColumnCalc
