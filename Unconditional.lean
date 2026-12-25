module

public import Unconditional.Supplement.Convolution
public import Unconditional.Supplement.Essential
public import Unconditional.Supplement.ProjectionBound
public import Unconditional.Statement.Section6
public import Unconditional.Statement.Section123

@[expose] public section

/-! Dimension-free maximal operators for unconditional bodies and laws.
Theorems 1.1 and 1.2 in the operator norm formulation of the article. -/

namespace Unconditional

theorem theorem11 : Article.Theorem11 := PaperCheck.thm11
theorem theorem12 : Article.Theorem12 := PaperCheck.thm12
theorem main : Article.Theorem11 ∧ Article.Theorem12 := PaperCheck.joint

end Unconditional
