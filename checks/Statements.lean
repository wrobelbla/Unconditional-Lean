module

import Unconditional

/- Review statement types alongside the complete list of axioms. -/

-- A type check prevents a conditional declaration from passing merely
-- because the unproved mathematical hypotheses are explicit arguments.
example : Article.Theorem11 ∧ Article.Theorem12 := Unconditional.main
example : Unconditional.BodyTheorem ∧ Unconditional.LawTheorem := PilotLean.Check.result
example : ∀ p : ℝ, 1 < p → Article.bodies p = Article.laws p :=
  fun _ hp => PaperCheck.sharpEquality hp

#print Article.CB
#print Article.LM
#print Article.opNorm
#print Article.bodies
#print Article.laws
#print Article.Theorem11
#print Article.Theorem12
#print Article.maximalG
#print Article.maximalμ

#check Unconditional.main
#print axioms Unconditional.main
#check Unconditional.theorem11
#print axioms Unconditional.theorem11
#check Unconditional.theorem12
#print axioms Unconditional.theorem12
#check PaperCheck.joint
#print axioms PaperCheck.joint
#check PaperCheck.fixed11
#print axioms PaperCheck.fixed11
#check PaperCheck.fixed12
#print axioms PaperCheck.fixed12
#check PaperCheck.equivalent11
#print axioms PaperCheck.equivalent11
#check PaperCheck.equivalent12
#print axioms PaperCheck.equivalent12
#check PaperCheck.common
#print axioms PaperCheck.common
#check PaperCheck.sharpEquality
#print axioms PaperCheck.sharpEquality
#check PaperCheck.sameConstant
#print axioms PaperCheck.sameConstant
#check PaperCheck.integrals11
#print axioms PaperCheck.integrals11
#check PaperCheck.integrals12
#print axioms PaperCheck.integrals12
#check PaperCheck.inputs12
#print axioms PaperCheck.inputs12
#check PaperCheck.congr11
#print axioms PaperCheck.congr11
#check PaperCheck.congr12
#print axioms PaperCheck.congr12
#check PaperCheck.output11
#print axioms PaperCheck.output11
#check PaperCheck.output12
#print axioms PaperCheck.output12
#check Compare.bodies_exact
#print axioms Compare.bodies_exact
#check Compare.laws_exact
#print axioms Compare.laws_exact
#check Compare.product_volume
#print axioms Compare.product_volume
#check Compare.borel_sets
#print axioms Compare.borel_sets
#check ExceptionalPoint.pointwise_warning
#print axioms ExceptionalPoint.pointwise_warning
#check PilotLean.Check.result
#print axioms PilotLean.Check.result
#check PilotLean.Check.body_expanded
#print axioms PilotLean.Check.body_expanded
#check PilotLean.Check.law_expanded
#print axioms PilotLean.Check.law_expanded
#check Unconditional.Diagonal.lemma21
#print axioms Unconditional.Diagonal.lemma21
#check PaperCheck.prop22
#print axioms PaperCheck.prop22
#check PaperCheck.prop23
#print axioms PaperCheck.prop23
#check PilotLean.Check.fourier
#print axioms PilotLean.Check.fourier
#check PaperCheck.prop32
#print axioms PaperCheck.prop32
#check PaperCheck.prop33
#print axioms PaperCheck.prop33
#check PilotLean.Check.first
#print axioms PilotLean.Check.first
#check PilotLean.Check.full
#print axioms PilotLean.Check.full
#check PaperCheck.Six.lemma61
#print axioms PaperCheck.Six.lemma61
#check PaperCheck.Six.dual_norm
#print axioms PaperCheck.Six.dual_norm
#check PaperCheck.Six.corollary62
#print axioms PaperCheck.Six.corollary62
#check PaperCheck.Six.orderOneTwo
#print axioms PaperCheck.Six.orderOneTwo
#check PaperCheck.Six.orderOne
#print axioms PaperCheck.Six.orderOne
#check Paper45.lemma41
#print axioms Paper45.lemma41
#check Paper45.lemma42
#print axioms Paper45.lemma42
#check Paper45.theorem43
#print axioms Paper45.theorem43
#check Paper45.theorem51
#print axioms Paper45.theorem51
#check Paper45.lemma52
#print axioms Paper45.lemma52
#check Paper45.lemma53
#print axioms Paper45.lemma53
#check Paper45.lemma54
#print axioms Paper45.lemma54
#check Paper45.corollary55_smoothing
#print axioms Paper45.corollary55_smoothing
#check Paper45.corollary55_heat
#print axioms Paper45.corollary55_heat
#check Paper45.corollary55
#print axioms Paper45.corollary55
#check Paper45.lemma56
#print axioms Paper45.lemma56
#check PaperCheck.prekopaLeindler
#print axioms PaperCheck.prekopaLeindler
#check PaperCheck.PL.extended
#print axioms PaperCheck.PL.extended
#check Paper45.projection_lower
#print axioms Paper45.projection_lower
#check Paper45.projection_upper
#print axioms Paper45.projection_upper
#check PaperCheck.PL.essential
#print axioms PaperCheck.PL.essential
#check PaperCheck.prekopaLeindler_ae
#print axioms PaperCheck.prekopaLeindler_ae
#check PaperCheck.PL.brunnMinkowski
#print axioms PaperCheck.PL.brunnMinkowski
#check PaperCheck.PL.marginal
#print axioms PaperCheck.PL.marginal
#check PaperCheck.PL.convolution
#print axioms PaperCheck.PL.convolution
