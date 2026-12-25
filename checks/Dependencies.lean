module

import Lean.Environment
import Lean.Util.FoldConsts

open Lean

private def ourModule (m : Name) : Bool :=
  (`Unconditional).isPrefixOf m

private partial def collectLocal (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some i := env.getModuleIdxFor? n | return
  unless ourModule env.header.moduleNames[i.toNat]! do return
  modify (·.insert n)
  let some ci := env.toKernelEnv.find? n | return
  for d in ci.getUsedConstantsAsSet do
    collectLocal env d

structure Audit where
  seen : NameSet := {}
  axioms : NameSet := {}

/-- Inspect both types and proof terms, sharing the visited set across all roots. -/
private partial def visit (env : Environment) (n : Name) : StateT Audit IO Unit := do
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let some ci := env.toKernelEnv.find? n
    | throw <| IO.userError s!"Missing dependency {n}"
  if let .axiomInfo ax := ci then
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax.name do
      throw <| IO.userError s!"Unexpected axiom {ax.name}"
    modify fun s => { s with axioms := s.axioms.insert ax.name }
  for d in ci.getUsedConstantsAsSet do
    visit env d

private def checkTheorems (env : Environment) : StateT Audit IO (Nat × Nat) := do
  let mut modules : Nat := 0
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if ourModule mod then
      unless data.isModule do throw <| IO.userError s!"Expected the new module system for {mod}"
      modules := modules + 1
      for ci in data.constants do
        if let .axiomInfo ax := ci then
          throw <| IO.userError s!"Unexpected project axiom {ax.name}"
        if let .thmInfo th := ci then
          count := count + 1
          visit env th.name
  return (modules, count)

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- A regular module import would include opaque signatures only. Load the
  -- complete transitive closure including private declarations and proofs.
  let env ← importModules #[{ module := `Unconditional }] {} (level := .private)
  let ((modules, count), audit) ← (checkTheorems env).run {}
  let axs := audit.axioms
  unless modules == 164 do throw <| IO.userError s!"Unexpected number of modules {modules}"
  IO.println s!"Checked {count} theorem entries in {modules} modules. Axioms {axs.toArray}"
  for n in #[`PaperCheck.fixed11, `PaperCheck.fixed12, `PaperCheck.equivalent11,
      `PaperCheck.equivalent12, `PaperCheck.integrals11, `PaperCheck.integrals12,
      `PaperCheck.sharpEquality, `PaperCheck.sameConstant,
      `PaperCheck.inputs12, `PaperCheck.congr12, `ExceptionalPoint.pointwise_warning] do
    unless env.contains n do throw <| IO.userError s!"Missing result {n}"
    let (_, deps) := (collectLocal env n).run {}
    for arg in deps.toArray do
      if (`PilotLean.Check).isPrefixOf arg || #[`Unconditional.paper_main,
        `Unconditional.law_of_body, `Unconditional.Reduction.body_of_growth,
        `PaperCheck.thm11, `PaperCheck.thm12, `PaperCheck.joint].contains arg then
          throw <| IO.userError s!"Main proof used by {n} via {arg}"
    IO.println s!"{n} verified independently of the main proof"
  let (_, deps) := (collectLocal env `Unconditional.main).run {}
  for n in #[`Unconditional.CowlingCalculus, `Unconditional.AnalysisResults,
      `Unconditional.paper_main, `PilotLean.Check.originalRoute] do
    if deps.contains n then throw <| IO.userError s!"Unexpected dependency {n}"
    IO.println s!"Excluded {n}"
  for n in #[`PaperCheck.joint, `PilotLean.Check.operators, `PilotLean.B.General.scalar_general,
      `PilotLean.Check.result, `PilotLean.A.muller, `PilotLean.B.Stein.stein,
      `PilotLean.C.Tower.martingales, `PilotLean.D.Global.globalize, `PilotLean.D.Heat.cowling,
      `PilotLean.B.Density.borell, `Compare.quotient_test, `Compare.law_congr] do
    unless deps.contains n do throw <| IO.userError s!"Missing dependency {n}"
    IO.println s!"Uses {n}"

