module
import Lean.Replay

/- Replay all project declarations in an environment with only external imports. -/
open Lean

structure Files where
  seen : NameSet := {}
  externalImports : Array Import := #[]
  decls : Std.HashMap Name ConstantInfo := {}
  project : Nat := 0
  thms : Nat := 0

partial def visitModule (n : Name) : StateT Files IO Unit := do
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  unless (`Unconditional).isPrefixOf n do
    modify fun s => { s with externalImports := s.externalImports.push { module := n } }
    return
  -- An exported .olean contains opaque signatures. Read all three parts in order
  -- and take the private module data, with proof terms and private declarations.
  let fname ← findOLean n
  let parts ← readModuleDataParts #[fname, OLeanLevel.server.adjustFileName fname,
    OLeanLevel.private.adjustFileName fname]
  let some (data, _) := parts.back? | throw <| IO.userError s!"Missing module data for {n}"
  unless data.isModule do throw <| IO.userError s!"Expected the new module system for {n}"
  for imp in data.imports do
    visitModule imp.module
  modify fun s => { s with project := s.project + 1 }
  for info in data.constants do
    if let .axiomInfo ax := info then throw <| IO.userError s!"Unexpected project axiom {ax.name}"
    if let .thmInfo _ := info then modify fun s => { s with thms := s.thms + 1 }
    modify fun s => { s with decls := s.decls.insert info.name info }

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, s) ← (visitModule `Unconditional).run {}
  IO.println s!"Project modules {s.project}, theorem entries {s.thms}"
  unless s.project == 164 do throw <| IO.userError "Incomplete build"
  let base ← importModules s.externalImports {}
  if base.contains `Unconditional.paper_main || base.contains `PilotLean.Check.result then
    throw <| IO.userError "Unexpected project import in base environment"
  let checked ← Kernel.Environment.replay s.decls base.toKernelEnv
  for (n, ci) in s.decls.toList do
    if let .thmInfo _ := ci then
      unless (checked.find? n).isSome do throw <| IO.userError s!"Missing theorem {n}"
  for n in #[`Unconditional.main, `PaperCheck.joint, `PaperCheck.sharpEquality,
      `PaperCheck.Six.orderOne, `Unconditional.Diagonal.lemma21, `PilotLean.Check.result, `PilotLean.Check.body,
      `PilotLean.Check.law, `PilotLean.Check.first, `PilotLean.Check.full, `PilotLean.Check.fourier] do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay succeeded for all project theorems."

