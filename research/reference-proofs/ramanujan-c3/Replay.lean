import Lean
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Mathlib }] {}
  let full ← importModules #[{ module := `Closure182 }] {}
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in full.constants.map₁ do
    if !base.contains n then
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Unexpected axiom {n}"
      delta := delta.insert n ci
  IO.println s!"Checking {delta.size} declarations"
  if !delta.contains `ResearchSupport.Defs.Ramanujan.C3.perfect_comparison_consequence then
    throw <| IO.userError "Missing comparison"
  discard <| base.toKernelEnv.replay delta
  IO.println "Replay passed"
