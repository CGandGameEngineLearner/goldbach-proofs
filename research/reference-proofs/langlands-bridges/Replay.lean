import Lean
import Lean.Replay

open Lean

/-- Recheck the declarations of the source build together, with only Mathlib
and its dependencies in the initial environment. -/
def main (files : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [file] := files | throw <| IO.userError "Expected a module list"
  let args := (← IO.FS.lines file).toList
  if args.isEmpty then throw <| IO.userError "No modules selected"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for arg in args do
    let file ← findOLean arg.toName
    let parts ← readModuleDataParts #[file]
    let some (data, _) := parts.back? | throw <| IO.userError s!"Missing data for {arg}"
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"New axiom {ci.name}"
      if let some old := decls[ci.name]? then
        unless old == ci do throw <| IO.userError s!"Conflicting declaration {ci.name}"
      decls := decls.insert ci.name ci
  let batch := decls
  let env ← Lean.importModules #[{module := `Mathlib}] {}
  do
    let checked ← env.toKernelEnv.replay batch
    for n in [`DanusWeil.Places.assemble_transfer, `DanusWeil.Places.Matches.fromTrace,
              `LiuStage.extendStage, `LiuRepair.scalar_on_irreducibles,
              `DanusWeil.Places.fiberParameter, `DanusWeil.Places.fiberTransfer,
              `DanusWeil.Places.fiberV1] do
      unless batch.contains n && (checked.find? n).isSome do
        throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Kernel replay passed for {args.length} modules."
