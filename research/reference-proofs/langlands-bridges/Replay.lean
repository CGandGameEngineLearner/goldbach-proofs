import Lean
import Lean.Replay

open Lean

/-- Recheck the declarations of the source build together, with only Mathlib
and its dependencies in the initial environment. -/
def main (files : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [file, route] := files | throw <| IO.userError "Expected a module list and route"
  let args := (← IO.FS.lines file).toList
  if args.isEmpty then throw <| IO.userError "No modules selected"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for arg in args do
    let file ← findOLean arg.toName
    let server := OLeanLevel.server.adjustFileName file
    let priv := OLeanLevel.private.adjustFileName file
    let split ← server.pathExists
    let parts ← readModuleDataParts (if split then #[file, server, priv] else #[file])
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
    let names := if route == "rational" then
        [`V1Assembly.testsToQuotient, `V1Assembly.flagToSeries, `V1Assembly.satakeToLevel,
         `V1Assembly.rationalTestsToQuotient]
      else if route == "liu-v4" then
        [`LiuGlobalTransfer.bothOnDeskInputs, `LiuGlobalTransfer.bothByDegreeAndLevi,
         `LiuGlobalTransfer.torusFullV4, `LiuGlobalTransfer.recoveredInner]
      else if route == "liu-links" then [`LiuLocal.separate]
      else if route == "v4" then [`LiuSuLink.inertSpherical, `LiuCuspLink.thetaWordLink]
      else [`DanusWeil.Places.assemble_transfer, `DanusWeil.Places.Matches.fromTrace,
              `LiuStage.extendStage, `LiuRepair.scalar_on_irreducibles,
              `DanusWeil.Places.fiberParameter, `DanusWeil.Places.fiberTransfer,
              `DanusWeil.Places.fiberV1]
    for n in names do
      unless batch.contains n && (checked.find? n).isSome do
        throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Kernel replay passed for {args.length} modules."
