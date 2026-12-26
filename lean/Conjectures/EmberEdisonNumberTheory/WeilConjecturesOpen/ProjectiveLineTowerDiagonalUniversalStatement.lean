module
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnit
meta import Conjectures.EmberEdisonNumberTheory.WeilConjecturesOpen.PremiseCode

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

open Lean Elab Command in
run_cmd do
  let name := `AlgebraicGeometry.ProEtale.SpTowerCalculus.ProjectiveLineTowerDiagonalUniversal
  let source := `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerDiagonalKernel_projectiveLine_of_bijective
  let some declaration := (← getEnv).find? source
    | throwError "The projective line reduction is missing"
  let some proposition := weilUniversalPremise declaration.type
    | throwError "The projective line reduction has a different type"
  liftTermElabM <| withExporting <| Lean.addDecl <| .defnDecl {
    name
    levelParams := declaration.levelParams
    type := mkSort .zero
    value := proposition
    hints := .abbrev
    safety := .safe
  }

