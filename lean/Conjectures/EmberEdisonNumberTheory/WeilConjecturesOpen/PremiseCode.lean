module
public import Lean

public meta section
open Lean Elab Term

private partial def splitPremise (count : Nat) (type : Expr) :
    Option (Array (Name × Expr × BinderInfo) × Expr) := do
  match count, type with
  | 0, .forallE _ premise _ _ => some (#[], premise)
  | count + 1, .forallE name domain body info =>
    let (binders, premise) ← splitPremise count body
    some (#[ (name, domain, info) ] ++ binders, premise)
  | _, _ => none

/-- Recover the projective-line universal-kernel proposition from the premise of the
proved reduction theorem, including the original normalized Chern hypothesis. -/
def weilUniversalPremise (type : Expr) : Option Expr := do
  let (binders, premise) ← splitPremise 21 type
  let (_, twisting, _) ← binders[19]?
  let .const _ levels := twisting.getAppFn | none
  let arguments := twisting.getAppArgs
  if arguments.size != 8 || premise.hasLooseBVar 0 then none else do
    let normalized := mkAppN
      (.const `AlgebraicGeometry.ProEtale.SpTowerClasses.Chern.Normalized levels)
      arguments
    let body := premise.lowerLooseBVars 1 1 |>.liftLooseBVars 1 1
    let withTwisting := Expr.forallE `t (twisting.liftLooseBVars 0 1) body .default
    let withNormalization := Expr.forallE `hc normalized withTwisting .default
    pure <| (binders.extract 0 19).toList.foldr
      (fun (name, type, info) rest => .forallE name type rest info) withNormalization

elab "weil_universal_kernel_premise(" thm:ident ")" : term => do
  let info ← getConstInfo thm.getId
  let some claim := weilUniversalPremise info.type
    | throwError "Unexpected domain in the projective-line reduction theorem"
  return claim
