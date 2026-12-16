import Lean
import Conjectures.Erdos.P114

def independentlyElaboratedP114 : Prop :=
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1)

example : independentlyElaboratedP114 := @Conjectures.Erdos.P114

open Lean Meta in
run_meta do
  let raw := mkConst (Name.mkSimple "independentlyElaboratedP114")
  for n in [Name.mkSimple "movan_p114_exact", Name.mkSimple "frozenP114_complete",
      Name.str (Name.str (Name.mkSimple "Conjectures") "Erdos") "P114"] do
    let actual <- inferType (mkConst n)
    unless <- isDefEq actual raw do
      throwError "type mismatch for {n}"
  logInfo "verified literal frozen proposition by definitional equality"

#print axioms movan_p114_exact
#print axioms Conjectures.Erdos.P114
