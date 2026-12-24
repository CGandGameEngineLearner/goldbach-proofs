import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Bsd.ClosureP03TowerExistence.TowerAssembly

/- Adapted from OpenAI, https://github.com/openai/math
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/BSD/RADCOM/EC/Tower/Build/Finish.lean.
   Reassembled the providers in the platform's SeedEcTower namespace.
-/

open Conjectures.Bsd.SeedEcTower

theorem Conjectures.Bsd.ClosureP03TowerExistence : (Conjectures.Bsd.SeedEcTower.Tower.Existence) := by
  letI := AG.cohigher
  letI := cubeLaw
  letI := jetDivision
  letI := Curve.thetaPositive
  letI := unaryRR
  letI := unary
  letI := unaryDivide
  letI := unaryFactor
  letI := unaryCover
  letI := unaryStableInput
  letI := unaryStable
  letI := unaryShifts
  letI := unaryCoh
  letI := RRAux.cohomology
  letI := RRAux.elliptic
  letI := RRAux.diagonalization
  letI := RRAux.widths
  letI := RRAux.provide
  letI := Curve.widthRank
  exact Tower.Construction.existence
