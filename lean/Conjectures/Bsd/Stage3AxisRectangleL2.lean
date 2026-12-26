import Mathlib
import Conjectures.Bsd.ClosureStage3AxisFoundation
import Conjectures.Bsd.Stage3AxisRectangleL2.Combine

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.C05Coupling
open Conjectures.Bsd.MegaC14C15.Endpoint.W32

set_option maxHeartbeats 3000000 in
theorem Conjectures.Bsd.Stage3AxisRectangleL2 :
    (Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.RectangleTask) := by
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
  letI := Kernel.divLES
  intro T a _ gs
  exact RectProof.rect T gs

