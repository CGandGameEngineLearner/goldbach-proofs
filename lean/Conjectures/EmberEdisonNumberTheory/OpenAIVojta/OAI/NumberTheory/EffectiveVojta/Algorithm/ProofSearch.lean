module

public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Routes.LocalTuples
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.InverseChartTransitions
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.CutSolver.Existence
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Geometry.GenericPoint
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.GeometricFoundations
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Algorithm.GenericContradiction
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Problem.LocalHeightBound
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Algorithm.Correctness
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.AffinePresentation
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Patch.SimultaneousFractions
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.GeneratingSectionTuples
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.NumberFieldHeights
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.ProjectiveEquations
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.HomogeneousExceptionalEquation
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.HomogeneousContactTest

/-!
# Geometric criterion for proof search

`Algorithm.request` constructs a uniform search request from the arithmetic
Jacobian bound. `Algorithm.verified_of_sound` turns a sound partial recursive
search satisfying this request into the two solvers.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

-- Quotation validity contributes a large tree of instances.
set_option synthInstance.maxSize 12288 in
/-- Proof search request for both algorithms. -/
noncomputable def request (h : Transfer.ArithmeticEvent.{1}) :
    ManySortedModel.Request Promise Reject :=
  let r := task.ready (generic h)
  ⟨r.U, r.evt, fun i hi => r.ready i (promise hi)⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
