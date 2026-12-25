module

public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.FiniteObstruction
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.JetCounting.LongJets
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCoordinates
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.WittTransition.RationalChart
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.Jacobian.ObstructionBound
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.Jacobian.AmbientBound

/-!
# Jacobian bound on rational targets

This combines the rational chart certificate and finite obstruction from §§2–5
of the paper.
-/

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

/-- Jacobian bound from Witt jets. -/
public theorem integerJacobianBound : IntegerJacobianBound :=
  have twist : RationalCertificate :=
    rationalCertificate implicitWittTransition Count.long_jets
  Ambient.bound twist (JetObstruction.arithmeticObstruction OAI.NumberTheory.ABC.finite_obstruction)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
