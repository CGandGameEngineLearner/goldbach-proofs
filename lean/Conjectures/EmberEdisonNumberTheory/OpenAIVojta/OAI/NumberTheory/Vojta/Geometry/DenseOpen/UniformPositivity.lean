module

public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.DenseOpen.Positivity
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.DenseOpen.GeometricTransfer
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Translation
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.IndependentReductions
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.SymbolExtraction
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcCriterion
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.Arc.EffectivityTheorem
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.Arc.DeterminantBound
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.JetCounting.LongJets
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCoordinates
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Zero.Main

/-!
# Uniform positivity on a dense open

Combines Witt transfer, the arc criterion, and the tensor certificate.
-/

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen

public theorem denseOpen : DenseOpenTheorem :=
  denseOpen_step chartGeneratorThm
    (WittTransfer.transfer WittTransfer.reductionPrinciple WittTransfer.Jets.claim
      (WittTransfer.certTheorem Jacobian.Count.long_jets' Jacobian.implicitWittTransition OAI.NumberTheory.ABC.Zero.projection))
    (arc (Arc.arc InvariantTheory.tensorPrinciple Arc.HeightFiltration.cheapDeterminant))

end OAI.NumberTheory.Vojta.Geometry.DenseOpen
