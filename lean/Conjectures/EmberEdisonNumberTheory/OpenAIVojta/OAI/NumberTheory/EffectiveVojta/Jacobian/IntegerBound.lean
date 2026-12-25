module

public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Jacobian.IntegerEstimate
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Jacobian.ChartBound
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Jacobian.SingleTargetGluing
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Obstruction.OneTarget

/-!
# Effective integer Jacobian bound

A violation of the bound produces a gluing seed at a single target.
The resulting jet agreement contradicts the arithmetic obstruction.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

/-- The integer Jacobian estimate with exponential tower height 100. -/
public theorem integer_jacobian_bound : IntegerJacobianBound :=
  Charts.bound_of_noSeed (noSeed_of_noJetAgreement Obstruction.no_jet_agreement)

end OAI.NumberTheory.EffectiveVojta.Jacobian
