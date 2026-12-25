module

public import Conjectures.EmberEdisonNumberTheory.OpenAIEffectiveVojtaExtraction.FiniteConfiguration
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Algorithm.ProofSearch
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Jacobian.IntegerBound
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchConfiguration
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Transfer.JacobianTransfer
import all Conjectures.EmberEdisonNumberTheory.OpenAIEffectiveVojtaExtraction.FiniteConfiguration

/-! The search configuration of the effective Vojta request. -/

public section

namespace OAI.NumberTheory.EffectiveVojta.Extracted

open ManySortedModel

set_option autoImplicit false
set_option synthInstance.maxSize 1000

/-- The original search request obtained from the integer Jacobian bound. -/
@[expose] noncomputable def request : Request Algorithm.Promise Algorithm.Reject :=
  Algorithm.request (Transfer.transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The literal configuration computes the configuration of the request. -/
theorem config_eq : config = request.cfg := by
  rfl'

end OAI.NumberTheory.EffectiveVojta.Extracted
