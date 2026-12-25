module

public import Conjectures.EmberEdisonNumberTheory.OpenAIEffectiveVojtaExtraction.FiniteDictionary
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Algorithm.ProofSearch
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchConfiguration
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Transfer.JacobianTransfer
import all Conjectures.EmberEdisonNumberTheory.OpenAIEffectiveVojtaExtraction.FiniteDictionary

/-! Agreement of the finite dictionary with the labels of the effective Vojta request. -/

public section

namespace OAI.NumberTheory.EffectiveVojta.Extracted

open ManySortedModel

set_option autoImplicit false
set_option synthInstance.maxSize 1000

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The dictionary reproduces the label trail of the request from an integer Jacobian bound. -/
theorem labels_agree_of_bound (h : Jacobian.IntegerJacobianBound) :
    let r := Algorithm.request (Transfer.transfer_of_integerJacobianBound h)
    r.trail (labels ∘ Label.key) = r.trail id := by
  rfl'

end OAI.NumberTheory.EffectiveVojta.Extracted
