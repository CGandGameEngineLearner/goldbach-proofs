import Conjectures.LanglandsBridgesLiu.Assembly.Support919
import Conjectures.LanglandsBridges.V4SplitCompletionDescent

namespace LiuGlobalTransfer.Published
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem charts : SplitChart913 := Conjectures.LanglandsBridges.V4SplitCompletionDescent

def LocalCases : Prop := Split913 ∧ Descent913

theorem byCases (h : LocalCases) : ByPlaces := ⟨charts,h⟩

theorem reciprocityByCases (h : LocalCases) : PSharpReciprocityV4 :=
  reciprocityOfPlaces (byCases h)

theorem bothByCases (h : Source) (t : LocalCases) :
    PSharpTransferV4 ∧ PSharpReciprocityV4 :=
  completeOfPlaces h (byCases t)

theorem directByCases (h : Source) (t : LocalCases) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  directOfPlaces h (byCases t)

theorem bothByDescentStep (cuspidal : PCuspTraceTask ∨ PFiniteCentralTask ∨ PCuspIdealTask)
    (step : SupportStep) (target : Target ∨ LocalCases) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  jointByStep cuspidal step (target.imp_right byCases)

#print axioms charts
#print axioms byCases
#print axioms reciprocityByCases
#print axioms bothByCases
#print axioms directByCases
#print axioms bothByDescentStep
end LiuGlobalTransfer.Published
