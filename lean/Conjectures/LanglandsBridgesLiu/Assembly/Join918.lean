import Conjectures.LanglandsBridgesLiu.Assembly.Uniform915
import Conjectures.LanglandsBridgesLiu.Assembly.SplitTransport913

namespace LiuGlobalTransfer.Published
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

-- Each of these inputs is a frozen research-desk statement.
def ByPlaces : Prop := SplitChart913 ∧ Split913 ∧ Descent913

theorem ofPlaces (h : ByPlaces) : UniformReciprocity :=
  uniform913 (splitTransport913 h.1 h.2.1) h.2.2

theorem reciprocityOfPlaces (h : ByPlaces) : PSharpReciprocityV4 :=
  reciprocityViaUniform (ofPlaces h)

theorem completeOfPlaces (a : Source) (h : ByPlaces) :
    PSharpTransferV4 ∧ PSharpReciprocityV4 :=
  bothByDescent a (splitTransport913 h.1 h.2.1) h.2.2

theorem directOfPlaces (a : Source) (h : ByPlaces) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothViaUniform a (ofPlaces h)

theorem directOfEither (a : Source) (h : Target ∨ ByPlaces) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  h.elim (directFromTwo a) (directOfPlaces a)

#print axioms ofPlaces
#print axioms reciprocityOfPlaces
#print axioms completeOfPlaces
#print axioms directOfPlaces
#print axioms directOfEither
end LiuGlobalTransfer.Published
