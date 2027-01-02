import Conjectures.LanglandsBridges.Assembly.LiuV4.IdealRoute
import Conjectures.LanglandsBridges.V4GlobalReductiveHopfPresentation
namespace LiuGlobalTransfer
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
theorem hopfDone : HopfTask :=
  Conjectures.LanglandsBridges.V4GlobalReductiveHopfPresentation
#print axioms hopfDone
end LiuGlobalTransfer
