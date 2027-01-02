import Conjectures.LanglandsBridges.Assembly.LiuV4.SourcePairs
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4IntegralAutomorphismInnerNormalization
namespace LiuGlobalTransfer
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
theorem innerDone : InnerTask :=
  Conjectures.LanglandsBridges.V4IntegralAutomorphismInnerNormalization
theorem integralByAuto (a : AutoTask) : Current1 := integralPair a innerDone
#print axioms innerDone
#print axioms integralByAuto
end LiuGlobalTransfer
