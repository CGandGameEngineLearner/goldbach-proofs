import Conjectures.LanglandsBridges.Assembly.PinAssembly
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions
namespace LiuGlobalTransfer
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
theorem pairedUsingPins (hc : Chevalley) : PairedRealization :=
  pairedOfRaw (rawOfChevalley hc) Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions
#print axioms pairedUsingPins
end LiuGlobalTransfer
