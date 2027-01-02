import Conjectures.LanglandsBridges.Assembly.LiuV4.GivenBorel
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalBorelInnerUntwisting
namespace LiuGlobalTransfer
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
theorem borelDone : BorelTask :=
  Conjectures.LanglandsBridges.V4RationalBorelInnerUntwisting
#print axioms borelDone
end LiuGlobalTransfer
