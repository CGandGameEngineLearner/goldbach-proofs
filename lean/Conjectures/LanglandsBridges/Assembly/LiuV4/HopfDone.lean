import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfDomains
import Conjectures.LanglandsBridges.V4GeometricNormalPSubgroups
namespace LiuGlobalTransfer
set_option maxHeartbeats 12000000
theorem radicalDone : GeometricRadical :=
  Conjectures.LanglandsBridges.V4GeometricNormalPSubgroups
theorem fibresDone : GeometricFibres := fibresByRadical radicalDone
#print axioms radicalDone
#print axioms fibresDone
end LiuGlobalTransfer
