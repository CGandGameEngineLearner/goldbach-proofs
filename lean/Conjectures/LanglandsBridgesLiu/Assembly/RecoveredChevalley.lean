import Conjectures.LanglandsBridgesLiu.Assembly.RecoveredUntwist
import Conjectures.LanglandsBridgesLiu.Assembly.CentralDegree
import Conjectures.LanglandsBridges.Assembly.LiuV4.VerifySeven
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4SplitChevalleyMatrixRealization
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4EquivariantDualRootDatumRealization
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4CentralWeilDegreeCorrection
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4SimpleSimplyConnectedChevalley
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4ChevalleyCentralQuotientReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4PrimeClosureIntegralChevalley

namespace LiuGlobalTransfer
set_option maxHeartbeats 70000000
set_option maxRecDepth 32000

theorem recoveredChevalley : Chevalley :=
  Conjectures.LanglandsBridges.V4SplitChevalleyMatrixRealization

theorem recoveredCentralDegree : CentralDegree :=
  Conjectures.LanglandsBridges.V4CentralWeilDegreeCorrection

theorem recoveredCurrent7 : Current7 :=
  Conjectures.LanglandsBridges.V4EquivariantDualRootDatumRealization

theorem untwistFromCenter : UntwistWindows :=
  untwistCentral recoveredCentralDegree

theorem reciprocityOnRooted (r : RootedTask) : SharpReciprocityV4 :=
  sharpReciprocityV4 recoveredChevalley r

theorem directOnThree (a : Current1) (b : Current3) (r : RootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  directOnDeskInputs recoveredChevalley a b r

theorem sharpOnThree (a : Current1) (b : Current3) (r : RootedTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothOnDeskInputs recoveredChevalley a b r

#print axioms recoveredChevalley
#print axioms recoveredCentralDegree
#print axioms recoveredCurrent7
#print axioms untwistFromCenter
#print axioms reciprocityOnRooted
#print axioms directOnThree
#print axioms sharpOnThree
end LiuGlobalTransfer
