import Conjectures.LanglandsBridgesLiu.Assembly.TorusSourceCases
import Conjectures.LanglandsBridges.Assembly.LiuV4.SharpBoth
namespace LiuGlobalTransfer
set_option maxHeartbeats 32000000
set_option maxRecDepth 25000

theorem bothBySourceRootCases (models : Chevalley) (levels : Current1)
    (rooted : NonemptyRootTrace) (torus : TorusCharacterTask) (realize : RootedTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothOnDeskInputs models levels (traceSuffices (traceByTorusCharacter rooted torus)) realize

#print axioms bothBySourceRootCases
end LiuGlobalTransfer
