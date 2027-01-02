import Conjectures.LanglandsBridgesLiu.Assembly.RecoveredCenterLattice
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter
namespace LiuGlobalTransfer
set_option maxHeartbeats 75000000
set_option maxRecDepth 32000

theorem recoveredRemoveCentral : RemoveCentralTask :=
  Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter

theorem cuspByCentralReduction (f : FiniteCentralTask) : CuspTraceTask :=
  cuspByFiniteCentral f recoveredRemoveCentral

theorem windowsByCentralReduction (f : FiniteCentralTask) (s : SupportTask) :
    DeskCurrent3 :=
  traceSuffices (tracePair (cuspByCentralReduction f) s)

theorem bothByCentralReduction (a : DeskCurrent1) (f : FiniteCentralTask)
    (s : SupportTask) (r : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished a (windowsByCentralReduction f s) r

#print axioms recoveredRemoveCentral
#print axioms cuspByCentralReduction
#print axioms windowsByCentralReduction
#print axioms bothByCentralReduction
end LiuGlobalTransfer
