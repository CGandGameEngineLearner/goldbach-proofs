import Conjectures.LanglandsBridgesLiu.Assembly.DeskRemaining
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice

namespace LiuGlobalTransfer
set_option maxHeartbeats 76000000
set_option maxRecDepth 32000

theorem recoveredCenterLattice : CenterLattice :=
  Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice

theorem cuspOnFiniteCentral (finite : FiniteCentralTask) : CuspTraceTask :=
  cuspByCenter recoveredCenterLattice finite

theorem windowsOnFiniteSupport (finite : FiniteCentralTask)
    (support : SupportInclusionTask) : DeskCurrent3 :=
  traceSuffices (traceBySupportInclusion (cuspOnFiniteCentral finite) support)

theorem directOnFiniteSupport (levels : DeskCurrent1) (finite : FiniteCentralTask)
    (support : SupportInclusionTask) (realize : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished levels (windowsOnFiniteSupport finite support) realize

theorem directOnFiniteAndLevi (levels : DeskCurrent1) (finite : FiniteCentralTask)
    (support : SupportInclusionTask) (ell : FiniteEll) (series : EisensteinTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothOnFiniteAndSeries levels (windowsOnFiniteSupport finite support) ell series

#print axioms recoveredCenterLattice
#print axioms cuspOnFiniteCentral
#print axioms windowsOnFiniteSupport
#print axioms directOnFiniteSupport
#print axioms directOnFiniteAndLevi
end LiuGlobalTransfer
