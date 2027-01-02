import Conjectures.LanglandsBridgesLiu.Assembly.DirectBoth
import Conjectures.LanglandsBridgesLiu.Assembly.SharpInduced
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting
namespace LiuGlobalTransfer
set_option maxHeartbeats 65000000
set_option maxRecDepth 32000

theorem recoveredUntwist : UntwistWindows :=
  Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting

theorem cuspByCenter (lattice : CenterLattice) (finite : FiniteCentralTask) :
    CuspTraceTask :=
  cuspByDegree lattice finite recoveredUntwist

theorem directByCenter (models : Chevalley) (levels : Current1)
    (lattice : CenterLattice) (finite : FiniteCentralTask)
    (support : SupportInclusionTask) (realize : RootedTask) : DirectTransferV4 ∧ SharpReciprocityV4 :=
  directOnDeskInputs models levels
    (traceSuffices (traceBySupportInclusion (cuspByCenter lattice finite) support)) realize

theorem bothByCenterInduction (models : Chevalley) (levels : Current1)
    (lattice : CenterLattice) (finite : FiniteCentralTask)
    (support : SupportInclusionTask) (ell : EllipticTask) (series : EisensteinTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothByInduction models levels (cuspByCenter lattice finite) support ell series

#print axioms recoveredUntwist
#print axioms cuspByCenter
#print axioms directByCenter
#print axioms bothByCenterInduction
end LiuGlobalTransfer
