import Conjectures.LanglandsBridgesLiu.Assembly.TargetDegreeShift
import Conjectures.LanglandsBridges.Assembly.LiuV4.SharpBoth
namespace LiuGlobalTransfer
set_option maxHeartbeats 68000000
set_option maxRecDepth 28000
set_option synthInstance.maxHeartbeats 300000

theorem reciprocityByCentralShift (models : Chevalley)
    (finite : FiniteEll) (shift : EllipticShift) (lift : InductionTask) :
    SharpReciprocityV4 :=
  sharpReciprocityV4 models (rootedByLevi (ellipticByShift finite shift) lift)

theorem bothByCentralShifts (models : Chevalley) (levels : Current1)
    (lattice : CenterLattice) (finite : FiniteCentralTask) (untwist : UntwistWindows)
    (support : SupportTask) (ell : FiniteEll) (shift : EllipticShift) (lift : InductionTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothOnDeskInputs models levels
    (traceSuffices (tracePair (cuspByDegree lattice finite untwist) support))
    (rootedByLevi (ellipticByShift ell shift) lift)
#print axioms reciprocityByCentralShift
#print axioms bothByCentralShifts
end LiuGlobalTransfer
