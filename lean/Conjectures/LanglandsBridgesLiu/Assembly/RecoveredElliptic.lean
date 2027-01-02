import Conjectures.LanglandsBridgesLiu.Assembly.RecoveredChevalley
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4EllipticLeviCentralDegreeShift
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4EllipticLeviDegreeUntwisting

namespace LiuGlobalTransfer
set_option maxHeartbeats 68000000
set_option maxRecDepth 32000

theorem recoveredEllShift : EllipticShift :=
  Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift

theorem recoveredEllUntwist : RemoveEll :=
  Conjectures.LanglandsBridges.V4EllipticLeviDegreeUntwisting

theorem ellipticOnFinite (finite : FiniteEll) : EllipticTask :=
  ellipticByShift finite recoveredEllShift

theorem ellipticOnFiniteByUntwisting (finite : FiniteEll) : EllipticTask :=
  ellipticByPairs finite recoveredEllUntwist

theorem reciprocityOnFiniteAndInduction (finite : FiniteEll) (lift : InductionTask) :
    SharpReciprocityV4 :=
  reciprocityOnRooted (rootedByLevi (ellipticOnFinite finite) lift)

theorem reciprocityOnFiniteAndSeries (finite : FiniteEll) (series : EisensteinTask) :
    SharpReciprocityV4 :=
  reciprocityOnRooted (rootedByLevi (ellipticOnFiniteByUntwisting finite)
    (inductionByEisenstein series))

theorem bothOnFiniteAndSeries (levels : Current1) (windows : Current3)
    (finite : FiniteEll) (series : EisensteinTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  directOnThree levels windows
    (rootedByLevi (ellipticOnFinite finite) (inductionByEisenstein series))

#print axioms recoveredEllShift
#print axioms recoveredEllUntwist
#print axioms ellipticOnFinite
#print axioms ellipticOnFiniteByUntwisting
#print axioms reciprocityOnFiniteAndInduction
#print axioms reciprocityOnFiniteAndSeries
#print axioms bothOnFiniteAndSeries
end LiuGlobalTransfer
