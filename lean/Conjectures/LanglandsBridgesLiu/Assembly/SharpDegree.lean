import Conjectures.LanglandsBridgesLiu.Assembly.DominantIntegral
import Conjectures.LanglandsBridgesLiu.Assembly.TorusSourceSharp
import Conjectures.LanglandsBridgesLiu.Assembly.SharpByShifts
import Conjectures.LanglandsBridgesLiu.Assembly.CentralDegree
namespace LiuGlobalTransfer
set_option maxHeartbeats 68000000
set_option maxRecDepth 28000
theorem bothByDegreeCorrections (models : Chevalley) (levels : DominantIntegralTask)
    (lattice : CenterLattice) (finite : FiniteCentralTask) (degree : CentralDegree)
    (support : SupportTask) (ell : FiniteEll) (shift : EllipticShift) (lift : InductionTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothByCentralShifts models (integralOfDominant levels) lattice finite (untwistCentral degree)
    support ell shift lift

theorem bothByTorusAndLevi (models : Chevalley) (levels : DominantIntegralTask)
    (rooted : NonemptyRootTrace) (torus : TorusCharacterTask)
    (ell : FiniteEll) (shift : EllipticShift) (lift : InductionTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothBySourceRootCases models (integralOfDominant levels) rooted torus
    (rootedByLevi (ellipticByShift ell shift) lift)
#print axioms bothByDegreeCorrections
#print axioms bothByTorusAndLevi
end LiuGlobalTransfer
