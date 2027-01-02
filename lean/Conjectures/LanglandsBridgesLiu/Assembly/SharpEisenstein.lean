import Conjectures.LanglandsBridgesLiu.Assembly.SharpDegree
import Conjectures.LanglandsBridgesLiu.Assembly.EisensteinInduction
namespace LiuGlobalTransfer
set_option maxHeartbeats 68000000
set_option maxRecDepth 28000

theorem reciprocityByEisenstein (models : Chevalley)
    (ell : FiniteEll) (shift : EllipticShift) (series : EisensteinTask) :
    SharpReciprocityV4 :=
  reciprocityByCentralShift models ell shift (inductionByEisenstein series)

theorem bothByEisenstein (models : Chevalley) (levels : DominantIntegralTask)
    (lattice : CenterLattice) (finite : FiniteCentralTask) (degree : CentralDegree)
    (support : SupportTask) (ell : FiniteEll) (shift : EllipticShift) (series : EisensteinTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothByDegreeCorrections models levels lattice finite degree support ell shift
    (inductionByEisenstein series)
#print axioms reciprocityByEisenstein
#print axioms bothByEisenstein
end LiuGlobalTransfer
