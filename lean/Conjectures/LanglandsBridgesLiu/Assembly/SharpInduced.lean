import Conjectures.LanglandsBridgesLiu.Assembly.SupportInclusion
import Conjectures.LanglandsBridgesLiu.Assembly.SharpEisenstein
namespace LiuGlobalTransfer
set_option maxHeartbeats 68000000
set_option maxRecDepth 28000

theorem bothByInduction (models : Chevalley) (levels : Current1)
    (cusp : CuspTraceTask) (support : SupportInclusionTask)
    (ell : EllipticTask) (series : EisensteinTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothOnDeskInputs models levels (traceSuffices (traceBySupportInclusion cusp support))
    (rootedByLevi ell (inductionByEisenstein series))

#print axioms bothByInduction
end LiuGlobalTransfer
