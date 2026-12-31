-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Moduli.Regular.Flat

noncomputable section
namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Moduli GaussianFoundations.Moduli.Regular
open Lin.Sub Sheaf Places Filter Topology Set MeasureTheory Galois Nullstellensatz

structure SymmetricCurve (L : Lin) [World L] [Sheaves L] [Places L] (Z : GaussianFoundations.Flow) extends Curve L Z where
  swaps : (fieldOfConstants C).Swaps (fieldOfConstants C)

namespace SymmetricCurve
variable {L Ω Ω' : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Tensor Ω'] {Z : GaussianFoundations.Flow} (c : SymmetricCurve L Z) {ι : Type} [Finite ι]

def consts : SubField L := fieldOfConstants c.C

structure FlatPoint where
  M : Lin
  [sited : Sited M]
  j : SitedFieldEmbedding c.consts.lin M
  x : PPoint c.C.toClass c.Expr M
  flat : FlatExt j
  const {ι : Type} [Finite ι] (X : c.consts.lin.Sub ι) : x (c.consts.incl X) = j X

attribute [instance] FlatPoint.sited

end SymmetricCurve
end LanglandsGroupTheory
