module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Matrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.MvPolynomialIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem PreorderMatrixColTagData.hcolsMatrix {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) : Nonempty (PreorderSubMonotoneTagData r) :=
  PreorderBlockTheory.ultrafilterAtTop r fun _ _ => PreorderBlockTheory.hcolsMatrix_2 _

end ArithmeticProofFramework.FlatRealization
