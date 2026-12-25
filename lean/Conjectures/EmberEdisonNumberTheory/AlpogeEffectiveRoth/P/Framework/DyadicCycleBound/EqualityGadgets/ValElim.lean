module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ElimComp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.Submodule3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.IsDisjointFromCenters

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
variable [Val] {D i x x' w s : ℕ} {p : AddMonoidAlgebraData}
theorem elimInProof_57 (h : arithmeticAbelianHeights_3 D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    AddSubgroupSubmoduleCondition D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (matrixAddSubgroup.subalgebraInProof_73 h).elim fun S => matrixAddSubgroup.embeddingNonemptyOfCardLe_5 S hx hs
theorem elimInProof_62 (h : arithmeticAbelianHeights_3 D i p x w s) (hs : w ≤ s) : AddSubgroupSubmoduleCondition_3 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (matrixAddSubgroup.subalgebraInProof_73 h).elim fun S => matrixAddSubgroup.inlGtInl S hs

end ArithmeticProofFramework.DyadicCycleBound
