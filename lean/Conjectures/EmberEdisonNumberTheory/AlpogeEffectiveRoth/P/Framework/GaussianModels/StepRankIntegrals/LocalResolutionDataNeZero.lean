module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.SubmoduleSystemSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.SubEqApp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem localResolutionDataNeZero_2 : Nonempty τ.Real :=
  let ⟨P⟩ := τ.submoduleSystemSub_9
  let ⟨_, ⟨e⟩⟩ := P.N.existsClosedsMvPolynomial P.powDvdIdeal
  P.localResolutionDataNeZero_2 e

end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
