module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.DualNumber
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.HspanCond2

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound

theorem dyadicCycleLowerBound : DyadicCycleLowerBound :=
  Classical.byContradiction fun h => dualNumber_3 (ForAllDataTranscendentalCondition.permCondition h) (ForAllDataTranscendentalCondition.hspanCond_2 h)

end ArithmeticProofFramework.DyadicCycleBound
