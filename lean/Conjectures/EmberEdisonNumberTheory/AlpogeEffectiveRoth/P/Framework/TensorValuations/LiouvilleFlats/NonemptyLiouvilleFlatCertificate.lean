module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.GetIntegral
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.MemConst
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.VleftIdentity

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

theorem DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate (h : DyadicCycleLowerBound) : Nonempty LiouvilleFlatCertificate :=
  FlatCondition_2.flatCondition h.maxConditionMemUniv.finsuppEqAdd

end ArithmeticProofFramework
