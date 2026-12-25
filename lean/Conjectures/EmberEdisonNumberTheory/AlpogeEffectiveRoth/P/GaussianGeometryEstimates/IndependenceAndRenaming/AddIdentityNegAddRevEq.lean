import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

namespace ExplicitBounds.NegAddRevTheory
open ArithmeticProofFramework RadialMetricAction

theorem addIdentityNegAddRevEq_2 {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2,
    RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

end ExplicitBounds.NegAddRevTheory
