module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.NumberFieldFinrankCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntCastSurjectiveAct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.AppEqRel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem PowerInvariantGaussianModel.LocalImpl.surjectiveEqCone {Z : PowerInvariantGaussianModel} (P : Nat.Primes) (D : Z.LocalImpl P) :
    Nonempty (NumberFieldFinrankCondition Z.massRep D.grpOverPrimes_2 (AlgebraicClosureZMod P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.zMod_81.elim fun r => r.appEqRel (K' := AlgebraicClosure (ZMod P.1))

end ArithmeticProofFramework
