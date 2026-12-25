module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.LimValid

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem GaussianSeedModel.nonempty_mixedAlphabetSeed_of_binary (m : GaussianSeedModel BinaryIndex) : Nonempty (GaussianSeedModel MixedAlphabetIndex) :=
  ⟨⟨m.M, m.mass, CongrDistLimUnderTheory.limUnderAtTop_4 m, CongrDistLimUnderTheory.moveEqStep_2 m, CongrDistLimUnderTheory.hxLaw m, CongrDistLimUnderTheory.tendstoNhdsUniqueHxEq m, CongrDistLimUnderTheory.stepPull m,
    fun ℓ => CongrDistLimUnderTheory.limUnderAtTop_5 (m.Δ ℓ), CongrDistLimUnderTheory.limPrimeGt m⟩⟩

end ArithmeticProofFramework
