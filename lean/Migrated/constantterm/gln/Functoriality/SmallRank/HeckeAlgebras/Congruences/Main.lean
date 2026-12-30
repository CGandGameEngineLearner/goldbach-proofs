-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.HeckeAlgebras.Congruences.GeometricSums
import Functoriality.SmallRank.HeckeAlgebras.Congruences.UnitriangularGenerators
import Functoriality.SmallRank.HeckeAlgebras.Congruences.WeightedAdjoint
import Functoriality.SmallRank.HeckeAlgebras.Congruences.DoubleCosets
import Functoriality.SmallRank.HeckeAlgebras.Congruences.CongruentCharacters
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime

namespace CellEstimates.HeckeCongruences

theorem main_shortSum : ShortSum := shortSum
theorem main_thm62Matrix : HeckeAlgebraConnectedMatrixForm := thm62Matrix
theorem main_thm62Group : HeckeAlgebraConnectedGroupForm := thm62Group
theorem main_glGen : GLGeneratedByIntegralAndUniformizer := glGen
theorem main_cor64Alg : MinimalPrimesChainConnected := cor64Alg
theorem main_cor64Group : HeckeAlgebraMinimalPrimesConnected := cor64Group
theorem main_iotaInduces : IotaInduces := iotaInduces
theorem main_lemma51 : RelevantDoubleCosetMirabolic := lemma51
theorem main_remark59 : TwistedSatakeNonvanishing := remark59
theorem main_remark59Two : TwistedSatakeCounterexampleTwo := remark59Two
theorem main_lemma11 : ConjugateInertiaRestrictions := lemma11

end CellEstimates.HeckeCongruences
