-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.LFunctions.GammaFactors.RankinSelbergData
namespace BaseChangeAndInduction
theorem g_all : GammaFactorDependsOnSupports ∧ GamOps ∧ DivLoc ∧ LFactorDividesSupportProduct := ⟨gamLE, gamOps, divLoc, lDiv⟩
end BaseChangeAndInduction
