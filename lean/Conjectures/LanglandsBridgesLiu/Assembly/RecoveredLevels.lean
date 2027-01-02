import Conjectures.LanglandsBridgesLiu.Assembly.RecoveredAuto
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedIntegralModelComparison
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedIntegralCoordinateEquivalence
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedDominantReduction

namespace LiuGlobalTransfer
set_option maxHeartbeats 80000000
set_option maxRecDepth 32000

theorem recoveredModelComparison : DeskComparison :=
  Conjectures.LanglandsBridges.V4UnramifiedIntegralModelComparison

theorem recoveredIntegralCoordinates : DeskCurrent1 :=
  Conjectures.LanglandsBridges.V4UnramifiedIntegralCoordinateEquivalence

theorem recoveredDominance : DominantIntegralTask :=
  Conjectures.LanglandsBridges.V4UnramifiedDominantReduction

theorem integralLevelsFromComparison : DeskCurrent1 :=
  levelsFromComparison recoveredModelComparison

theorem integralLevelsFromDominance : DeskCurrent1 :=
  integralOfDominant recoveredDominance

theorem bothFromTraceAndRealization (trace : DeskCurrent3) (realize : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished recoveredIntegralCoordinates trace realize

theorem bothFromInterpolationAndDetection (source : Interpolation) (target : FiniteDetection) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothOfInterpolation integralLevelsFromComparison source (rootedFromDetection target)

theorem bothFromExcursionAndDetection (source : BoundedCharacters) (target : FiniteDetection) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothOfBounded integralLevelsFromDominance source (rootedFromDetection target)

#print axioms recoveredModelComparison
#print axioms recoveredIntegralCoordinates
#print axioms recoveredDominance
#print axioms integralLevelsFromComparison
#print axioms integralLevelsFromDominance
#print axioms bothFromTraceAndRealization
#print axioms bothFromInterpolationAndDetection
#print axioms bothFromExcursionAndDetection
end LiuGlobalTransfer
