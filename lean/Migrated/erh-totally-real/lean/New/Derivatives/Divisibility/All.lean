import New.Derivatives.Divisibility.AuxPrimeBlockRows
import New.Derivatives.Divisibility.AuxPrimeBottomStageInterface
import New.Derivatives.Divisibility.AuxPrimeCanonicalBlocks
import New.Derivatives.Divisibility.AuxPrimeCartierBlocks
import New.Derivatives.Divisibility.AuxPrimeCubicalPowers
import New.Derivatives.Divisibility.AuxPrimeCubicalSections
import New.Derivatives.Divisibility.AuxPrimeDieudonne
import New.Derivatives.Divisibility.AuxPrimeMarkedRadii
import New.Derivatives.Divisibility.AuxPrimeObjects
import New.Derivatives.Divisibility.AuxPrimeOriginDisk
import New.Derivatives.Divisibility.AuxPrimePhysicalFrame
import New.Derivatives.Divisibility.AuxPrimePhysicalLine
import New.Derivatives.Divisibility.AuxPrimeRamifiedCartier
import New.Derivatives.Divisibility.AuxPrimeRamifiedFormalGroup
import New.Derivatives.Divisibility.AuxPrimeUnramifiedCartier
import New.Derivatives.Divisibility.AuxPrimeUnramifiedFormalGroup
import New.Derivatives.Divisibility.AuxPrimeUnramifiedRows
import New.Derivatives.Divisibility.AuxPrimeWeightedContract
import New.Derivatives.Divisibility.CMCartier
import New.Derivatives.Divisibility.CMCartierDieudonne
import New.Derivatives.Divisibility.CMCartierFormalGroup
import New.Derivatives.Divisibility.CMCartierMarkedStage
import New.Derivatives.Divisibility.CartierKernelComponent
import New.Derivatives.Divisibility.CartierUnmarkedTorsion
import New.Derivatives.Divisibility.Count
import New.Derivatives.Divisibility.CubicalMultiplication
import New.Derivatives.Divisibility.CubicalOrigin
import New.Derivatives.Divisibility.DivisibilityAssembly
import New.Derivatives.Divisibility.EtaleMultiplication
import New.Derivatives.Divisibility.GeometricCartierLaw
import New.Derivatives.Divisibility.IntegralMarkedDisk
import New.Derivatives.Divisibility.MarkedDiskTranslation
import New.Derivatives.Divisibility.MarkedStageExitChart
import New.Derivatives.Divisibility.MarkedTorsionSpecialization
import New.Derivatives.Divisibility.NormalForm
import New.Derivatives.Divisibility.NullFrames
import New.Derivatives.Divisibility.PatternCount
import New.Derivatives.Divisibility.PatternCountObjects
import New.Derivatives.Divisibility.RatAuxPrimeRankOne
import New.Derivatives.Divisibility.RatCMCartierBounds
import New.Derivatives.Divisibility.SplitWildCMCartier
import New.Derivatives.Divisibility.SplitWildCubicalDisk
import New.Derivatives.Divisibility.SplitWildExitFraction
import New.Derivatives.Divisibility.SplitWildLines
import New.Derivatives.Divisibility.SplitWildWeight
import New.Derivatives.Divisibility.WeightedPatternCount
import New.Derivatives.Vacuum.CubicalChartReading
import New.Derivatives.Vacuum.CubicalLineComparison
import New.Derivatives.Vacuum.MarkedEndpointSections
import New.Derivatives.Vacuum.MarkedEtalePresentation
import New.Derivatives.Vacuum.MarkedGenericFibre
import New.Derivatives.Vacuum.MarkedIntegralTangent
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Vacuum.MarkedOneChartPresentation
import New.Derivatives.Vacuum.MarkedProjectiveReadings
import New.Derivatives.Vacuum.MarkedSquarePresentation
import New.Derivatives.Vacuum.MarkedStageEtalePresentation
import New.Derivatives.Vacuum.MarkedStageRosati
import New.Derivatives.Vacuum.PhysicalEndpointJets

/-!
# Team DIVISIBILITY Aggregator (`h_div`)

Imports every module owned by Team DIVISIBILITY (`carbon-6` lead; `carbon-2`, `carbon-23`,
`carbon-28`), including all 31 `New.Derivatives.Divisibility.*` modules (with the unified Lane D
assembly `DivisibilityAssembly` and general-`k` `CMCartierDieudonne`) together with
`New.Derivatives.Vacuum.PhysicalEndpointJets`, `New.Derivatives.Vacuum.MarkedSquarePresentation`,
`New.Derivatives.Vacuum.MarkedOneChartPresentation`, `New.Derivatives.Vacuum.MarkedEtalePresentation`,
`New.Derivatives.Vacuum.MarkedEndpointSections`, `New.Derivatives.Vacuum.MarkedGenericFibre`,
`New.Derivatives.Vacuum.MarkedProjectiveReadings`, and
`New.Derivatives.Vacuum.MarkedStageEtalePresentation`.

Next consumer: `grh/src/New/Main.lean` (`carbon-27`) and `grh/src/New/Reduction/EndpointInputs.lean`
(`carbon-7`).
-/
