import Lib.Weil.DualPair.TwoTargetsCharacters
import New.Derivatives.Vacuum.CMReciprocityTransport
import New.Derivatives.Vacuum.CanonicalStageHeightSum
import New.Derivatives.Vacuum.ConjugateAssembly
import New.Derivatives.Vacuum.ConjugateDatum
import New.Derivatives.Vacuum.ConjugateHostEndpoint
import New.Derivatives.Vacuum.ConjugateJetReduction
import New.Derivatives.Vacuum.GeometricCMJetConjugation
import New.Derivatives.Vacuum.MarkedConjugateComparisonMaps
import New.Derivatives.Vacuum.MarkedCotangentHeight
import New.Derivatives.Vacuum.MarkedPolarizedEndpoint
import New.Derivatives.Vacuum.MarkedPolarizedGenericTwist
import New.Derivatives.Vacuum.MarkedQuadraticConjugation
import New.Derivatives.Vacuum.MarkedScaleEquivariance
import New.Derivatives.Vacuum.MarkedScaledEndpoint
import New.Derivatives.Vacuum.MarkedScaledRowConstancy
import New.Derivatives.Vacuum.MarkedWithinRowConstancy
import New.Derivatives.Vacuum.TateReciprocityWeilData
import New.Derivatives.Vacuum.UnconditionalCMScaleConstancy
import New.Derivatives.Vacuum.YuanZhangDiscriminant
import New.Derivatives.Vacuum.YuanZhangHeights

/-!
# Team CONJUGATE DATUM Aggregator (`ConjugateAll`)

Aggregates every landed Team CONJUGATE DATUM and standalone Team E T10 Reflex/Tate arithmetic
module (34 `Lib.CM.*` / `New.Reduction.Data.*` Milne 10.6 & 10.9 modules,
`TateReciprocityWeilData`, `CMReciprocityTransport`, `GeometricCMJetConjugation`,
`ConjugateJetReduction`, `YuanZhangDiscriminant`, `YuanZhangHeights`,
`MarkedCotangentHeight`, `ConjugateDatum`, and `TwoTargetsCharacters`) into a single root import
for `New.Main` (`lead-c 04:55 UTC #4`, `carbon-31` WIRE-LIST item 5).
-/
