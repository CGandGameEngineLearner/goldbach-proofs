# Sources for TF-005, TF-006, TF-008 and TF-027

这四题移植了本仓库发布的 Thomas–Fermi–Choquard 项目 Lean 4.32.1 参考证明，文件对应关系见下文。

The proofs come from the Thomas–Fermi–Choquard (TFC) project. The
[porting guide](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/243c7a8980cd5688cb28803d8a461ec88d290945/research/notes/tfc-local-lean-support.md)
describes the original results. `@lXiaoSel1` contributed the reference archive
to [CGandGameEngineLearner/goldbach-proofs in commit
`243c7a8980cd5688cb28803d8a461ec88d290945`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/243c7a8980cd5688cb28803d8a461ec88d290945),
which also credits Claude Opus 5.5 as co-author. The archived modules used
here do not identify individual authors or carry separate copyright or
attribution notices.

- [`research/notes/tfc-reference-proofs/TFC-lean-4.32.1-source.zip`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/243c7a8980cd5688cb28803d8a461ec88d290945/research/notes/tfc-reference-proofs/TFC-lean-4.32.1-source.zip)
- [Archive SHA-256](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/243c7a8980cd5688cb28803d8a461ec88d290945/research/notes/tfc-reference-proofs/tfc-old-lean-source.json) `b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0`
- [Apache License 2.0 at that commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/243c7a8980cd5688cb28803d8a461ec88d290945/LICENSE), reproduced in [LICENSE](LICENSE).

## Files and changes

The port updates the proofs from Lean 4.32.1 to 4.36.0, changes the `TFC`
namespace to `TfcTf000`, redirects imports and adjusts proofs for Mathlib
changes. The entry files translate the task definitions into the predicates
used by the original theorems.

For TF-005, TF-006 and TF-027, every helper `Name.lean` in the linked
directory comes from `TFC/Name.lean` in the archive. TF-008 combines
multiple source files as shown below.

| Task and entry file | Helpers | Original result and local use |
| --- | --- | --- |
| [`L-tfc-tf-005`](Tf005.lean) | [55 files](Tf005/) | `TFC/P2MassOriginalUniqueness.lean` gives uniqueness up to translation and almost-everywhere equality for centered radial profiles at p = 2, q ≥ 4. |
| [`L-tfc-tf-006`](Tf006.lean) | [86 files](Tf006/) | `TFC/P2FractionalOriginalUniqueness.lean` gives both conclusions for p = 2, 0 < α < min(2, N) and 4N/(N + α) < q < 4. The port also renames the private lemma `native_comparison_hasFDerivAt` to `generic_comparison_hasFDerivAt`. |
| [`L-tfc-tf-008`](Tf008.lean) | [48 files](Tf008/) | `TFC/NearNewtonUniqueness.lean` supplies a uniform interval around α = 2 and both uniqueness conclusions. |
| [`L-tfc-tf-027`](Tf027.lean) | [44 files](Tf027/) | `TFC/AlphaZeroStrongNorm.lean` and `TFC/AlphaZeroCriticalSeparation.lean` give strong convergence for q > 2p and density separation for q = 2p as α tends to zero. |

## TF-008 source files

The 173 names below each stand for `TFC/Name.lean` in the archive.
Within each local file they follow the order of sections `S01`, `S02` and so on.

| Local file | Source modules in section order |
| --- | --- |
| [`Pack01.lean`](Tf008/Pack01.lean) | `AlphaZeroCorrelation`, `AlphaZeroKernelConstants`, `CriticalProfileHelly`, `NearNewtonSpace`, `NewtonPohozaev`, `NewtonRadial`, `OriginalCore`, `OriginalRadial` |
| [`Pack02.lean`](Tf008/Pack02.lean) | `P2FractionalConstants`, `P2FractionalParameters`, `P2MassMoments`, `P2MassPotentialOrder` |
| [`Pack03.lean`](Tf008/Pack03.lean) | `AlphaZeroCorrelationIntegral`, `AlphaZeroPolar`, `AlphaZeroYoung`, `NewtonHarmonic`, `NewtonRepresentation`, `NewtonScalarSigns`, `P2FractionalExtensionKernel`, `P2FractionalGaussianMixture` |
| [`Pack04.lean`](Tf008/Pack04.lean) | `P2FractionalGroundPotential`, `P2MassScaling` |
| [`Pack05.lean`](Tf008/Pack05.lean) | `AlphaZeroCutoff`, `AlphaZeroQuotient`, `NearNewtonRieszDecay`, `NearNewtonYoung`, `NewtonAngular` |
| [`Pack06.lean`](Tf008/Pack06.lean) | `NewtonKernelSpaces`, `NewtonShellHarmonic`, `NewtonSphereNull`, `P2FractionalHeightDerivative`, `P2FractionalKernelPDE`, `P2FractionalPoissonMass`, `P2MassEnvelope` |
| [`Pack07.lean`](Tf008/Pack07.lean) | `AlphaZeroBall`, `AlphaZeroBallRay`, `AlphaZeroMoments`, `NearNewtonRieszMap`, `NewtonKernelIVP`, `NewtonRadialHarmonic` |
| [`Pack08.lean`](Tf008/Pack08.lean) | `P2FractionalKernelBounds`, `P2MassDensity` |
| [`Pack09.lean`](Tf008/Pack09.lean) | `AlphaZeroBallFinitePart`, `AlphaZeroInteractionBounds`, `AlphaZeroStrictScalar`, `NearNewtonRieszCompact` |
| [`Pack10.lean`](Tf008/Pack10.lean) | `NearNewtonRieszParameter`, `NewtonShellInterior`, `P2FractionalEnergyKernelBounds`, `P2FractionalSpatialConvolution`, `P2MassHeightBasics` |
| [`Pack11.lean`](Tf008/Pack11.lean) | `AlphaZeroBallLimit`, `AlphaZeroCriticalIdentity`, `AlphaZeroThreshold`, `NewtonShellExterior`, `P2MassHeightDerivative` |
| [`Pack12.lean`](Tf008/Pack12.lean) | `AlphaZeroCriticalCorrelation`, `AlphaZeroCriticalFarTails`, `AlphaZeroGroundCapture`, `NewtonShellBoundary`, `P2MassHeightInverse` |
| [`Pack13.lean`](Tf008/Pack13.lean) | `AlphaZeroCriticalFatou`, `AlphaZeroPhaseCapture`, `NewtonConvolution`, `P2MassHeightPrimitive` |
| [`Pack14.lean`](Tf008/Pack14.lean) | `AlphaZeroPhaseVolume`, `AlphaZeroRadialPhase`, `NewtonOriginal`, `P2MassHeightLayers` |
| [`Pack15.lean`](Tf008/Pack15.lean) | `AlphaZeroBallDifference`, `NewtonDifferentiation`, `P2MassGroundHeight` |
| [`Pack16.lean`](Tf008/Pack16.lean) | `AlphaZeroCriticalBallLayer`, `NewtonTail`, `P2FractionalDensity` |
| [`Pack17.lean`](Tf008/Pack17.lean) | `AlphaZeroCriticalFarConvergence`, `NewtonCenter`, `P2FractionalPoissonTrace` |
| [`Pack18.lean`](Tf008/Pack18.lean) | `AlphaZeroCriticalUpperLimit`, `AlphaZeroFixedTrialFirstOrder`, `NewtonCenterSecond`, `NewtonInterior`, `P2FractionalConormalFlux` |
| [`Pack19.lean`](Tf008/Pack19.lean) | `AlphaZeroCutoffForm`, `AlphaZeroInteriorTrial`, `NewtonMonotonicity`, `P2FractionalEnergyGradient` |
| [`Pack20.lean`](Tf008/Pack20.lean) | `AlphaZeroTrialRoot`, `NewtonCompact`, `P2FractionalEnergyLocal` |
| [`Pack21.lean`](Tf008/Pack21.lean) | `AlphaZeroTrialMoments`, `AlphaZeroTrialPairing`, `NewtonInverseRadius`, `NewtonReaction`, `P2FractionalEnergySpatialTail` |
| [`Pack22.lean`](Tf008/Pack22.lean) | `AlphaZeroTrialVariation`, `NewtonInverseEquation`, `NewtonPrimitive` |
| [`Pack23.lean`](Tf008/Pack23.lean) | `AlphaZeroTrialRestoring`, `NewtonInverseEndpoint`, `NewtonSourceAsymptotics`, `NewtonSourceSigns` |
| [`Pack24.lean`](Tf008/Pack24.lean) | `AlphaZeroCriticalSeparation`, `NewtonCompactIVP`, `NewtonLevelPohozaev`, `NewtonSubcriticalTailInputs` |
| [`Pack25.lean`](Tf008/Pack25.lean) | `CriticalProfileDefinitions`, `NearNewtonParameters`, `NewtonCompactIdentity`, `NewtonCompactPohozaev`, `NewtonComparisonEquations`, `NewtonInteriorIVP`, `NewtonKernelCoefficient` |
| [`Pack26.lean`](Tf008/Pack26.lean) | `NewtonPohozaevTail`, `NewtonSecondTail` |
| [`Pack27.lean`](Tf008/Pack27.lean) | `CriticalProfileGroundNormalization`, `CriticalProfileRoots`, `NearNewtonInteraction`, `NearNewtonScalar`, `NewtonInteriorIdentity` |
| [`Pack28.lean`](Tf008/Pack28.lean) | `NewtonInverseSecondTail`, `NewtonKernelDensity`, `NewtonKernelFlux`, `NewtonKernelInverse`, `NewtonSubcriticalPohozaev` |
| [`Pack29.lean`](Tf008/Pack29.lean) | `CriticalProfilePowerConvergence`, `CriticalProfileRadialEnvelope`, `NearNewtonNemytskii`, `NearNewtonSharpConstant` |
| [`Pack30.lean`](Tf008/Pack30.lean) | `NewtonCenterUniqueness`, `NewtonComparisonForcing`, `NewtonKernelCenter`, `NewtonKernelIntegralRepresentation`, `NewtonKernelPohozaev` |
| [`Pack31.lean`](Tf008/Pack31.lean) | `NewtonKernelRepresentation`, `NewtonTailUniqueness` |
| [`Pack32.lean`](Tf008/Pack32.lean) | `CriticalProfileExterior`, `CriticalProfileRadialExtraction`, `NearNewtonGroundMoments`, `NearNewtonNonlinearMap` |
| [`Pack33.lean`](Tf008/Pack33.lean) | `NearNewtonPowerConvolution` |
| [`Pack34.lean`](Tf008/Pack34.lean) | `NewtonComparisonPropagation`, `NewtonKernelCenterEndpoint`, `NewtonKernelIntegralRegularity` |
| [`Pack35.lean`](Tf008/Pack35.lean) | `NewtonKernelObstruction`, `NewtonKernelSecondTail`, `NewtonKernelZeroTail` |
| [`Pack36.lean`](Tf008/Pack36.lean) | `CriticalProfileRadialCompactness`, `NearNewtonAnchor`, `NearNewtonRadialExtraction`, `NewtonComparisonLastCritical`, `NewtonKernelCenterSigns`, `NewtonKernelIntegralWeights` |
| [`Pack37.lean`](Tf008/Pack37.lean) | `NewtonKernelTailEndpoint` |
| [`Pack38.lean`](Tf008/Pack38.lean) | `CriticalProfileIntermediateCompactness`, `NewtonCompactUniqueness`, `NewtonKernelSign`, `NewtonSubcriticalUniqueness` |
| [`Pack39.lean`](Tf008/Pack39.lean) | `NearNewtonIntermediate`, `NewtonKernelDifferential`, `NewtonUniqueness` |
| [`Pack40.lean`](Tf008/Pack40.lean) | `NearNewtonDensityConvergence`, `NewtonKernelIntegral` |
| [`Pack41.lean`](Tf008/Pack41.lean) | `NearNewtonFixedInteraction`, `NearNewtonLinearization` |
| [`Pack42.lean`](Tf008/Pack42.lean) | `NearNewtonLocalBranch`, `NearNewtonNoLoss` |
| [`Pack43.lean`](Tf008/Pack43.lean) | `NearNewtonUniformRegularity` |
| [`Pack44.lean`](Tf008/Pack44.lean) | `NearNewtonGroundDecay` |
| [`Pack45.lean`](Tf008/Pack45.lean) | `NearNewtonPotentialConvergence` |
| [`Pack46.lean`](Tf008/Pack46.lean) | `NearNewtonLimitGround` |
| [`Pack47.lean`](Tf008/Pack47.lean) | `NearNewtonCapture` |
| [`Pack48.lean`](Tf008/Pack48.lean) | `NearNewtonUniqueness` |
