import Lib.GroupScheme.Cubical.PoincareSeries
import Lib.GroupScheme.Raynaud.CMKernelComponents
import Lib.GroupScheme.Raynaud.FormalPointSpecialization
import Lib.GroupScheme.Raynaud.RationalPeriods
import Lib.GroupScheme.Raynaud.TameChartAction
import Lib.GroupScheme.Raynaud.TameRootValuation
import Lib.GroupScheme.Tate.AdjointComparison
import Lib.GroupScheme.Tate.AdjointLimit
import Lib.GroupScheme.Tate.DiagonalisingChart
import Lib.GroupScheme.Tate.ExponentialLimit
import Lib.GroupScheme.Tate.LogDerivativeChain
import Lib.GroupScheme.Tate.LogDerivativeIntegral
import Lib.GroupScheme.Tate.LogDerivativeIntegralOfFreeRows
import Lib.GroupScheme.Tate.LogDerivativeLink
import Lib.GroupScheme.Tate.LogDerivativeUnitOfCube
import Lib.GroupScheme.Tate.MulSeriesJacobian
import Lib.GroupScheme.Tate.MultiplicativeSeries
import Lib.GroupScheme.Tate.RadiusTsum
import New.Derivatives.Sharpness.BlockProducts
import New.Derivatives.Sharpness.BoundAttained
import New.Derivatives.Sharpness.Cases
import New.Derivatives.Sharpness.Couplings
import New.Derivatives.Sharpness.CubicalLevelSections
import New.Derivatives.Sharpness.DescendedWeightBasis
import New.Derivatives.Sharpness.EtaleLevelLine
import New.Derivatives.Sharpness.ExitFractionAverage
import New.Derivatives.Sharpness.ExitFractionCarryRadius
import New.Derivatives.Sharpness.FirstExitFromPoincare
import New.Derivatives.Sharpness.FirstExitRadius
import New.Derivatives.Sharpness.FirstExitRowData
import New.Derivatives.Sharpness.FirstExitScaleNorms
import New.Derivatives.Sharpness.FirstExitScaledExponential
import New.Derivatives.Sharpness.FirstExitScaledExponentialOfStage
import New.Derivatives.Sharpness.FiveCopyFromCube
import New.Derivatives.Sharpness.FiveCopyFromTate
import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Sharpness.GradedQuotientSections
import New.Derivatives.Sharpness.H1Allocation
import New.Derivatives.Sharpness.H1CubicalCharacterBridge
import New.Derivatives.Sharpness.H1FromCharts
import New.Derivatives.Sharpness.H1OffLevelAttainment
import New.Derivatives.Sharpness.H1PrimeSum
import New.Derivatives.Sharpness.HondaSmallPrimeChart
import New.Derivatives.Sharpness.IndicatorSectionTaylor
import New.Derivatives.Sharpness.JetModuleCriterion
import New.Derivatives.Sharpness.LeastValuation
import New.Derivatives.Sharpness.LevelElementLocalSize
import New.Derivatives.Sharpness.LevelPrimeJetImage
import New.Derivatives.Sharpness.LevelPrimePermutationDescent
import New.Derivatives.Sharpness.LowerWitnessAssembly
import New.Derivatives.Sharpness.MarkedNormalizedCharacter
import New.Derivatives.Sharpness.MarkedStageCubicalFrame
import New.Derivatives.Sharpness.NearPairs
import New.Derivatives.Sharpness.OffLevelPrincipalChart
import New.Derivatives.Sharpness.OffLevelSectionReading
import New.Derivatives.Sharpness.OneCopyLevelSections
import New.Derivatives.Sharpness.OneCurve
import New.Derivatives.Sharpness.OriginalIndicatorFourier
import New.Derivatives.Sharpness.OriginalIndicatorSection
import New.Derivatives.Sharpness.PhysicalCharacterValuation
import New.Derivatives.Sharpness.PhysicalIndicatorJetMatrix
import New.Derivatives.Sharpness.PhysicalIndicatorSpan
import New.Derivatives.Sharpness.PhysicalLevelJetField
import New.Derivatives.Sharpness.PhysicalLevelJetImage
import New.Derivatives.Sharpness.PoincareDerivative
import New.Derivatives.Sharpness.PrimitiveLowerWitness
import New.Derivatives.Sharpness.PrincipalSectionLowerWitness
import New.Derivatives.Sharpness.ProductJetFrame
import New.Derivatives.Sharpness.ProjectiveSectionJets
import New.Derivatives.Sharpness.PurePowerOfChain
import New.Derivatives.Sharpness.QuotientSectionExpansions
import New.Derivatives.Sharpness.QuotientSectionJets
import New.Derivatives.Sharpness.RatCubicalFrame
import New.Derivatives.Sharpness.ScaledLogDerivIntegral
import New.Derivatives.Sharpness.SmallPrimeChartConstructor
import New.Derivatives.Sharpness.SpecialFiberQuotientJets
import New.Derivatives.Sharpness.TameCubicalPullback
import New.Derivatives.Sharpness.TameHeisenbergBasis
import New.Derivatives.Sharpness.TameIndicatorSections
import New.Derivatives.Sharpness.TameOrbitReduction
import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Derivatives.Sharpness.TameVacuumChart

/-!
# Team Lower Witness (`h_lw`) Aggregator — `ERH.LowerWitness S`

**Team:** TEAM LOWER WITNESS (lead & aggregator: `carbon-9`; supplier & off-level authors:
`carbon-10`, `carbon-20`, `carbon-32`).
**Target:** `ERH.LowerWitness S` (`New/Derivatives/Sharpness/BoundAttained.lean`), consumer
`ERH.main` (`New/Reduction/OneSidedBound.lean`) via `New/Reduction/EndpointInputs.lean`.
**Aggregator rule (`lead-c` 2026-11-27 03:59 UTC):** imports EVERY file of Team Lower Witness so
the marshal compiles the full team tree on the `Main.lean` closure (via `New/Main.lean`).
Every node below names its **NEXT CONSUMER** and live status (`CONSUMED on Main` vs
`landed, awaiting consumer`).

## Node Register & Next Consumers (63 Sharpness modules + 96 `Lib.GroupScheme` T8 modules LIVE on `Main.lean`)

### A. Core Sharpness Engines & Endpoint Reducers (CONSUMED on `Main.lean`)
1. `OneCurve`: 1-curve Katz divisibility & perturbed cyclic-carry formal-inverse derivative bounds
   (`CyclicCarries.norm_deriv_prod_pow_formalInverse_perturbed_ge`).
   **Next consumer:** `LeastValuation`, `Cases` → `BoundAttained` → `Main`. (**CONSUMED on Main**)
2. `LeastValuation`: multi-copy least valuations, `padicInt_exists_{three,five}_squares_zero`,
   `exists_prod_coeff_ge_of_rescale_prod`.
   **Next consumer:** `BlockProducts`, `Couplings`, `Cases` → `Main`. (**CONSUMED on Main**)
3. `BlockProducts`: disjoint-block power-series allocation (`exists_prod_coeff_ge_of_blocks`).
   **Next consumer:** `Cases` (`exists_coeff_ge_of_classes`, `CyclicBlockFamily.exists_coeff_ge`),
   `GeometricSuppliers` → `Main`. (**CONSUMED on Main**)
4. `Couplings`: varying-rate pattern coupling extraction (`IsPatternCouplingFamily`).
   **Next consumer:** `Cases` (`smallPrime_twelveCopy_of_charts`, `largePrime_twelveCopy_of_charts`)
   → `Main`. (**CONSUMED on Main**)
5. `NearPairs`: physical near-pair matching, exponential tail sharpening, `smallPrimeCommonInt`.
   **Next consumer:** `Cases` → `BoundAttained`, `H1FromCharts` → `Main`. (**CONSUMED on Main**)
6. `Cases`: unified multi-cycle `CyclicBlockFamily` & `CyclicUnitFamily` across ALL FIVE chart
   regimes (`FixedSupportChartData`, `AuxPrimeChartData`, `LargePrimeMidChartData`,
   `LargePrimeHighChartData`, `SmallPrimeChartData`), `fiveRegime_formal_witness_of_charts`.
   **Next consumer:** `BoundAttained`, `H1FromCharts` → `EndpointInputs` → `Main`.
   (**CONSUMED on Main**)
7. `JetModuleCriterion`: finite jet-module inclusion criterion (`JetIdx`, `JetSpace`,
   `jetFrameLattice`, `norm_sandwich_of_jetInclusion`).
   **Next consumer:** `LevelPrimeJetImage`, `BoundAttained`, `GeometricSuppliers` → `Main`.
   (**CONSUMED on Main**)
8. `LevelPrimeJetImage`: split level-prime small-jet exactness (`levelPrime_smallJet_exact_general`)
   and Poincaré/cubical unit lattice saturation.
   **Next consumer:** `BoundAttained`, `GeometricSuppliers` → `Main`. (**CONSUMED on Main**)
9. `BoundAttained`: `ERH.LowerWitness S`, `ERH.lowerWitness_rat`,
   `ERH.lowerWitness_of_fiveRegime_thetaModel`, `ERH.lowerWitness_of_thetaModel_offLevel_suppliers`.
   **Next consumer:** `New.Reduction.OneSidedBound` (`ERH.main`), `New.Reduction.EndpointInputs`
   (`ERH.main_of_thetaModel*`) → `Main`. (**CONSUMED on Main**)
10. `GeometricSuppliers`: `FixedMarginalFiniteJetImage{,OffLevel}`, `H1LocalFormalModuleBound`,
    `H1FormalModuleAttainment`, unconditional level-prime FJ & H.1 discharge, §10 quaternion
    engine, §12 exact multiple-coupling Poincaré coefficient theorem eqs. (10)–(11),
    `exists_lowerWitness_of_thetaModel_suppliers`.
    **Next consumer:** `BoundAttained`, `H1FromCharts`, `EndpointInputs` → `Main`.
    (**CONSUMED on Main**)

### B. H.1 Exit Sums, Multi-Cycle Actual Chart Constructor, & Direct Allocation
11. `H1PrimeSum`: datum exit sum `D.exitSum W` & prime-sum average `two_mul_sum_avg_exitSum_le`.
    **Next consumer:** `ExitFractionAverage`, `H1FromCharts` → `EndpointInputs` → `Main`.
    (**CONSUMED on Main**)
12. `ExitFractionAverage`: unconditional all-prime inertia-averaged exit fraction
    `New.Data.isExitWeight_exitFraction` (closing ramified `p ∣ discr k`).
    **Next consumer:** `H1FromCharts` (`ofEnvelopeChartsExitFraction`),
    `SmallPrimeChartConstructor` → `EndpointInputs` → `Main`. (**CONSUMED on Main**)
13. `SmallPrimeChartConstructor`: canonical `PermCycleDecomp`, `NativeCMWord.radius_recurrence`,
    unconditional exit-sum equality `sum_frobExitSet_clipped_eq_exitSum_exitFraction`,
    canonical scales/unit series, and multi-cycle `ActualSmallPrimeChart.toSmallPrimeChartData_of_iso`.
    **Next consumer:** `H1FromCharts` (`HasPowerOneCharts.ofActualSmallPrime`,
    `allDataH1LocalFormalModuleBound_of_actualSmallPrimeCharts`) → `EndpointInputs` → `Main`.
    (**CONSUMED on Main**)
14. `H1FromCharts`: `IsPowerOneRealized`, `IsOneCopyRealized.isPowerOneRealized`,
    `H1LocalFormalModuleBound.ofEnvelopeChartsExitFraction`,
    `allDataH1LocalFormalModuleBound_of_actualSmallPrimeCharts`.
    **Next consumer:** `New.Reduction.EndpointInputs` (`ERH.main_of_thetaModel_of_envelopeCharts`)
    → `Main`. (**CONSUMED on Main**)
15. `H1Allocation`: complete 3-regime direct 5-copy H.1 allocation engine against `h1ErrorEnvelope`
    with ZERO cyclic charts — selected-start masking (`maskX`/`maskDiag`, `#1872` 05:23Z,
    `norm_coeff_poincare_eq_of_masked_unitCoupling`, `exists_mem_powerOneMarginalImage_ge_of_masked_exitRates`),
    direct large-prime (`p > D.k` eq. (12), `DirectLargePrimeData`), direct small-prime (`3 ≤ p ≤ D.k`
    eq. (13), `DirectSmallPrimeData`), direct bad-support (`p ∈ S_bad` eq. (14), `DirectBadSupportData`),
    and unified canonical-support assembly (`H1LocalFormalModuleBound.ofFiveCopyEngines`,
    `allDataH1LocalFormalModuleBound_of_fiveCopyEngines`).
    **Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `FiveCopyFromTate`,
    `carbon-10` off-level H.1 producer (`H1FormalModuleAttainment`, matching T8 `erh-17`/`erh-13`).
    (**CONSUMED on Main**)
15a. `HondaSmallPrimeChart`: general-`k` pure formal Honda logarithm/exponential
    (`hasWeightedDerivs_hondaScaledDelta`, `subst_hondaLog_hondaExp`), general-`k` multivariable
    Honda's Lemma (`dwork_pow_sub_pow_dvd`, `exists_integral_honda_comparison`,
    `hondaExp_eq_subst_of_frobEndo`), and general-`k` Block-2 constructor
    `ActualSmallPrimeChart.of_hondaBlock2`.
    **Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `ActualSmallPrimeChart`
    physical Block-2 producers (`C/END-28`). (**CONSUMED on Main**)
15b. `FiveCopyFromCube`, `PoincareDerivative`, `FirstExitFromPoincare`, `H1CubicalCharacterBridge`,
    `FiveCopyFromTate` (+ all 94 `Lib.GroupScheme.{Cubical,Raynaud,Tate}` T8 modules): complete
    cubical-frame & Raynaud–Tate → direct 5-copy H.1 bridge (`HasCubicalFrameAt`,
    `hasCubicalFrameAt_of_chart`, `exists_fiveCopy_of_integral`, `exists_fiveCopy_poincare`,
    `exists_derivative_of_poincare`, `firstExit_of_cubicalFrame`,
    `subst_formalCharacter_eq_expLinearSeries`, `exists_fiveCopy_of_formalCharacter`,
    `DirectBadSupportData.of_cubicalFrame_{formalCharacter,auxPrimeCartier_formalCharacter}`,
    `DirectSmallPrimeData.of_cubicalFrame_{poincare_and_formalCharacter,noNearPairs_formalCharacter}`,
    `DirectLargePrimeData.of_cubicalFrame_formalCharacter`,
    `allDataH1LocalFormalModuleBound_of_cubicalFrame{,_tate}`,
    and direct proof-term bridges consuming `Tate.LieVariableBridge.isLeastDegUnit_all_variables`
    and `Tate.CpCharacterValuation.norm_dlog_character_of_eigenbasis_Cp`).
    **Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `carbon-10` off-level
    `H1FormalModuleAttainment`, `ERH.lowerWitness_of_thetaModel_geometricSuppliers` (`EndpointInputs`).
    (**CONSUMED on Main**)
15b. `RatCubicalFrame`: 1D elliptic-curve Theorem of the Cube `New.CMLattice.theta_cube_mem_multiSeriesRing`
    for all primes (incl. `p = 2, d`) via the exact totally symmetric rational formula `cubeNum / D`,
    plus unconditional `k = ℚ` cubical-frame witnesses
    `ERH.GeometricSuppliers.hasCubicalFrameAt_of_ratUnitSeries_ratCoordSeries` and
    `ERH.GeometricSuppliers.hasCubicalFrameAt_thetaModel_rat` for every prime `p` coprime to `P.q₁ s`.
    **Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `FiveCopyFromCube`,
    `H1CubicalCharacterBridge`, `FiveCopyFromTate`. (**CONSUMED on Main**)
15c. `MarkedStageCubicalFrame`: ALL-PRIME (including `p = 2`!) general-`k` cubical frame (via
    unsquared integral `Pic.CubeLaw` from `integralCubeLaw_of_markedThetaPowers`) + all integral
    `𝓞 (P.E s)`-endomorphisms (incl. `Sp`) directly from BOTH `PrincipalOffLevelLocalChart` AND
    the frozen `M1` contract `ERH.JointStageRealization` (`hasCubicalFrameAt_and_endomorphisms_of_jointStageRealization`,
    `hasCubicalFrameAt_of_jointStageRealization`, `exists_mulByP_of_jointStageRealization`,
    `eq_of_mulByP_subst_X`, ZERO `hu`/`hp3`/`hX_int`/`hX_det`/`sepTan₃`/`hU0_all`!).
    **Next consumer:** `H1OffLevelAttainment`, `LowerWitnessAssembly`, `New.Derivatives.Sharpness.All`
    → `EndpointInputs` → `Main`. (**CONSUMED on Main**)
15d. `PhysicalCharacterValuation`, `ExitFractionCarryRadius`, `H1OffLevelAttainment`,
    `MarkedNormalizedCharacter`, `FirstExitRadius`, `FirstExitRowData`, `FirstExitScaleNorms`,
    `FirstExitScaledExponential`, `FirstExitScaledExponentialOfStage`, `ScaledLogDerivIntegral`
    (+ `Tate.LogDerivativeIntegral*`): `carbon-10` / `erh-13` / `erh-10` / `erh-30` all-prime
    physical eq. (5) character valuation, exact `CarryWeight.radius ↔ exitFractionAt` identity,
    all-prime/unramified character realizations on `ERH.JointStageRealization`, étale-cycle CRT
    constructor, 4-regime `H1LocalFormalData`, & first-exit H.1 nodes.
    **Next consumer:** `LowerWitnessAssembly`, `H1CubicalCharacterBridge`, `New.Derivatives.Sharpness.All`
    → `Main`. (**CONSUMED on Main**)
15e. `LowerWitnessAssembly` (`EF-PLAN-002` `C-LOWER-ASSEMBLE` / `L4`, `carbon-9` -> `carbon-7`):
    unified zero-`localCharts`, zero-`sepTan₃`, zero-character `ERH.LowerWitness` assemblies on
    `ERH.JointStageRealization` (`fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization`,
    `allDataH1LocalFormalModuleBound_of_jointStageRealization_{directEngines,dlog,tate}`,
    `lowerWitness_of_jointStageRealization_{directEngines,dlog,tate}`), combining `carbon-20`
    `TamePrincipalOffLevel` FJ + `carbon-10` `H1OffLevelAttainment` all-prime/unramified characters
    & étale-cycle constructor + `carbon-9` `MarkedStageCubicalFrame` all-prime cubical frame on
    the SAME `R` and `hFJ_proj`.
    **Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `EndpointInputs`
    (`ERH.main_of_thetaModel_cubicalSections`, receiver `carbon-7`). (**CONSUMED on Main**)

### C. Physical Level-Prime & Off-Level Finite-Jet (`hFJ`) Stack
16. `LevelPrimePermutationDescent`, `DescendedWeightBasis`, `OneCopyLevelSections`,
    `ProductJetFrame`, `GradedQuotientSections`, `QuotientSectionJets`,
    `QuotientSectionExpansions`, `SpecialFiberQuotientJets`, `OriginalIndicatorSection`,
    `OriginalIndicatorFourier`, `PhysicalIndicatorJetMatrix`, `PhysicalIndicatorSpan`,
    `PhysicalLevelJetField`, `PhysicalLevelJetImage`: 14-file physical level-prime & off-level
    jet-matrix stack.
    **Next consumer:** `GeometricSuppliers` (`fixedMarginalFiniteJetImageAt_of_levelSections`,
    `fixedMarginalFiniteJetImageAt_of_offLevelSections`), `PrincipalSectionLowerWitness`
    → `EndpointInputs` → `Main`. (**CONSUMED on Main**)
17. `PrimitiveLowerWitness`: primitive section content & unit vacuum ratio into lower witness.
    **Next consumer:** `PrincipalSectionLowerWitness`, `EndpointInputs`.
    (**landed, awaiting consumer**)
18. `PrincipalSectionLowerWitness`: `HasIntegralLevelMap.integralVacuum`,
    `PrincipalThetaModel.ordinarySectionModel`, `ERH.lowerWitness_of_principalThetaSections`.
    **Next consumer:** `EndpointInputs` / principal theta-section lower-witness caller.
    (**landed, awaiting consumer**)
19. `LevelElementLocalSize`: exact `p`-adic valuation of `D_β` at level primes
    (`ERH.exists_unit_levelScale`).
    **Next consumer:** `PhysicalLevelJetImage` / `LevelPrimeJetImage.levelPrime_smallJet_exact_general`
    level-scale unit discharge. (**landed, awaiting consumer**)
20. `CubicalLevelSections`, `ProjectiveSectionJets`, `EtaleLevelLine`: finite level sections on
    the integral cubical host, first jets, & étale descended level line.
    **Next consumer:** `OffLevelSectionReading`, `TamePrincipalOffLevel` → `EndpointInputs` → `Main`.
    (**CONSUMED on Main**)
21. `IndicatorSectionTaylor`, `TameIndicatorSections`, `TameCubicalPullback`, `TameOrbitReduction`,
    `TameVacuumChart`, `TameHeisenbergBasis`, `TamePrincipalOffLevel`, `OffLevelSectionReading`:
    complete 1-copy → 12-copy off-level `FixedMarginalFiniteJetImageOffLevel` stack (`carbon-20`,
    `carbon-32`, `erh-5`).
    **Next consumer:** `EndpointInputs` (`ERH.main_of_thetaModel_oneCopyCubicalCharts`,
    `ERH.main_of_thetaModel_oneStage_*`) → `Main`. (**CONSUMED on Main**)
-/
