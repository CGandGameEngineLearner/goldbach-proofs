import Lib.CM.Colmez.CMLiftInvariance
import Lib.CM.Colmez.CMIsogenyInvariance
import Lib.CM.Colmez.CMTransportInvariance
import Lib.CM.Colmez.ChartScalePeriods
import Lib.CM.Colmez.CyclicLatticeTransport
import Lib.CM.Colmez.CyclicTangentOfCotangent
import Lib.CM.Colmez.GenericFibreHeight
import Lib.CM.Colmez.HodgeDualAdjoint
import Lib.CM.Colmez.HodgeDualIsogeny
import Lib.CM.Colmez.HodgeDualPeriods
import Lib.CM.Colmez.HodgeDualTheorem23
import Lib.CM.Colmez.HodgeDualTransport
import Lib.CM.Colmez.HodgeLine
import Lib.CM.Colmez.LieLatticeLocalBasis
import Lib.CM.Colmez.LieLatticeReduction
import Lib.CM.Colmez.PELGlobalModel
import Lib.CM.Colmez.PELHodgeType
import Lib.CM.Colmez.PrimeToPElements
import Lib.CM.Colmez.QuaternionSimilitudes
import Lib.CM.Colmez.TransportLifts
import New.Colmez.AdelicThetaDiagonal
import New.Colmez.AdelicThetaSimilitude
import New.Colmez.AdelicWeilDatumRational
import New.Colmez.ColmezMarkedScaleMean
import New.Colmez.DerivativeConstant
import New.Colmez.GaussianLatticePoisson
import New.Colmez.GlobalIntertwiningComplex
import New.Colmez.HodgeDualMember
import New.Colmez.IwasawaInvariantsReal
import New.Colmez.KeyLemmaOfApproximation
import New.Colmez.KeyLemmaPseudoTheta
import New.Colmez.LocalCosetIntegral
import New.Colmez.LocalHeightComparison
import New.Colmez.LocalIntersectionSplit
import New.Colmez.LocalIntersectionSplitS2
import New.Colmez.LocalIntertwining
import New.Colmez.LocalIntertwiningConvergence
import New.Colmez.LocalWeilGL2Hom
import New.Colmez.LocalWeilSmooth
import New.Colmez.LocalWeilTensor
import New.Colmez.LocalWeilUnramified
import New.Colmez.MarkedPeriodMeans
import New.Colmez.PELScalarExtension
import New.Colmez.PicardKernelBaseChange
import New.Colmez.PicardParameterSpecialization
import New.Colmez.PseudoThetaRepresentative
import New.Colmez.RealHolomorphicProjection
import New.Colmez.RealWeilGL2
import New.Colmez.RealWhittakerSection
import New.Colmez.RealWhittakerSimilitude
import New.Colmez.TypeLatticeIndex
import New.Derivatives.Vacuum.BottomCMHeightFibre
import New.Derivatives.Vacuum.BottomModelCyclicLie
import New.Derivatives.Vacuum.BottomVarietyModelEigenChart
import New.Derivatives.Vacuum.CMVarietyModelEigenChart
import New.Derivatives.Vacuum.CommonGenericFibreCyclicLie
import New.Derivatives.Vacuum.CyclicLieBaseChange
import New.Derivatives.Vacuum.CyclicLieFieldIso
import New.Derivatives.Vacuum.DualPeriodPairData
import New.Derivatives.Vacuum.DualPeriodPairHom
import New.Derivatives.Vacuum.EigenChartPeriodDatum
import New.Derivatives.Vacuum.HodgeDualPeriodTables
import New.Derivatives.Vacuum.HodgeDualTheorem22
import New.Derivatives.Vacuum.HodgeSelfDualRealLattice
import New.Derivatives.Vacuum.HostModelCyclicLieCanonical
import New.Derivatives.Vacuum.IntegralCMStageIndex
import New.Derivatives.Vacuum.IsogenyCyclicLie
import New.Derivatives.Vacuum.IterProdPowObj
import New.Derivatives.Vacuum.MarkedDeterminantOfPeriodData
import New.Derivatives.Vacuum.PrimitiveChartExists
import New.Derivatives.Vacuum.YuanZhangCyclicLieOfRaynaud
import New.Derivatives.Vacuum.YuanZhangDiscriminant
import New.Derivatives.Vacuum.YuanZhangHodgeBridge
import New.Derivatives.Vacuum.YuanZhangJointBridge
import New.Derivatives.Vacuum.YuanZhangLieLatticeRows
import New.Derivatives.Vacuum.YuanZhangLocalBasis
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import New.Derivatives.Vacuum.YuanZhangPrimitiveBridge
import New.Derivatives.Vacuum.YuanZhangRatHeight
import New.Derivatives.Vacuum.YuanZhangScaledBridge
import New.Derivatives.Vacuum.YuanZhangStageCyclicIndex
import New.Derivatives.Vacuum.YuanZhangStageIndex

/-!
# Team CONJUGATE DATUM — Yuan–Zhang / Averaged Colmez Sub-Aggregator (`YuanZhangAll`)

Single import aggregating EVERY landed Yuan–Zhang / Averaged Colmez module in Team CONJUGATE DATUM
and Team E T4 (`#1859`) — ALL **268** modules LIVE on `Main.lean` via `New.Reduction.EndpointInputs`:
* `YuanZhangHeights`, `YuanZhangDiscriminant`, `YuanZhangAnalytic`, `YuanZhangFaltingsHeight`
  (embedding-free CM-typed `ERH.BottomCMModelFamily`), `YuanZhangProductHeight`, `YuanZhangHodgeBridge`
  (`HasHeight.isFaltingsHeight_chart`, `faltingsHeight_eq_of_cm_transport`,
  `faltingsHeight_eq_of_genericFibre_cmHom`, `hodgeMarkedHeight_eq_of_dual_transports_norm_eq`,
  `hodgeMarkedHeight_eq_of_dual_homs_norm_eq`, `faltingsHeight_add_eq_of_hodgeDualPair`,
  `avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr`,
  `yuanZhangAveraged_of_hodgeDual_markedHeight_avg`), `YuanZhangScaledBridge` (direct Lane Heights
  bridge into `MarkedScaledEndpoint` on `IntegralCMStage` + `bottomCMVariety`:
  `exists_complex_iterProd_stableProductIso_of_bottomCMVariety`,
  `ScaledReciprocity.faltingsHeight_eq_of_bottomCMVariety`,
  `IntegralCMStage.exists_eigenChart_scaledReciprocity_detHeight`,
  `IntegralCMStage.eventually_hasOneSidedConjugateDatum_of_integralCMStage_scaledReciprocity`),
  `RealLatticeCovolume`, `PeriodDatumOfRealLattice`, `MarkedCotangentOfFaltingsHeight`,
  `HeightWithoutEmbedding` / `ComplexFibreHeight` / `CMVarietyHeight` / `StableProductComplexFibre` /
  `ComplexStableProduct` / `MarkedDeterminantOnCMVariety` / `MarkedDeterminantOfPeriodData` /
  `IterProdPowObj` / `HodgeSelfDualRealLattice` (`erh-14` embedding-free `HasHeight`,
  `ERH.cmVarietyHeight`, Record-92 non-vacuous period-data determinant identity, Hodge self-duality
  of `realLattice`, Lemma 2.1/Thm 2.2/Thm 2.3 archimedean + generic-fibre transport height theory
  `HodgeDualHeight`/`HodgeDualMarked`/`HodgeDualIsogeny`/`CMIsogenyInvariance`/`TangentTransport`/
  `GenericHomTransport`/`CMTransportInvariance`/`HodgeDualTransport`/`TransportLifts`/
  `PrimeToPElements`/`FractionalIdealIndex`, & complex-fibre `iterProd`/`powObj` Node (S)),
  `EigenChartPeriodDatum` (`erh-32` automatic eigen-chart construction from any smooth chart),
  `PrimitiveChartExists` + `ChartScalePeriods` (`erh-14` `exists_primitive_chart` + `scaleChart_inv`),
  `YuanZhangCyclicLatticeIndex` / `YuanZhangCyclicLieOfRaynaud` / `YuanZhangStageCyclicIndex` /
  `YuanZhangLieLatticeRows` / `IntegralCMStageCyclicLie` / `IntegralCMStageIndex` /
  `LieLatticeReduction` (`erh-15` `(L1)` + unconditional `h_cyc` & `h_idx` on `IntegralCMStage`),
  `YuanZhangLocalBasis`, `MarkedCMTypeLattice` / `MarkedLieLatticeIndex` / `MarkedCMScaleConstancy`
  (`carbon-21` general-`k` geometric `hμ_const` & polarized-isogeny cocycle),
  `YuanZhangPrimitiveBridge`, `BottomCMModelDimension` / `BottomCMHeightOrbit` /
  `BottomCMEmbeddingMean` / `BottomCMHeightFibre`, `YuanZhangMarkedBridge`, and `YuanZhangStageIndex`.
* All 102 `Lib/General/NumberTheory/HermitianLattices`,
  `Lib/General/Algebra/{CountableOrbitDescent,FittingIdealCard,LagrangeIntegral,RationalEigenframe}`,
  `Lib/General/Geometry/{FlatCocycle,LineFromFlatCocycle}`,
  `Lib/General/LinearAlgebra/{DualCyclic,DualCyclicOfEigenlines,BlockCyclic,BlockCyclicOfIdeals}`,
  `Lib/Shimura/Uniformisation/LieChartDerivative`, & `Lib/CM/Colmez/*` modules (`erh-1`, `erh-14`,
  `erh-15`, `erh-25`, `erh-26`, `erh-32`, `erh-5`).
* All 120 `New/Colmez/*` modules: Part-II local & adelic Weil representation of `GL₂(𝔸_K)`,
  full `GL₂(K)` partial theta invariance (`AdelicThetaSimilitude`), YZZ Prop 6.1 unramified &
  complex global constant-term Euler product (`GlobalIntertwiningComplex`), all-finite-place
  intertwining convergence (`LocalIntertwiningConvergence`), real Whittaker integral on `erh-26`'s
  section (`erh-30` `RealWhittakerSection`), Hodge-dual CM type lattices & type-lattice index
  (`erh-14` `TypeLatticeIndex` + `erh-1` `CMTypeLattice`), schematic Picard-kernel character descent
  & relative Picard parameter (`erh-1` `PicardKernelBaseChange` + `PicardParameterSpecialization`),
  and per-embedding conjugate Fock period scales (`erh-1` `ColmezMarkedScaleMean`).
-/
