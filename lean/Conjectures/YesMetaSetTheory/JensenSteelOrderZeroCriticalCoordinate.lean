import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.ComparisonSupport_ThickHullGapFiniteParameterShift
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroCriticalCoordinateMeasureReadback
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsCodeConsumerFromUniformEnvelope
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActiveLimitFromActualPrefixArchive
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCrossTreePrefixAgreement
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseIndexedArchiveSkolemRowProduction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverNumberingFromBoundedStageTrace
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootReflectionRangeFromTerminalGraph
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapClosurePointContradictionFromOriginalHistory

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀    {ω μ K X R U Y A₀ A j frow fν fF row ν F : M.Domain}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R) (μOrdinal : M.IsOrdinal μ)
    (cert : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A₀ A j)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d frow B cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d B row cert.F)
    (νValue : ∃ B, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d fν B cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d B ν cert.F)
    (FValue : ∃ B, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d fF B cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d B F cert.F)
    (rowMem : M.mem row A) (targetTag : YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row ν μ F)
    (sourceReadback : ∀ ξ r v G, M.mem r A₀ → YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r v ξ G →
      ∃ ℓ, M.mem ξ ℓ ∧ Nonempty (YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_singleton_coordinate_data_d I ω ξ ℓ X G)),
    ∃ D, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      ∀ ξ, M.mem ξ D → ∃ r v G ℓ a V,
        M.IsOrdinal ξ ∧ M.mem ξ X ∧
        M.mem r A₀ ∧ M.mem r X ∧ M.mem v X ∧ M.mem G X ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r v ξ G ∧ M.mem ξ ℓ ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ei_d ω ℓ a ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a V G := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_total_row_source_measure_edge_l
