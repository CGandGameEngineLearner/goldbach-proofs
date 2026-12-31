import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.ComparisonSupport_CoverEarlyRootQuotient
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.ComparisonSupport_CoverLeastWitnessStrategyBranchAnchoring
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasureFunctionFromArchive
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsShiftedRepresentative
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCommonLimitCutsFromPrefix
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessFirstActiveMoveAgreement
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseBoundedSkolemCover
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootStageDefFromComparison
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapOriginalSkolemNormalForm

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K X R U Y A₀ A j frow fν fF row ν F ℓ : M.Domain}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R)
    (cert : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A₀ A j)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d frow b cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b row cert.F)
    (νValue : ∃ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d fν b cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b ν cert.F)
    (FValue : ∃ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d fF b cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b F cert.F)
    (rowMem : M.mem row A) (targetTag : YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row ν μ F)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ ℓ Y F)
    (sourceReadback : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_pointwise_source_measure_readback_d I ω X A₀),
    ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      (∀ z, ¬ M.mem z zero) ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_internal_measure_graph_d I zero ω X D A₀ frow fν fF graph := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_total_row_measure_graph_from_archive_l
