import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTotalRowCoordinateTransfer
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalOrdinalLowComparisonEnvelope
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActualConeNoDrop
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseForbiddenRowTransport
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonCandidateTerminalPredecessor
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverNumberingFirstAppearance
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreThickInternalOrdinalCofinalSequence
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCopiedShellBranchCertificate
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedExtendedCandidateAncestry
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentLimitDisagreement

theorem Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {η δ B ΓB : M.Domain}, M.TransitiveSet B →
    ∀ (nB : Nonempty {x : M.Domain // M.mem x B}),
    (∀ a b, M.mem a B → M.mem b B → ∃ q, M.mem q B ∧ YesMetaZFC.SetTheory.Pair_d M q a b) →
    (YesMetaZFC.SetTheory.InnerModel.rt_model_l B nB).Models YesMetaZFC.SetTheory.ZF →
    M.mem η B → M.mem δ B → M.mem ΓB B →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d B η δ → YesMetaZFC.SetTheory.Ideal.Oc_acc_d ΓB δ →
    ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence I s η δ ∧
      ∀ i x, M.mem i η → M.PairMember I i x s → M.mem x ΓB := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_internal_ordinal_sequence_of_graph_l
