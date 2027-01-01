import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CollapsingOrderZeroTargetMeasureFunctionTransport
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CoverCriticalDownstairsOriginalArchiveNearElementarity
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CoverLeastWitnessActiveTopActualSuccessor
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CoverLeastWitnessUpperCoverageFromOriginalPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CoveringTerminalFixedCutNumberingTransport
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.LocalCoreInductiveActiveCutFromNativeComparison
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.LocalCoreOldRootNativeThickSeedProduction
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.ThickHullGapInternalDependencyRankClosure

theorem Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω source X point C S T D K seed hull trace value nodes active ranks rows J : M.Domain},
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_internal_finite_dependency_d I
      ω source X point T D K seed hull trace value nodes active ranks rows →
    YesMetaZFC.SetTheory.Internal.Ssk_d I ω source X point C S T D K →
    YesMetaZFC.SetTheory.Fc_closed_d I ω T K J →
    (∀ x, M.mem x nodes → M.mem x seed → M.mem x J) →
    M.MemberSubset nodes J ∧
      ∀ x key, M.PairMember I x key rows →
        ∃ stage previous previousSet arity args label,
          YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_internal_label_certificate_d I
            ω source X point C T K trace ranks rows x key stage previous previousSet arity args label ∧
          M.IsSetFunctionFromTo I args arity J := by
  intro M V I ω source X point C S T D K seed hull trace value nodes active ranks rows J
    dependency skolem closed seeds
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_internal_finite_dependency_d.replay_all_ranks_l
    V dependency skolem closed seeds
