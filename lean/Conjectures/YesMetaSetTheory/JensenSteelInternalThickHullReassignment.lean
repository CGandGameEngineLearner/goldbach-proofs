import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CollapsingOrderZeroTargetRegressiveNormality
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CoverCriticalDownstairsOriginalOwnerTrace
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CoverLeastWitnessNativeActiveShortFromSequence
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CoverLeastWitnessUpperCutOriginalRepresentatives
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CoveringTerminalNumberingFromBoundedSoundWitness
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.LocalCoreInductiveOriginalActiveRowsFromComparison
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.LocalCoreOldRootSourceContinuityFromBranch
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.StackNonuniversalComparisonSuccessorCut
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.ThickHullGapInternalReassignmentFormula
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.ThickHullGapInternalReassignmentTable
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.ThickRobustTypicalStationaryDefColourFromOriginalRows

theorem Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω source X point C S T D K seed hull trace value nodes active ranks rows leaves seedValues J : M.Domain},
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_internal_finite_dependency_d I
      ω source X point T D K seed hull trace value nodes active ranks rows →
    M.IsOmega ω →
    YesMetaZFC.SetTheory.Internal.Ssk_d I ω source X point C S T D K →
    M.IsSetFunctionFromTo I seedValues leaves X →
    (∀ x, M.mem x leaves ↔ M.mem x nodes ∧ M.mem x seed) →
    YesMetaZFC.SetTheory.Fc_closed_d I ω T K J →
    (∀ x y, M.PairMember I x y seedValues → M.mem y J) →
    ∃ assignment arguments root,
      M.IsSetFunctionFromTo I assignment nodes X ∧
      M.IsSetFunctionFromTo I arguments active S ∧
      M.PairMember I value root assignment ∧
      (∀ x oldKey actual y original label,
        M.PairMember I x oldKey rows → M.PairMember I x actual arguments →
        M.PairMember I x y assignment → I.Codes oldKey label original →
        (∀ i v, M.PairMember I i v actual ↔
          ∃ z, M.PairMember I i z original ∧ M.PairMember I z v assignment) ∧
        ∃ key, I.Codes key label actual ∧ M.PairMember I key y K) ∧
      ∀ x y, M.PairMember I x y assignment → M.mem y J := by
  intro M V I ω source X point C S T D K seed hull trace value nodes active ranks rows leaves seedValues J
    dependency hω skolem seedFn leavesRead closed seedIn
  obtain ⟨assignment, assigned⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_internal_finite_dependency_d.reassignment_table_l
      V dependency hω skolem seedFn leavesRead
  obtain ⟨arguments, argumentFn, rowRead⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_internal_finite_dependency_d.reassignment_argument_archive_l
      V dependency skolem assigned
  obtain ⟨root, _, rootRow⟩ := assigned.1.2.2 value dependency.root
  have checked :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_internal_reassignment_of_graphs_l
      V dependency skolem assigned.1 argumentFn rootRow rowRead
  refine ⟨assignment, arguments, root, assigned.1, argumentFn, rootRow, rowRead, ?_⟩
  apply YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_internal_finite_dependency_d.reassignment_image_mem_closed_l
    V dependency skolem checked closed
  intro x y xSeed row
  rcases assigned.2 x y row with seedApplication | activeApplication
  · exact seedIn x y seedApplication.2
  · exact (activeApplication.1 xSeed).elim
