import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeSelectedRealizer
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRelativePowerIndexBlock
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitBranchSquare
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalCoordinateInjections
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootNativePredicateWitness
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseTaggedTreeDecode
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyHighLabelScheduleBranch
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateHeightWellorder
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageGapReadback

theorem Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    ∀ {ω μ K' W S K O R F H T c d j χ χ' β A b κ L n a θ B : M.Domain}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K O R)
    (root : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K' W S)
    (rootModel : YesMetaZFC.SetTheory.Internal.Smem_d I c W S) (ownerModel : YesMetaZFC.SetTheory.Internal.Smem_d I d O R)
    (compare : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d W O j) (critical : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W j χ χ')
    (hμχ : M.mem μ χ) (hβχ : M.mem β χ)
    (hAW : M.mem A W) (power : YesMetaZFC.SetTheory.FilterZF.Source_d W μ A) (hbW : M.mem b W)
    (number : M.IsSetFunctionFromTo I b β A) (onto : M.IsSetSurjectiveOnto I b β A)
    (hωμ : M.MemberSubset ω μ) (hβμ : M.MemberSubset β μ)
    (locality : YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω O R κ L F)
    (hn : M.mem n ω) (support : YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x a))
    (space : YesMetaZFC.SetTheory.Fseq_space_d I ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (oμ : M.IsOrdinal μ) (hκμ : M.MemberSubset κ μ)
    (spaceT : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n T),
    ∃ Γ P C q f g, M.mem Γ W ∧ M.IsSetRelation I Γ ∧
      (∀ z, M.mem z Γ ↔ M.mem z P ∧ ∃ r, M.mem r C ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z r q) ∧
      (∀ α, M.mem α μ → ∃ S, M.mem S W ∧ M.MemberSubset S μ ∧
        ∀ β', M.mem β' μ →
          (M.mem β' S ↔ ∃ z, YesMetaZFC.SetTheory.KPair_d M z α β' ∧ M.mem z Γ)) ∧
      (∀ p t, M.mem p H → M.mem t T →
        ((∃ U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U F ∧ M.mem t U) ↔
          ∃ α β z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p α f ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t β g ∧
            YesMetaZFC.SetTheory.KPair_d M z α β ∧ M.mem z Γ)) ∧
      M.mem f O ∧ M.mem g O ∧ M.mem T O ∧
      M.IsSetInjectionFromTo I f H μ ∧ M.IsSetInjectionFromTo I g T μ ∧
      M.mem μ W ∧ M.mem μ O ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d μ μ j := by
  intro M Z I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_owner_short_terminal_shared_numbering_l M Z
