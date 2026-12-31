import YesMetaZFC.SetTheory.LargeCardinal.Extender.OmegaClosed
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableBadTreeClosedSupportRealization
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableBadTreeQueryAssignment
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverEarlyRootActualQuotientMatrix
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessActiveCopiedAgreement
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessPassiveComparisonCopyRows
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverReflectedShortPrototypeOwnerTrace
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackCandidateCollapsedPrefixIdentification
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreNonrootOriginalMeasure
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreTailCanonicalFunctionality
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoveringTerminalShortCodeReturn

theorem Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ K V R δ L F W S P A₀ A₁ B₀ B₁ : M.Domain}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K V R)
    (rank : YesMetaZFC.SetTheory.V_d I δ V) (limit : M.IsLimitOrdinal δ)
    (loc : YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω V R κ L F)
    (hW : M.mem W V) (power : YesMetaZFC.SetTheory.FilterZF.Source_d V K W)
    (seq : YesMetaZFC.SetTheory.Fseq_space_d I ω L S)
    (a₀ : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω S A₀) (a₁ : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω S A₁)
    (b₀ : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω P B₀) (b₁ : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω P B₁)
    (large₀ : ∀ i a E U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A₀ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i E B₀ →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F → M.mem E U)
    (large₁ : ∀ i a E U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i E B₁ →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F → M.mem E U),
    ∃ f g, M.mem f V ∧ M.mem g V ∧ M.IsSetInjectionFromTo I f ω L ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω κ g ∧
      (∀ i a j x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A₀ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j x a → ∃ n, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x f) ∧
      (∀ i a j x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j x a → ∃ n, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x f) ∧
      (∀ i a T, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A₀ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i T B₀ →
        ∃ r, M.mem r T ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω κ L f g a r) ∧
      (∀ i a T, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i T B₁ →
        ∃ r, M.mem r T ∧ YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω κ L f g a r) ∧
      (∀ x, (∃ i a j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A₀ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j x a) →
        (∃ k b l, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k b A₁ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d l x b) →
        ∃ n, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n x f ∧
          ∀ s t, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n s g → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n t g → s = t) ∧
      ∀ x i a j k b l r₀ r₁ u v,
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a A₀ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j x a → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k b A₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d l x b →
        YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω κ L f g a r₀ → YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d ω κ L f g b r₁ →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j u r₀ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d l v r₁ → u = v := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_bad_tree_closed_cross_support_realization_l
