import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseCertification
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import Conjectures.YesMetaSetTheory.StackingCollapseSequenceCut.CollapseSequenceCut

theorem Conjectures.YesMetaSetTheory.StackingCollapseSequenceCut :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
   let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
   let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
   let hereditaryLayer := YesMetaZFC.SetTheory.H_d I
   let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
   let embedding := YesMetaZFC.SetTheory.Internal.Smap_d I
   let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
   let sequenceCut := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d (M := M)
   ∀ {ω P H χ k p t R S κ γ E E' : M.Domain}
     (hw : M.IsOmega ω) (trP : M.TransitiveSet P)
     (lim : M.IsLimitOrdinal χ) (hereditary : hereditaryLayer χ H)
     (src : membership p P R) (dst : membership t H S) (map : embedding ω p t P H k)
     (critical : entry κ γ k) (sequence : entry E E' k),
     ∃ Eκ Eγ, sequenceCut E κ Eκ ∧ sequenceCut E' γ Eγ ∧ entry Eκ Eγ k) ∧
  (∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
     let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
     let certificate := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_2_2_d Z
     let sequenceCut := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d (M := M)
     ∀ {ω κ γ cutoff A E F Eκ : M.Domain}
       (hw : M.IsOmega ω) (wγ : M.mem ω γ)
       (cert : certificate ω κ γ cutoff A E F)
       (sourceCut : sequenceCut E κ Eκ),
       certificate ω κ γ cutoff A Eκ F) := by
  constructor
  · intro M Z
    dsimp only
    intro ω P H χ k p t R S κ γ E E' hw trP lim hereditary src dst map critical sequence
    exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_collapse_sequence_cut_l Z hw trP lim hereditary src dst map critical sequence
  · intro M C
    dsimp only
    intro ω κ γ cutoff A E F Eκ hw wγ cert sourceCut
    exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_collapse_cert_sequence_cut_l C hw wγ cert sourceCut
