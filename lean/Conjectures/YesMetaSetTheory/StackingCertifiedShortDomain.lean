import Conjectures.YesMetaSetTheory.StackingRegularCoreSequenceFactor
import Conjectures.YesMetaSetTheory.StackingCertifiedShortDomain.CertifiedShortDomain

theorem Conjectures.YesMetaSetTheory.StackingCertifiedShortDomain :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let predicateModel := YesMetaZFC.SetTheory.Internal.Spred_d I
  let certificate := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_2_2_d Z
  ∀ {ω κ α γ A E a V P b B c R d S q D Eκ F : M.Domain},
    M.IsOrdinal b → jensen E a A → jensen P b V →
    ∀ (src : predicateModel c A E R) (dst : predicateModel d V P S),
    YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c R d S q src.1 dst.1 →
    M.mem κ α → entry κ α q → (∀ t, M.mem t κ → entry t t q) →
    M.MemberSubset V B →
    (∀ x, M.mem x B → M.MemberSubset x κ → M.mem x A) →
    (∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ) →
    certificate ω κ γ α A Eκ F →
    (∀ x, M.mem x D ↔ M.mem x V ∧ M.MemberSubset x κ) ∧
      certificate ω κ γ α V Eκ F := by
  intro M Z
  dsimp only
  intro ω κ α γ A E a V P b B c R d S q D Eκ F
  intro ob levA levV src dst qMap above qMove qFixed initial oldSubsets domain cert
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_certified_short_domain_l Z
    ob levA levV src dst qMap above qMove qFixed initial oldSubsets domain cert
