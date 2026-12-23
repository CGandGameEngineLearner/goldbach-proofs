import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import Conjectures.YesMetaSetTheory.PredicateFirstCoreSharedSecondReduct.PredicatePackedSigmaQuery
import Conjectures.YesMetaSetTheory.PredicateFirstCoreSharedSecondReduct.PredicateSecondReduct

theorem Conjectures.YesMetaSetTheory.PredicateFirstCoreSharedSecondReduct :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let predicateModel := YesMetaZFC.SetTheory.Internal.Spred_d I
  let projectum := YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d K
  let standardParameter := YesMetaZFC.SetTheory.InnerModel.Ra_p1_d K
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d K
  let firstCore := YesMetaZFC.SetTheory.InnerModel.Ra_c1_d K
  let reduct := YesMetaZFC.SetTheory.InnerModel.Ra_r1_d K
  let parameterSubset := YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω A α c C R ρ p H C₀ D j b β B Q d S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : jensen A α C)
    (hs : predicateModel c C A R) (hp : standardParameter ω c C ρ p)
    (acc : acceptable A α) (proper : M.mem ρ C)
    (core : firstCore ω A α C ρ p H C₀ D j b)
    (first : reduct ω A α c C ρ p β B Q d S),
    ∃ v c₀ R₀ σ u γ V P e T W,
      predicateModel c₀ C₀ D R₀ ∧ entry v p j ∧
      reduct ω D b c₀ C₀ ρ v β B Q d S ∧
      projectum ω d B σ ∧ M.MemberSubset σ ρ ∧
      reduct ω A β d B σ u γ V P e T ∧ reduct ω D β d B σ u γ V P e T ∧
      ¬ M.mem P B ∧ parameterSubset ω d B σ u W ∧ ¬ M.mem W B ∧
      (∀ x, M.mem x V → entry x x j) := by
  intro M Z
  dsimp only
  intro ω A α c C R ρ p H C₀ D j b β B Q d S
  intro hw oa lev hs hp acc proper core first
  exact YesMetaZFC.SetTheory.InnerModel.Ra_c1_d.shared_second_reduct_l Z hw oa lev hs hp acc proper core first
