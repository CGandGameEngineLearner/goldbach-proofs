import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.SetTheory.Collapse.Mostowski
import Conjectures.YesMetaSetTheory.JensenSteelStackSecondProjectum.StackProjectum

theorem Conjectures.YesMetaSetTheory.JensenSteelStackSecondProjectum :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let closed := YesMetaZFC.SetTheory.InnerModel.Ra_closed_d (M := M)
  let reduct := YesMetaZFC.SetTheory.InnerModel.Ra_r1_d K
  let projectum := YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d K
  let program := YesMetaZFC.SetTheory.Internal.Ss1_formula_d I
  let query := YesMetaZFC.SetTheory.Internal.Ssk_wit_d I
  let subset := YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d K
  (∀ {ω E w W b B H F A t U Q c R d T δ S u a i s n G r : M.Domain}
    (hw : M.IsOmega ω) (ow : M.IsOrdinal w) (hW : level E w W)
    (bw : M.mem b w) (hB : level E b B) (iso : YesMetaZFC.SetTheory.Mc_iso_d H B F)
    (ot : M.IsOrdinal t) (hU : level A t U)
    (dst : YesMetaZFC.SetTheory.Internal.Spred_d I c U Q R) (amen : closed Q U)
    (sub : YesMetaZFC.SetTheory.Internal.Ssub_d I c d U R H T)
    (elem : YesMetaZFC.SetTheory.InnerModel.Spred_s1sub_d I sub)
    (agree : ∀ y, M.mem y B → ((∃ x, M.mem x Q ∧ entry x y F) ↔ M.mem y E))
    (oδ : M.IsOrdinal δ) (δH : M.mem δ H) (covered : M.MemberSubset δ H)
    (uH : M.mem u H) (aH : M.mem a H) (iH : M.mem i H) (sH : M.mem s H)
    (code : program ω a n G r) (iw : M.mem i ω)
    (read : ∀ x, M.mem x S ↔ M.mem x δ ∧ query ω c U u a i s x),
    M.mem S W) ∧
  (∀ {ω A α c C Ω p t U Q d R E w W : M.Domain}
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (first : reduct ω A α c C Ω p t U Q d R) (amen : closed Q U)
    (ow : M.IsOrdinal w) (hW : level E w W) (inside : M.MemberSubset W U)
    (capture : ∀ {δ S a n G r b s u i : M.Domain}, projectum ω d U δ →
      M.mem δ Ω → ¬ M.mem S U →
      program ω a n G r → M.mem b ω → M.IsSetFunctionFromTo I s b U →
      M.mem u U → M.mem i ω →
      (∀ x, M.mem x S ↔ M.mem x δ ∧ query ω d U u a i s x) →
      ∃ H code T B F q, M.mem q w ∧ level E q B ∧ YesMetaZFC.SetTheory.Mc_iso_d H B F ∧
        ∃ sub : YesMetaZFC.SetTheory.Internal.Ssub_d I d code U R H T,
          YesMetaZFC.SetTheory.InnerModel.Spred_s1sub_d I sub ∧
          (∀ y, M.mem y B → ((∃ x, M.mem x Q ∧ entry x y F) ↔ M.mem y E)) ∧
          M.mem δ H ∧ M.MemberSubset δ H ∧ M.mem u H ∧ M.mem a H ∧ M.mem i H ∧ M.mem s H),
    ∃ u γ V P e T D, projectum ω d U Ω ∧ reduct ω A t d U Ω u γ V P e T ∧
      ¬ M.mem P U ∧ subset ω d U Ω u D ∧ ¬ M.mem D U) := by
  intro M Z
  dsimp only
  constructor
  · intro ω E w W b B H F A t U Q c R d T δ S u a i s n G r
    intro hw ow hW bw hB iso ot hU dst amen sub elem agree oδ δH covered uH aH iH sH code iw read
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_native_sigma1_mem_l Z
      hw ow hW bw hB iso ot hU dst amen sub elem agree oδ δH covered uH aH iH sH code iw read
  · intro ω A α c C Ω p t U Q d R E w W
    intro hw oΩ first amen ow hW inside capture
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_second_reduct_at_stack_height_l Z
      hw oΩ first amen ow hW inside capture
