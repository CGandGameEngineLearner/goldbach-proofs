import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import Conjectures.YesMetaSetTheory.JensenSteelStackSigma1Reflection.StackProjection

theorem Conjectures.YesMetaSetTheory.JensenSteelStackSigma1Reflection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  ∀ {ω E w W b B F H U A c R d T δ S : M.Domain}
    (hw : M.IsOmega ω) (ow : M.IsOrdinal w) (hW : level E w W)
    (bw : M.mem b w) (hB : level E b B)
    (iso : YesMetaZFC.SetTheory.Mc_iso_d H B F)
    (tu : M.TransitiveSet U)
    (dst : YesMetaZFC.SetTheory.Internal.Spred_d I c U A R)
    (sub : YesMetaZFC.SetTheory.Internal.Ssub_d I c d U R H T)
    (elem : YesMetaZFC.SetTheory.InnerModel.Spred_s1sub_d I sub)
    (agree : ∀ y, M.mem y B →
      ((∃ x, M.mem x A ∧ entry x y F) ↔ M.mem y E))
    (oδ : M.IsOrdinal δ) (δH : M.mem δ H) (covered : M.MemberSubset δ H)
    {n : Nat} {p : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (n + 1)}
    (hp : YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d p) (cp : p.FreeClosed)
    (η : YesMetaZFC.SetTheory.Env
      (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) dst.1.2.1) n)
    (inside : ∀ i, M.mem (η.bound i).val H)
    (read : ∀ x, M.mem x S ↔ ∃ hx : M.mem x δ,
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
        (η.push ⟨x, sub.subset x (covered x hx)⟩) p),
    M.mem S W := by
  intro M Z
  dsimp only
  intro ω E w W b B F H U A c R d T δ S hw ow hW bw hB iso tu dst sub elem
  intro agree oδ δH covered n p hp cp η inside read
  let K := YesMetaZFC.SetTheory.ZF.models_kpi_l Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  obtain ⟨C, D, G, j, tc, collapse, embedding, _, inverse, trace⟩ :=
    YesMetaZFC.SetTheory.InnerModel.spred_s1sub_collapse_l Z hw tu dst sub elem
  have tb := YesMetaZFC.SetTheory.InnerModel.ja_value_trans_l K hB
  obtain ⟨carriers, graphs⟩ :=
    YesMetaZFC.SetTheory.mc_map_unique_l K collapse.toMc_map_d iso.toMc_map_d tc tb
  subst C
  subst G
  have same y (hy : M.mem y B) : M.mem y D ↔ M.mem y E :=
    (trace y).trans (agree y hy)
  have hD := YesMetaZFC.SetTheory.InnerModel.ja_value_congr_l K (ow.mem bw) hB
    (fun y hy => (same y hy).symm)
  obtain ⟨e, L, c', R', src, dst', map⟩ := embedding
  obtain ⟨codes, relations⟩ :=
    YesMetaZFC.SetTheory.InnerModel.spred_unique_l I Z.1 dst' dst
  subst c'
  subst R'
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_bounded_sigma1_mem_l
    Z ow hW bw hD same iso inverse src dst map sub.subset oδ δH covered hp cp η inside read
