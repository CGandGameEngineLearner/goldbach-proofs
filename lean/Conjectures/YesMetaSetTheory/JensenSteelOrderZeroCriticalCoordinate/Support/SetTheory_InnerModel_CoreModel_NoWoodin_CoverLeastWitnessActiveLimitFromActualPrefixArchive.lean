import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoreNativeActiveTerminal
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoverLeastWitnessMergedActiveIndex
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitActiveTopSuccessor

/-
# Claim 5.4：从实际原前缀档案消费活动极限顶

本叶在同一稳定尾枝上消费已经恢复的极限顶行和父模型行。规范短图由实际
terminal 索引行截取得到；局部性与强度只在某个规范截取上要求，随后由截取
唯一性搬到该短图。共同严格极限秩段派生两源在支撑以下的有限幂一致性。

实际活动应用、操作列、后继步、扩展和完整树核心均由既有原生末端生产者
给出。本叶再把同一应用交给背景短超幂消费者，读取共同像层与后继截口内的
主动真值。这里不另接受活动行、短超幂、规范商证书、扩展、前驱列或入腿，
也不把扩展器的可迭代性作为前提。完整背景比较的良基性仍是显式输入。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

include CM

/-- 原前缀档案上的活动极限顶消费者。

    与单独的活动后继接口相比，本定理消去三类独立数据：活动应用捆绑、
    短图及其截取证书、以及支撑处的有限幂一致。活动应用从同一极限顶行和
    父模型行产生；短图从同一 terminal 索引行恢复；有限幂一致从共同秩段
    产生。完整 `Ep_limit_d` 比较证书保留为背景良基性输入。 -/
theoremₛ js_least_witness_limit_core_native_active_top_consumer_l
    {ω c₀ a s F B W Δ : M.Domain} {u U V : Fin 11 → M.Domain}
    (branchSource : Js_cover_branch_source_d (ZFC.models_zf_l CM) ω a s F B W u)
    (un : Js_cover_prefix_union_d F s U)
    (ambient : Js_cover_tree_row_d (ZFC.models_zf_l CM) ω a (V 0) V)
    (cut : Js_cover_tree_restriction_d U V)
    (normal : It_tree_core_d (ZFC.models_zf_l CM) ω c₀ (V 0) (V 1) (V 2) (V 3) (V 4))
    (hs : M.mem s (V 0))
    (limit : M.IsLimitOrdinal s) (finite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔
      M.mem i s ∧ Rd_entry_d i s (V 1) ∧ M.mem i (V 9))
    (dropSteps : ∀ r, M.mem r (V 9) → ∃ i, M.SuccessorOf r i)
    {κ ν L K K' J J' Eseq α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d Eseq α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ L X Ftop)
    (activePred : Momega_active_predicate_d X Eseq Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r Eseq ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d Eseq)
    (commonRank : ∃ RankCarrier βrank, M.mem RankCarrier X ∧ M.mem RankCarrier X' ∧
      Vr_d X βrank RankCarrier ∧ Vr_d X' βrank RankCarrier ∧
      M.IsLimitOrdinal βrank ∧ M.mem ν RankCarrier)
    (successor : M.SuccessorOf θ ν)
    (comparison : Ep_limit_d (ZFC.models_zf_l CM) ω κ L X R Ftop)
    (owner : Ic_model_d (ZFC.models_zf_l CM) ω κ K X R) :
    ∃ (H i parentModel d βlim Ulim Qlim Glim Elim : M.Domain),
      It_tree_core_d (ZFC.models_zf_l CM) ω c₀ βlim Ulim Qlim Glim Elim ∧
      M.SuccessorOf βlim s ∧
      M.mem i s ∧
      Rd_entry_d s d Qlim ∧
      Rd_entry_d i parentModel Qlim ∧
      (∀ x, M.mem x H → M.mem x s) ∧
      (∀ p q f, M.mem p H → M.mem q H →
        (It_map_d Glim p q f ↔ It_map_d (V 3) p q f)) ∧
      (∀ p q, M.mem q H →
        (It_pred_d Ulim p q ↔ It_pred_d (V 1) p q)) ∧
      ∀ (Yp Sp : M.Domain),
        Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) parentModel Yp Sp →
        Ic_model_d (ZFC.models_zf_l CM) ω κ K' Yp Sp →
        Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R →
        Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) parentModel X' R' →
        Ea_agree_d ω κ Yp X →
        (∃ Gcut, Momega_support_cut_d ω ν Ftop Gcut ∧
          It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X R κ ν Gcut ∧
          Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν X Gcut) →
        Sc_inaccessible_d ω X ν →
        ∃ (γ Uf Qf Gf Ef b j p Yb Sb G r Hidx d₀ j₀ Y₀ S₀ Ybg Sbg B₀ B₁ : M.Domain),
          It_tree_core_d (ZFC.models_zf_l CM) ω c₀ γ Uf Qf Gf Ef ∧
          It_step_d (ZFC.models_zf_l CM) ω Uf Qf Gf Ef s βlim ∧
          It_extension_d βlim s i Ulim Qlim Glim Elim γ Uf Qf Gf Ef ∧
          Js_least_witness_limit_active_top_application_d (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM)))
            ω κ ν G d parentModel b j p ∧
          Rd_entry_d s p Ef ∧
          It_payload_d p κ ν G ∧
          (∀ q, Rd_entry_d s q Ef → q = p) ∧
          (∀ i x, Rd_entry_d i x Ef ↔
            Rd_entry_d i x Elim ∨ i = s ∧ x = p) ∧
          M.mem i s ∧
          Rd_entry_d βlim b Qf ∧
          It_map_d Gf i βlim j ∧
          Rd_entry_d s d Qf ∧
          Rd_entry_d i parentModel Qf ∧
          Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R ∧
          Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) parentModel Yp Sp ∧
          Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b Yb Sb ∧
          It_source_d (ZFC.models_zf_l CM) ω b ∧
          (∀ x y f, M.mem x H → M.mem y H →
            (It_map_d Gf x y f ↔ It_map_d (V 3) x y f)) ∧
          (∀ x y, M.mem y H →
            (It_pred_d Uf x y ↔ It_pred_d (V 1) x y)) ∧
          (∀ η, M.mem η βlim → ∀ r c, M.mem r η →
            (Rd_entry_d r c Qf ↔ Rd_entry_d r c Qlim)) ∧
          M.mem r X ∧ M.mem r Eseq ∧ Rd_triple_d r l κ Hidx ∧ M.mem G X ∧
          Momega_support_cut_d ω ν Hidx G ∧ Momega_support_cut_d ω ν Ftop G ∧
          It_active_d (ZFC.models_zf_l CM) ω d parentModel b j p ∧ It_payload_d p κ ν G ∧
          It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν G d d₀ j₀ ∧ It_source_d (ZFC.models_zf_l CM) ω d₀ ∧
          Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d₀ Y₀ S₀ ∧
          It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν G parentModel b j ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b Ybg Sbg ∧
          Rd_entry_d ν B₀ j₀ ∧ Rd_entry_d ν B₁ j ∧ B₀ = B₁ ∧
          (∀ x y, M.mem x ν → (Rd_entry_d x y j₀ ↔ Rd_entry_d x y j)) ∧
          (∀ x y, M.mem x B₀ → M.mem y B₀ →
            (Rd_entry_d x y S₀ ↔ Rd_entry_d x y Sbg)) ∧
          ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
            ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
              (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U G ∧ M.mem T U) := by
  obtain_dep ⟨_, _, G, _, _, _, _, _, topCut, _, _, _, _, _⟩ :=
    js_least_witness_merged_active_index_cut_l (ZFC.models_zf_l CM) oa lev source shiftMap top family
      activePred ne zeroX oneX oL κν νL wide.cardinal_mem νl activeAt indexed
  obtain_dep ⟨RankCarrier, βrank, hVX, hVX', rank, rank', hβrank, hν⟩ := commonRank
  have initial : Ea_agree_d ω ν X X' :=
    js_least_witness_common_rank_finite_agreement_l (ZFC.models_zf_l CM) wide wide'
      hVX rank hVX' rank' hβrank hν
  obtain_dep ⟨H, i, parentModel, d, βlim, Ulim, Qlim, Glim, Elim,
      core, hβ, iS, topRow, parentRow, tailInside, tailMaps, tailPreds,
      terminal⟩ :=
    js_least_witness_limit_core_native_active_terminal_l CM branchSource un
      ambient cut normal hs limit finite readDrop dropSteps
  refine ⟨H, i, parentModel, d, βlim, Ulim, Qlim, Glim, Elim,
    core, hβ, iS, topRow, parentRow, tailInside, tailMaps, tailPreds, ?_⟩
  intro Yp Sp parentMem limitSource ownerMem limitMem agree localCut inacc
  obtain_dep ⟨Gcut, cutG, loc, strength⟩ := localCut
  have sameGraph : G = Gcut := topCut.unique_l (ZFC.models_zf_l CM).1 cutG
  subst Gcut
  obtain_dep ⟨γ, Uf, Qf, Gf, Ef, b, j, p, Yb, Sb,
      nextCore, step, extension, application, moved, payload, moveUnique,
      moveRead, parentBelow, targetRow, edge, topRowFinal, parentRowFinal,
      ownerModel, parentModelData, targetModel, targetSource,
      finalTailMaps, finalTailPreds, oldModelRead⟩ :=
    terminal X R Yp Sp K K' κ ν G ownerMem parentMem owner limitSource
      agree loc strength inacc
  obtain_dep ⟨r, Hidx, d₀, j₀, Y₀, S₀, Ybg, Sbg, B₀, B₁,
      rX, rE, rowIdx, gX, fullCut, topCutFinal, ultra₀, newSource, hn₀,
      ultraActual, hnActual, image₀, image₁, sameImage, sameEdges, sameRelation,
      measureThrough⟩ :=
    js_least_witness_limit_active_top_agreement_l (ZFC.models_zf_l CM) oa lev source source' wide wide'
      shiftMap top family topCoherent activePred ne zeroX oneX oL oν κν νL νl
      activeAt indexed initial successor comparison ownerMem topCut limitMem application
  exact ⟨γ, Uf, Qf, Gf, Ef, b, j, p, Yb, Sb, G, r, Hidx, d₀, j₀, Y₀, S₀,
    Ybg, Sbg, B₀, B₁, nextCore, step, extension, application, moved, payload,
    moveUnique, moveRead, parentBelow, targetRow, edge, topRowFinal, parentRowFinal,
    ownerModel, parentModelData, targetModel, targetSource, finalTailMaps,
    finalTailPreds, oldModelRead, rX, rE, rowIdx, gX, fullCut, topCutFinal,
    application.active, application.payload, ultra₀, newSource, hn₀,
    ultraActual, hnActual, image₀, image₁, sameImage, sameEdges, sameRelation,
    measureThrough⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
