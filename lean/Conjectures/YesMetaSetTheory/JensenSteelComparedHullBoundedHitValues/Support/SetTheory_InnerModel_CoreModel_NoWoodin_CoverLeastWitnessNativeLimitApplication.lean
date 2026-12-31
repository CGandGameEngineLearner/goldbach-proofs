import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitActiveTopSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WorkingApply

/-! # Claim 5.4 active limit：原生短超幂应用

本文件先在极限模型上实际施加极限侧的短扩张子，再从同一条原生超幂边
读取主动载荷与 `It_active_d`，最后把该应用交给 Round 92 的主动极限顶
后继生产者。这里不把 `It_active_d` 与 `It_ultra_d` 作为同一应用的一对
前提：超幂由原生 `Ic_model_d.apply_l` 产生，主动行由该超幂的
`It_ultra_d.active_l` 读取。短图、极限源模型码与完成行截取在扩展中保持
不变。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

/-- 在极限源上产生实际短超幂，并从同一超幂边读取主动载荷与主动行。
    返回的纯几何扩展仍使用原操作列，故可直接交给主动后继生产者。 -/
theoremₛ js_least_witness_native_limit_active_application_l
    {ω c₀ α ξ T Q G E H k c d X R Y S κ K K' L F : M.Domain}
    (tree : It_pnice_d (ZFC.models_zf_l hZFC) ω c₀ α T Q G E H)
    (succ : M.SuccessorOf α ξ)
    (pred₀ : It_pred_d T k α)
    (hc : Rd_entry_d ξ c Q) (hd : Rd_entry_d k d Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) d Y S)
    (owner : Ic_model_d (ZFC.models_zf_l hZFC) ω κ K X R)
    (source : Ic_model_d (ZFC.models_zf_l hZFC) ω κ K' Y S)
    (agree : Ea_agree_d ω κ Y X)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω X R κ L F)
    (strength : Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ L X F)
    (inacc : Sc_inaccessible_d ω X L)
    (above : ∀ i μ, Rd_entry_d i μ H → M.mem μ L) :
    ∃ β U Q' G' b j p,
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ L F d b j ∧
      It_payload_d p κ L F ∧
      It_active_d (ZFC.models_zf_l hZFC) ω c d b j p ∧
      It_extension_d α ξ k T Q G E β U Q' G' E ∧
      It_pred_d U k α ∧
      Rd_entry_d α b Q' ∧ It_map_d G' k α j := by
  have hL := inacc.limit_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) owner.source.transitive
    (owner.source.algebra_l (ZF.modelsKP (ZFC.models_zf_l hZFC))).pair
  have localCopy := loc
  obtain_dep ⟨_, _, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) owner.source.code).mp localCopy
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff] at pre
  have hκL : M.mem κ L := pre.1.2.2.2.2.1
  have hωL : M.mem ω L := hL.1.transitive κ hκL ω pre.1.2.2.1
  obtain_dep ⟨_, pₛ, cₛ, iₛ⟩ := owner.read_l (ZFC.models_zf_l hZFC)
  obtain_dep ⟨regular, sizes⟩ := iₛ L inacc
  obtain_dep ⟨_, _, b, j, _, _, target, ultra, ready, _, _, _, _, _, _⟩ :=
    source.apply_l hZFC owner.source (owner.closed.bounded_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))) pₛ cₛ
      (regular ω hωL) sizes agree my loc strength hL
  obtain_dep ⟨P, hP, power⟩ := pₛ K owner.source.finite.mem_l
  have reverse : Ea_agree_d ω κ X Y :=
    fun n D B hn hD hB => (agree n D B hn hD hB).symm
  have family := (loc.measures_l (ZFC.models_zf_l hZFC) owner.source.omega
    (owner.source.read_source_l (ZFC.models_zf_l hZFC)) owner.source.code owner.source.theory
    (sf_finite_power_l (ZFC.models_zf_l hZFC) owner.source.omega owner.source.transitive
      owner.source.code owner.source.theory (owner.source.finite_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      hP power)).transfer_l reverse
  have coherent := (loc.coherent_l (ZFC.models_zf_l hZFC) (owner.source.read_source_l (ZFC.models_zf_l hZFC))
    owner.source.code).transfer_l (ZFC.models_zf_l hZFC) reverse
  obtain ⟨_, omegaSource⟩ := ready.source.rebase_l ready.source.omega_mem
    (fun _ h => h) (ready.source.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) target
      ready.source.omega_mem ready.source.below)
  obtain_dep ⟨p, payload, active⟩ := ultra.active_l (ZFC.models_zf_l hZFC)
    (owner.source.read_source_l (ZFC.models_zf_l hZFC)) mx owner.source.theory
    source.source my loc reverse family coherent
  obtain_dep ⟨β, U, Q', G', _, _, _, extension, hb, edge, _, _⟩ :=
    it_pnice_apply_l (ZFC.models_zf_l hZFC) tree succ hc hd mx owner.source.transitive payload active
      (it_source_mem_l (ZFC.models_zf_l hZFC) target omegaSource) strength inacc above
  have pureExtension : It_extension_d α ξ k T Q G E β U Q' G' E :=
    ⟨extension.1, extension.2.1, extension.2.2.1, extension.2.2.2.1,
      (fun _ _ h => h), (fun _ _ _ => Iff.rfl)⟩
  have different : k ≠ α := by
    intro equal
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) α (equal ▸ pred₀.1)
  have oldEdge i : Rd_entry_d i k U ↔ Rd_entry_d i k T :=
    (extension.2.1 i k).trans
      ⟨fun h => h.elim id (fun h => (different h.1).elim), Or.inl⟩
  have pred : It_pred_d U k α := by
    refine ⟨pred₀.1, fun i => ?_⟩
    have read : Rd_entry_d i α U ↔ i = α ∨ Rd_entry_d i k T :=
      (extension.2.1 i α).trans
        ⟨fun h => h.elim ((pred₀.2 i).mp) And.right,
          fun h => Or.inr ⟨rfl, h⟩⟩
    exact read.trans (or_congr Iff.rfl (oldEdge i).symm)
  exact ⟨β, U, Q', G', b, j, p, ultra, payload, active,
    pureExtension, pred, hb, edge⟩

/-- Claim 5.4 的原生主动极限顶后继。完成行先给出同一规范短图；原生
    应用在极限源上产生超幂与主动行；Round 92 生产者随后构造实际扩展。 -/
theoremₛ js_least_witness_native_limit_active_top_successor_l
    {ω κ ν L K K' J J' Eseq α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ G c d c₀ ξ T Q Gtree E H k : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d Eseq α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ L X Ftop)
    (activePred : Momega_active_predicate_d X Eseq Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r Eseq ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d Eseq)
    (initial : Ea_agree_d ω ν X X')
    (successor : M.SuccessorOf θ ν)
    (comparison : Ep_limit_d (ZFC.models_zf_l hZFC) ω κ L X R Ftop)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c X R)
    (cutG : Momega_support_cut_d ω ν Ftop G)
    (limitMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) d X' R')
    (tree : It_pnice_d (ZFC.models_zf_l hZFC) ω c₀ α T Q Gtree E H)
    (succ : M.SuccessorOf α ξ)
    (pred₀ : It_pred_d T k α)
    (hc : Rd_entry_d ξ c Q) (hd : Rd_entry_d k d Q)
    (ownerModel : Ic_model_d (ZFC.models_zf_l hZFC) ω κ K X R)
    (sourceModel : Ic_model_d (ZFC.models_zf_l hZFC) ω κ K' X' R')
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω X R κ ν G)
    (strength : Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ ν X G)
    (inacc : Sc_inaccessible_d ω X ν)
    (above : ∀ i μ, Rd_entry_d i μ H → M.mem μ ν)
    (moveFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) E)
    (fresh : ∀ x, ¬ Rd_entry_d ξ x E) :
    ∃ β U Q' G' E' b j p r H d₀ j₀ Y₀ S₀ Ybg Sbg B₀ B₁,
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) E' ∧
      (∀ i x, Rd_entry_d i x E' ↔ Rd_entry_d i x E ∨ i = ξ ∧ x = p) ∧
      It_step_d (ZFC.models_zf_l hZFC) ω U Q' G' E' ξ α ∧
      It_extension_d α ξ k T Q Gtree E β U Q' G' E' ∧
      Rd_entry_d k d Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) d X' R' ∧
      M.mem r X ∧ M.mem r Eseq ∧ Rd_triple_d r l κ H ∧ M.mem G X ∧
      Momega_support_cut_d ω ν H G ∧ Momega_support_cut_d ω ν Ftop G ∧
      It_active_d (ZFC.models_zf_l hZFC) ω c d b j p ∧ It_payload_d p κ ν G ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ ν G c d₀ j₀ ∧ It_source_d (ZFC.models_zf_l hZFC) ω d₀ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) d₀ Y₀ S₀ ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ ν G d b j ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) b Ybg Sbg ∧
      Rd_entry_d ν B₀ j₀ ∧ Rd_entry_d ν B₁ j ∧ B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j₀ ↔ Rd_entry_d x y j)) ∧
      (∀ x y, M.mem x B₀ → M.mem y B₀ →
        (Rd_entry_d x y S₀ ↔ Rd_entry_d x y Sbg)) ∧
      ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
        ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
          (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U G ∧ M.mem T U) := by
  obtain_dep ⟨_, _, G₀, _, _, _, _, _, topCut₀, _, _, _, _, _⟩ :=
    js_least_witness_merged_active_index_cut_l (ZFC.models_zf_l hZFC) oa lev source shiftMap top family
      activePred ne zeroX oneX oL κν νL wide.cardinal_mem νl activeAt indexed
  have sameGraph : G₀ = G := topCut₀.unique_l (ZFC.models_zf_l hZFC).1 cutG
  subst G₀
  have belowκ : Ea_agree_d ω κ X X' :=
    initial.mono_l (ZFC.models_zf_l hZFC) (oν.transitive κ κν)
  have agree : Ea_agree_d ω κ X' X :=
    fun n D A hn hD hA => (belowκ n D A hn hD hA).symm
  obtain_dep ⟨β, U, Q', G', b, j, p, ultra, payload, active,
    pureExtension, pred, targetRow, edge⟩ :=
    js_least_witness_native_limit_active_application_l hZFC tree succ pred₀ hc hd
      hm limitMem ownerModel sourceModel agree loc strength inacc above
  have application : Js_least_witness_limit_active_top_application_d (ZFC.models_zf_l hZFC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      ω κ ν G c d b j p := ⟨active, payload, ultra⟩
  have limitRow : Rd_entry_d k d Q' := pureExtension.2.2.1 k d hd
  have sourceRow : Rd_entry_d ξ c Q' := pureExtension.2.2.1 ξ c hc
  obtain_dep ⟨E', r, H, d₀, j₀, Y₀, S₀, Ybg, Sbg, B₀, B₁,
    movedFunction, read, step, extended, preservedRow, preservedModel,
    rX, rE, row, gX, fullCut, topCut, activeOut, payloadOut,
    ultra₀, newSource, hn₀, ultraActual, hnActual, image₀, image₁,
    sameImage, sameEdges, sameRelation, measureThrough⟩ :=
    js_least_witness_limit_active_top_successor_l (ZFC.models_zf_l hZFC) oa lev source source' wide wide'
    shiftMap top family topCoherent activePred ne zeroX oneX oL oν κν νL νl
    activeAt indexed initial successor comparison hm cutG limitMem application
    pureExtension moveFunction fresh pred limitRow limitMem.1 sourceRow targetRow edge
  exact ⟨β, U, Q', G', E', b, j, p, r, H, d₀, j₀, Y₀, S₀, Ybg, Sbg, B₀, B₁,
    movedFunction, read, step, extended, preservedRow, preservedModel,
    rX, rE, row, gX, fullCut, topCut, activeOut, payloadOut,
    ultra₀, newSource, hn₀, ultraActual, hnActual, image₀, image₁,
    sameImage, sameEdges, sameRelation, measureThrough⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
