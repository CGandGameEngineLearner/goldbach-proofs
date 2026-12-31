import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoverLeastWitnessMergedActiveIndex

/-! # Claim 5.4 active case：恢复短图上的规范商超幂证书

Round 63 的完成行截取已经给出同一个实际短图 `G`。本稿先在字面源 `X` 上
证明该截取保持扩张子协调律，再显式构造带规范商类证书的定向极限系统。
共同严格极限秩段把同一 `G` 的源内测度族与协调律转移到另一字面源 `X'`。

这里不把良基性作为现成超幂证书输入。规范商证书只有在其关系 `V` 良基时
才经本文件消费者给出 `Ep_limit_d` 与真实 `It_ultra_d`。阈值后继截口上的
主动真值单独返回，与阈值以下的有限幂一致性保持为不同结论。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际规范商、共同后继类、模型码与全初等过渡图；不预含良基性。 -/
structure Js_least_witness_active_canonical_ultrapower_d
    (I : kpair_convention_l.Interpretation M)
    (ω κ ν X R G q c C V : M.Domain) where
  indices : M.Domain
  order : M.Domain
  codes : M.Domain
  nodes : M.Domain
  projection : M.Domain
  arrows : M.Domain
  relations : M.Domain
  system : Ep_system_d I ω κ ν X R G indices order codes nodes projection arrows relations
  limit : Di_limit_d nodes projection arrows relations q C V
  classes : Di_classes_d nodes arrows q
  model : Smdl_d I c C V
  elementary : Di_elementary_d I ω order nodes projection arrows relations

/-- 截取保持字面源上的扩张子协调律；测试集仍由同一源 `X` 读取。 -/
theoremₛ js_least_witness_active_cut_coherence_l
    {ω κ L X Ftop ν G : M.Domain}
    (top : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (sub : M.MemberSubset ν L)
    (cut : Momega_support_cut_d ω ν Ftop G) :
    Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X G := by
  intro m n q a b U V T hm hn hTX hq ha hb aV bU hT
  exact top m n q a b U V T hm hn hTX hq (ha.mono_target_l sub)
    (cp0_mono_l sub hb) (cut.entry_l.mp aV).2 (cut.entry_l.mp bU).2 hT

/-- Round 63 的规范短图同时保留原完成行的实际索引载荷。 -/
theoremₛ js_least_witness_merged_active_index_payload_l
    {ω κ ν L K R E α X Yshift shift zero one A l Ftop TopSpace : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (κν : M.mem κ ν) (νL : M.mem ν L) (νX : M.mem ν X)
    (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E) :
    ∃ r H G v, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      M.mem G X ∧ Momega_support_cut_d ω ν H G ∧
      Momega_support_cut_d ω ν Ftop G ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H) ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U Ftop) ∧
      (∀ G', Momega_support_cut_d ω ν Ftop G' → G = G') ∧
      M.mem v X ∧ It_payload_d v κ ν G ∧
      Em_source_d ω κ ν X G ∧
      Momega_active_measure_d ω X A one ν G := by
  obtain_dep ⟨r, H, rX, rE, row, seed⟩ := activeAt
  have ol : M.IsOrdinal l :=
    js_least_witness_indexed_active_row_ordinal_l indexed rE row
  obtain_dep ⟨G, v, _, gX, topCut, fullCut, unique, _, vX, payload, _, _, measure, _⟩ :=
    sharp4MOmega_active_completed_cut_l Z oa lev source shiftMap top family active ne
      zeroX oneX oL κν νL νX rX rE row ol νl seed
  have shortFamily := Momega_support_cut_d.source_family_l Z family (oL.transitive ν νL) topCut
  exact ⟨r, H, G, v, rX, rE, row, gX, fullCut, topCut,
    (fun _ _ => fullCut.entry_l), (fun _ _ => topCut.entry_l), unique,
    vX, payload, shortFamily, measure⟩

/-- 从实际源族与协调律显式构造规范商极限，并保留共同后继类方程。 -/
theoremₛ js_least_witness_active_canonical_ultrapower_l
    {ω κ ν K X R G : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ ν X G)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X G) :
    ∃ q c C V, Nonempty (Js_least_witness_active_canonical_ultrapower_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X R G q c C V) := by
  obtain_dep ⟨J₀, O₀, Z₀, A, p, T, S, system⟩ :=
    ep_system_exists_l Z source family coherent
  obtain_dep ⟨q, C, V, limit, classes⟩ :=
    di_canonical_limit_l (ZF.modelsKP Z) system.diagram
  obtain_dep ⟨z, hz, hzω⟩ := source.omega.1.1
  have hzfn : Fn0_d z ν z :=
    ⟨fun r hr => (hz r hr).elim, fun r hr => (hz r hr).elim, fun r hr => (hz r hr).elim⟩
  have hzJ := (system.indices z).mpr
    ⟨z, hzω, hzfn, fun i j x hi _ => hi.elim fun r hr => (hz r hr.2).elim⟩
  obtain_dep ⟨Q, hZ⟩ := system.codes
  obtain_dep ⟨d, _, hzd⟩ := hZ.2.1 z hzJ
  obtain_dep ⟨_, _, _, _, _, D, W, _, _, _, _, _, hm⟩ := system.components z d hzd
  obtain_dep ⟨B, hBD⟩ := hm.code.2.1
  obtain_dep ⟨u, hu⟩ := (kp_pair_l (ZF.modelsKP Z)).total z B
  have huA := (system.nodes u).mpr ⟨z, B, hu, d, D, W, hzd, hm.code.1, hBD⟩
  obtain_dep ⟨c, hc⟩ := (kp_pair_l (ZF.modelsKP Z)).total C V
  obtain_dep ⟨B₀, hB₀⟩ := limit.projection.2.1 u huA
  refine ⟨q, c, C, V, ⟨?_⟩⟩
  exact {
    indices := J₀
    order := O₀
    codes := Z₀
    nodes := A
    projection := p
    arrows := T
    relations := S
    system := system
    limit := limit
    classes := classes
    model := ⟨hc, ⟨B₀, hB₀.1⟩, limit.graph, limit.bounded⟩
    elementary := system.toEp_graph_d.elementary_l Z source family coherent }

/-- 良基性是规范商证书通往实际坍缩的唯一额外输入。 -/
theoremₛ Js_least_witness_active_canonical_ultrapower_d.collapse_l
    {ω κ ν K X R G q c C V : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ ν X G)
    (cert : Js_least_witness_active_canonical_ultrapower_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X R G q c C V)
    (wf : Wf_rel_d C V) :
    Ep_collapse_d Z ω X R q c C V :=
  ep_collapse_l Z source family cert.system cert.limit cert.model cert.elementary wf

/-- 给出良基性后，规范商证书成为完整的短扩张子极限证书。 -/
theoremₛ Js_least_witness_active_canonical_ultrapower_d.limit_l
    {ω κ ν K X R G q c C V : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ ν X G)
    (cert : Js_least_witness_active_canonical_ultrapower_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X R G q c C V)
    (wf : Wf_rel_d C V) :
    Ep_limit_d Z ω κ ν X R G := by
  exact ⟨cert.indices, cert.order, cert.codes, cert.nodes, cert.projection,
    cert.arrows, cert.relations, q, c, C, V, cert.system, cert.limit, cert.model,
    wf, cert.elementary, cert.collapse_l Z source family wf⟩

/-- 完整消费者：在同一 `G` 上产生普通超幂及新的实际源。 -/
theoremₛ Js_least_witness_active_canonical_ultrapower_d.it_ultra_l
    {ω κ ν K X R G q c C V c₀ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ ν X G)
    (code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X R)
    (cert : Js_least_witness_active_canonical_ultrapower_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X R G q c C V)
    (wf : Wf_rel_d C V) :
    ∃ d j, It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c₀ d j ∧ It_source_d Z ω d :=
  it_ultra_exists_l Z code (cert.limit_l Z source family wf)

/-- 恢复的同一短图在两个字面源上同时具有实际测度族、协调律和规范商证书。
    有限幂一致与后继截口内的主动真值分别列出，互不替代。 -/
theoremₛ js_least_witness_active_recovered_ultrapower_l
    {ω κ ν L K K' J J' E α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R)
    (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E)
    (commonRank : ∃ V β, M.mem V X ∧ M.mem V X' ∧
      Vr_d X β V ∧ Vr_d X' β V ∧ M.IsLimitOrdinal β ∧ M.mem ν V)
    (successor : M.SuccessorOf θ ν) :
    ∃ r H G v, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      M.mem G X ∧ Momega_support_cut_d ω ν H G ∧
      Momega_support_cut_d ω ν Ftop G ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H) ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U Ftop) ∧
      (∀ G', Momega_support_cut_d ω ν Ftop G' → G = G') ∧
      M.mem v X ∧ It_payload_d v κ ν G ∧
      Em_source_d ω κ ν X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X G ∧
      Em_source_d ω κ ν X' G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' G ∧
      Ea_agree_d ω ν X X' ∧ Ea_agree_d ω κ X X' ∧
      (∃ q c C W, Nonempty (Js_least_witness_active_canonical_ultrapower_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X R G q c C W)) ∧
      (∃ q' c' C' W', Nonempty (Js_least_witness_active_canonical_ultrapower_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' R' G q' c' C' W')) ∧
      Momega_active_measure_d ω X A one ν G ∧
      ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
        ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
          (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U G ∧ M.mem T U) := by
  obtain_dep ⟨r, H, G, v, rX, rE, row, gX, fullCut, topCut, _, _, unique,
    vX, payload, shortFamily, measure⟩ :=
    js_least_witness_merged_active_index_payload_l Z oa lev source shiftMap top family active
      ne zeroX oneX oL κν νL wide.cardinal_mem νl activeAt indexed
  have sub : M.MemberSubset ν L := oL.transitive ν νL
  have shortCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X G :=
    js_least_witness_active_cut_coherence_l Z topCoherent sub topCut
  obtain_dep ⟨V, β, hVX, hVX', rank, rank', hβ, hν⟩ := commonRank
  have initial : Ea_agree_d ω ν X X' :=
    js_least_witness_common_rank_finite_agreement_l Z wide wide' hVX rank hVX' rank' hβ hν
  have belowκ : Ea_agree_d ω κ X X' :=
    initial.mono_l Z (oν.transitive κ κν)
  have shortFamily' : Em_source_d ω κ ν X' G := shortFamily.transfer_l belowκ
  have shortCoherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' G := shortCoherent.transfer_l Z belowκ
  obtain_dep ⟨q, c, C, W, cert⟩ :=
    js_least_witness_active_canonical_ultrapower_l Z source shortFamily shortCoherent
  obtain_dep ⟨q', c', C', W', cert'⟩ :=
    js_least_witness_active_canonical_ultrapower_l Z source' shortFamily' shortCoherent'
  have cutClosed : M.MemberSubset θ X := by
    intro T hT
    rcases (successor T).mp hT with hTν | same
    · exact source.transitive ν wide.cardinal_mem T hTν
    · exact (Z.1.eq_of_same_members T ν same).symm ▸ wide.cardinal_mem
  refine ⟨r, H, G, v, rX, rE, row, gX, fullCut, topCut,
    (fun _ _ => fullCut.entry_l), (fun _ _ => topCut.entry_l), unique,
    vX, payload, shortFamily, shortCoherent, shortFamily', shortCoherent',
    initial, belowκ, ⟨q, c, C, W, cert⟩, ⟨q', c', C', W', cert'⟩, measure, ?_⟩
  intro n a T hn ha hT
  exact measure n a T hn ha (cutClosed T hT)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
