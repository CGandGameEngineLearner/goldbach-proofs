import Conjectures.YesMetaSetTheory.StackingLimitLocalEvaluations.CertifiedLimitSchedule
import Conjectures.YesMetaSetTheory.StackingCertifiedShortDomain.CertifiedShortDomain
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFragment
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 认证极限之后的主动呈示

Stacking 2.12 中，阶段索引 ξ、Jensen 宏索引 b 和短载体的实际序数高度 η
各有用途。将原短扩张子在 η 的唯一顶行连同被动码接入阶段证据表。
旧表仍在 ξ 以下逐行读回，新行记录取核前的主动呈示。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 阶段证据表保留旧核档案的全部条目。末两行记录同一个被动载体和
    在其真实序数高度上接入原顶扩张子得到的主动呈示。 -/
structure Stacking_limit_activation_d
    (ξ F σ τ B b N P η κ H p s r V : M.Domain) : Prop where
  next : M.SuccessorOf σ ξ
  length : M.SuccessorOf τ σ
  sequence : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) B τ
  archive_restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F B ξ
  limit : Ra_liminf_d ξ B b N P
  passive_entry : Rd_entry_d ξ p B
  passive_code : Rt_tuple_d (fun i : Fin 3 => [b, N, P].get i) p
  active_entry : Rd_entry_d σ s B
  active_code : KPair_d M s p r
  top_code : Rd_triple_d r η κ H
  top_insert : ∀ t, M.mem t V ↔ M.mem t P ∨ t = r
  passive_rows : Je_seq_passive_cut_d V η P
  top_rows : ∀ t κ' H', M.mem t V → Rd_triple_d t η κ' H' →
    t = r ∧ κ' = κ ∧ H' = H
  carrier_trace : Ra_cut_d V N P
  carrier_level : Ja_value_d V b N

private theoremₛ stacking_triple_index_below_l
    {η N t i k G : M.Domain}
    (height : Ra_height_d η N) (tr : M.TransitiveSet N)
    (inside : M.mem t N) (ord : M.IsOrdinal i)
    (row : Rd_triple_d t i k G) : M.mem i η := by
  obtain_dep ⟨q, _, tag⟩ := row
  exact (height i).mpr ⟨(tag.mem_l M tr inside).1, ord⟩

private theoremₛ stacking_limit_preserved_in_stage_evidence_l
    {ξ F B b N P : M.Domain}
    (keep : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F B ξ) (limit : Ra_liminf_d ξ F b N P) :
    Ra_liminf_d ξ B b N P := by
  have prefixes i β X A (hi : M.mem i ξ) :
      Ra_archive_prefix_d B i β X A ↔ Ra_archive_prefix_d F i β X A := by
    constructor
    · rintro ⟨p, v, row, tail⟩
      exact ⟨p, v, (keep.2 i p).mpr ⟨hi, row⟩, tail⟩
    · rintro ⟨p, v, row, tail⟩
      exact ⟨p, v, ((keep.2 i p).mp row).2, tail⟩
  have stable β X A : Ra_stable_d ξ B β X A ↔ Ra_stable_d ξ F β X A := by
    constructor
    · rintro ⟨i, hi, tail⟩
      exact ⟨i, hi, fun j hj ij => (prefixes j β X A hj).mp (tail j hj ij)⟩
    · rintro ⟨i, hi, tail⟩
      exact ⟨i, hi, fun j hj ij => (prefixes j β X A hj).mpr (tail j hj ij)⟩
  refine ⟨limit.1, limit.2.1, fun β X A => (stable β X A).trans (limit.2.2.1 β X A), ?_⟩
  intro x
  constructor
  · intro xP
    obtain_dep ⟨β, X, A, h, xA⟩ := (limit.2.2.2 x).mp xP
    exact ⟨β, X, A, (stable β X A).mpr h, xA⟩
  · rintro ⟨β, X, A, h, xA⟩
    exact (limit.2.2.2 x).mpr ⟨β, X, A, (stable β X A).mp h, xA⟩

/-- 构造实际顶行和带主动呈示的阶段证据表。顶行在载体之外，旧的谓词迹
    仍给出同一个 Jensen 层。按实际高度截取时恢复整份被动序列。 -/
theoremₛ stacking_limit_activation_from_readback_l
    {ξ F b N P η κ H : M.Domain}
    (history : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F ξ)
    (limit : Ra_liminf_d ξ F b N P)
    (oη : M.IsOrdinal η) (height : Ra_height_d η N)
    (indexed : Je_seq_indexed_d P) (inside : M.MemberSubset P N) :
    ∃ σ τ B p s r V, Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V := by
  let L := ZF.models_kpi_l Z
  have tr := ja_value_trans_l L limit.2.1
  obtain_dep ⟨coord, coordCode⟩ := (kp_pair_l (ZF.modelsKP Z)).total κ H
  obtain_dep ⟨r, rCode⟩ := (kp_pair_l (ZF.modelsKP Z)).total η coord
  have top : Rd_triple_d r η κ H := ⟨coord, coordCode, rCode⟩
  have rOutside : ¬ M.mem r N := fun h =>
    KP.mem_irrefl_d (ZF.modelsKP Z) η (stacking_triple_index_below_l height tr h oη top)
  obtain_dep ⟨V, memV⟩ := KP.exists_insert (ZF.modelsKP Z) P r
  have cut : Je_seq_passive_cut_d V η P := by
    intro t
    constructor
    · intro tP
      obtain_dep ⟨i, k, G, oi, row⟩ := indexed t tP
      exact ⟨(memV t).mpr (.inl tP),
        i, stacking_triple_index_below_l height tr (inside t tP) oi row, k, G, row⟩
    · rintro ⟨tV, i, iη, k, G, row⟩
      rcases (memV t).mp tV with tP | rfl
      · exact tP
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) η ((row.unique_l top).1 ▸ iη)).elim
  have topRows t k G (tV : M.mem t V) (row : Rd_triple_d t η k G) :
      t = r ∧ k = κ ∧ G = H := by
    rcases (memV t).mp tV with tP | rfl
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) η
        (stacking_triple_index_below_l height tr (inside t tP) oη row)).elim
    · exact ⟨rfl, (row.unique_l top).2⟩
  have trace : Ra_cut_d V N P := ra_cut_iff_l.mpr fun t =>
    ⟨fun tP => ⟨inside t tP, (memV t).mpr (.inl tP)⟩,
      fun ⟨tN, tV⟩ => ((memV t).mp tV).elim id (fun e => (rOutside (e ▸ tN)).elim)⟩
  have level : Ja_value_d V b N := ja_value_congr_l L limit.1 limit.2.1 fun x xN =>
    (((ra_cut_iff_l.mp trace) x).trans (and_iff_right xN))
  obtain_dep ⟨p, pc⟩ := rt_tuple_exists_l (ZF.modelsKP Z) (fun i : Fin 3 => [b, N, P].get i)
  obtain_dep ⟨s, sc⟩ := (kp_pair_l (ZF.modelsKP Z)).total p r
  obtain_dep ⟨σ, oσ, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) history.1
  obtain_dep ⟨τ, oτ, last⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oσ
  obtain_dep ⟨G, gSeq, gRead⟩ :=
    Structure.IsSequenceOfLength.exists_append (value := p) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) history oσ next
  obtain_dep ⟨B, seq, read⟩ :=
    Structure.IsSequenceOfLength.exists_append (value := s) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) gSeq oτ last
  have archiveRestriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F B ξ := by
    refine ⟨history.2.1.1, fun i v => ⟨?_, ?_⟩⟩
    · intro iv
      exact ⟨(history.2.2 i).mpr ⟨v, iv⟩,
        (read i v).mpr (.inl ((gRead i v).mpr (.inl iv)))⟩
    · rintro ⟨hi, iv⟩
      rcases (read i v).mp iv with old | ⟨atNext, _⟩
      · rcases (gRead i v).mp old with old | ⟨atLimit, _⟩
        · exact old
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ξ (atLimit ▸ hi)).elim
      · have σξ : M.mem σ ξ := atNext ▸ hi
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) σ (oσ.transitive ξ next.predecessor_mem σ σξ)).elim
  have passive : Rd_entry_d ξ p B := (read ξ p).mpr (.inl ((gRead ξ p).mpr (.inr ⟨rfl, rfl⟩)))
  have active : Rd_entry_d σ s B := (read σ s).mpr (.inr ⟨rfl, rfl⟩)
  exact ⟨σ, τ, B, p, s, r, V, next, last, seq, archiveRestriction,
    stacking_limit_preserved_in_stage_evidence_l Z archiveRestriction limit, passive, pc, active, sc, top,
    memV, cut, topRows, trace, level⟩

/-- 从原共尾阶段表确定极限。同一短图仍精确以短载体内的 κ 子集为定义域，
    仍是原长图的截取，并用原证书和同一个临界点序列限制验证新顶行。 -/
theoremₛ stacking_certified_limit_activation_l
    {ξ F b N E₀ δ heights stages η ω κ γ α A E a c R d S q D Eκ Full W H U : M.Domain}
    (history : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F ξ)
    (target : Ja_value_d E₀ b N)
    (heightSequence : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) heights δ b)
    (stageSequence : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) stages δ ξ)
    (retained : ∀ i β k X C, Rd_entry_d i β heights → Rd_entry_d i k stages →
      Ja_value_d E₀ β X → Ra_cut_d E₀ X C →
      ∀ j, M.mem j ξ → (k = j ∨ M.mem k j) → Ra_archive_prefix_d F j β X C)
    (nextAbsent : ∀ i i' β k X C, M.mem i' δ → M.SuccessorOf i' i →
      Rd_entry_d i' β heights → Rd_entry_d i k stages →
      Ja_value_d E₀ β X → Ra_cut_d E₀ X C → ¬ Ra_archive_prefix_d F k β X C)
    (oη : M.IsOrdinal η) (height : Ra_height_d η N)
    (indexed : Je_seq_indexed_d E₀)
    (lowCut : Je_seq_passive_cut_d E₀ κ Eκ) (lowInside : M.MemberSubset Eκ N)
    (source : Ja_value_d E a A)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d N E₀ S)
    (qMap : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 dst.1)
    (above : M.mem κ α) (qMove : Rd_entry_d κ α q)
    (qFixed : ∀ t, M.mem t κ → Rd_entry_d t t q)
    (initial : M.MemberSubset N U)
    (oldSubsets : ∀ x, M.mem x U → M.MemberSubset x κ → M.mem x A)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (fullFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) Full D W)
    (fragment : Je_fragment_d α Full H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H q D)
    (missing : ¬ M.mem H U)
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ α A Eκ H) :
    ∃ P Wα σ τ B p s r V, Ra_cut_d E₀ N P ∧
      (∀ x, M.mem x D ↔ M.mem x N ∧ M.MemberSubset x κ) ∧
      M.IsPowerSetOf Wα α ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H D Wα ∧
      Je_fragment_d α Full H ∧
      (∀ x z, Rd_entry_d x z H ↔ M.mem x N ∧ M.MemberSubset x κ ∧ Rd_entry_d x z q) ∧
      M.mem α η ∧ Je_seq_passive_cut_d P κ Eκ ∧
      Je_seq_passive_cut_d V κ Eκ ∧
      Stacking_collapse_cert_2_2_d Z ω κ γ α N Eκ H ∧
      ¬ M.mem H N ∧ Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V := by
  obtain_dep ⟨P, trace, limit⟩ := stacking_certified_limit_from_schedule_l Z history.2.1
    target heightSequence stageSequence retained nextAbsent
  obtain_dep ⟨dom, shortCert⟩ := stacking_certified_short_domain_l Z limit.1 source target
    src dst qMap above qMove qFixed initial oldSubsets domain cert
  have criticalCut : Je_seq_passive_cut_d P κ Eκ := by
    intro t
    refine (lowCut t).trans ⟨?_, ?_⟩
    · rintro ⟨tE, ht⟩
      have tκ := (lowCut t).mpr ⟨tE, ht⟩
      exact ⟨trace.2 t (lowInside t tκ) tE, ht⟩
    · rintro ⟨tP, ht⟩
      exact ⟨(trace.1 t tP).2, ht⟩
  have indexedP : Je_seq_indexed_d P := fun t ht => indexed t (trace.1 t ht).2
  obtain_dep ⟨σ, τ, B, p, s, r, V, step⟩ := stacking_limit_activation_from_readback_l Z
    (κ := κ) (H := H) history limit oη height indexedP (fun x hx => (trace.1 x hx).1)
  obtain_dep ⟨graphDomain, small, single⟩ :=
    fragment.domain_l (ZF.modelsKP Z) (fn0_of_function_l (ZF.modelsKP Z) fullFn)
  obtainₛ Wα, power := ⟪𝒫(α)⟫
  have shortFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H D Wα := by
    refine ⟨⟨fun v hv => fragment.rows_l hv, single⟩, graphDomain, ?_⟩
    intro x hx
    obtain_dep ⟨z, xz⟩ := (graphDomain x).mp hx
    exact ⟨z, (power z).mpr (small x z xz), xz⟩
  have measured x z : Rd_entry_d x z H ↔ M.mem x N ∧ M.MemberSubset x κ ∧ Rd_entry_d x z q :=
    (restriction.2 x z).trans ⟨fun ⟨hx, xz⟩ =>
      ⟨((dom x).mp hx).1, ((dom x).mp hx).2, xz⟩,
      fun ⟨hx, small, xz⟩ => ⟨(dom x).mpr ⟨hx, small⟩, xz⟩⟩
  let L := ZF.models_kpi_l Z
  have qFin := qMap.s0_l.fin_map_l (ZF.modelsKP Z) src dst (ja_value_trans_l L source) (ja_value_trans_l L target)
  have oγ := shortCert.2.1.isCardinal.1
  have oα : M.IsOrdinal α := shortCert.1.elim (fun e => e.symm ▸ oγ) oγ.mem
  have αη := (height α).mpr ⟨qFin.inject.1.output_mem_of_pairMember qMove, oα⟩
  have κη := oη.transitive α αη κ above
  have activeCut : Je_seq_passive_cut_d V κ Eκ := by
    intro t
    refine (criticalCut t).trans (and_congr_left fun below => ?_)
    obtain_dep ⟨i, iκ, k, G, row⟩ := below
    have bound : Je_seq_index_below_d t η := ⟨i, oη.transitive κ κη i iκ, k, G, row⟩
    exact ⟨fun ht => ((step.passive_rows t).mp ht).1,
      fun ht => (step.passive_rows t).mpr ⟨ht, bound⟩⟩
  exact ⟨P, Wα, σ, τ, B, p, s, r, V, trace, dom, power, shortFn, fragment,
    measured, αη, criticalCut, activeCut, shortCert, fun h => missing (initial H h), step⟩

/-- 在后续序列的严格初段确实吸收这个主动呈示时，恢复原被动序列，
    读回原临界点及短图，并证明原短图属于后续传递载体。 -/
theoremₛ Stacking_limit_activation_d.read_in_extension_l
    {ξ F σ τ B b N P η κ H p s r V E ζ T : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (oζ : M.IsOrdinal ζ) (ηζ : M.mem η ζ)
    (later : Je_seq_passive_cut_d E ζ V) (tr : M.TransitiveSet T) (stored : M.MemberSubset E T) :
    Je_seq_passive_cut_d E η P ∧ M.mem r E ∧ M.mem H T ∧
      (∀ t κ' H', M.mem t E → Rd_triple_d t η κ' H' →
        t = r ∧ κ' = κ ∧ H' = H) := by
  constructor
  · intro t
    refine (step.passive_rows t).trans (and_congr_left fun below => ?_)
    obtain_dep ⟨i, iη, k, G, row⟩ := below
    have bound : Je_seq_index_below_d t ζ := ⟨i, oζ.transitive η ηζ i iη, k, G, row⟩
    exact ⟨fun h => ((later t).mp h).1, fun h => (later t).mpr ⟨h, bound⟩⟩
  · have rE := ((later r).mp ((step.top_insert r).mpr (.inr rfl))).1
    obtain_dep ⟨q, qCode, tag⟩ := step.top_code
    have hT := (qCode.mem_l M tr (tag.mem_l M tr (stored r rE)).2).2
    refine ⟨rE, hT, ?_⟩
    intro t k G tE row
    exact step.top_rows t k G ((later t).mpr ⟨tE, η, ηζ, k, G, row⟩) row

end YesMetaZFC.SetTheory.InnerModel.Stacking
