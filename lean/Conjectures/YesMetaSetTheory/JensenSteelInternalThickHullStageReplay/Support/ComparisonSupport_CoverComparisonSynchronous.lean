import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex
import Conjectures.YesMetaSetTheory.JensenSteelMovingCriticalPowerInclusion.CoverComparisonShorter
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability

/-! # 原比较分歧中的扩张子相容性

Jensen–Steel 5.6，Steel 8.6 Claim 1 与 9.7。同一步的两条完成行由
所属序列读出。较短扩张子出现得更早时，初段条件的直接序列分支将
它的原行放进后一比较模型。若该行有可接受性所需的新小子集，原
Jensen 索引失去基数性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原操作的 `ν` 由原 `N` 表读取。`l` 是由原行完成后得到的 Jensen 索引。
    Φ(T) 的 `λ` 具有单独的定义。 -/
structure Js_cover_indexed_move_d (ω Q E N S P i A p κ ν l F : M.Domain) : Prop where
  sequence : Rd_entry_d i A S
  operation : Rd_entry_d i p E
  payload : It_payload_d p κ ν F
  support : Rd_entry_d i ν N
  completed : Steel_indexed_application_d ω Q E S P i l

private theoremₛ Js_cover_indexed_move_d.completed_row_l
    {ω Q E N S P i A p κ ν l F : M.Domain}
    (h : Js_cover_indexed_move_d ω Q E N S P i A p κ ν l F)
    (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E) (sequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) S) :
    ∃ r H, Rd_entry_d i r P ∧ M.mem r A ∧ Rd_triple_d r l κ H ∧ M.IsOrdinal l ∧
      ((ν = l ∧ F = H) ∨ (M.mem ν l ∧ ∀ a U, Rd_entry_d a U F ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H)) := by
  obtain_dep ⟨_, B, r, p', κ', ν', F', H, _, seq, selected, owned, row, move, payload, ord, restrict⟩ :=
    h.completed
  have eqA := sequences.2 i B A seq h.sequence
  have eqP := moves.2 i p' p move h.operation
  subst B p'
  obtain ⟨eqκ, eqν, eqF⟩ := payload.unique_l h.payload
  subst κ' ν' F'
  exact ⟨r, H, selected, owned, row, ord, restrict⟩

/-- 同一步两侧都施加该索引上的完整扩张子时，原分歧排除两个图之间的
    全支撑限制。实际活动载荷的区别也可直接用于旧根排除。 -/
theoremₛ js_cover_same_step_full_support_excluded_l
    {ω Q E N S P i A p F Q' E' N' S' P' j B p' F' κ l X X' supports : M.Domain}
    (left : Js_cover_indexed_move_d ω Q E N S P i A p κ l l F)
    (right : Js_cover_indexed_move_d ω Q' E' N' S' P' j B p' κ l l F')
    (leftMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E) (rightMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E')
    (leftSequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) S) (rightSequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) S')
    (differs : Js_cover_first_disagreement_d A B l)
    (leftSingle : Js_cover_single_index_d A l) (rightSingle : Js_cover_single_index_d B l)
    (leftGraph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F) (rightGraph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F')
    (leftFamily : Em_source_d ω κ l X F) (rightFamily : Em_source_d ω κ l X' F')
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω l supports) :
    p ≠ p' ∧ ¬ (M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F F' supports ∨ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F' F supports) := by
  obtain_dep ⟨r, H, _, rA, row, _, restrict⟩ := left.completed_row_l Z leftMoves leftSequences
  obtain_dep ⟨r', H', _, rB, row', _, restrict'⟩ := right.completed_row_l Z rightMoves rightSequences
  have complete {G D : M.Domain} (h : (l = l ∧ G = D) ∨ (M.mem l l ∧
      ∀ a U, Rd_entry_d a U G ↔ (∃ n, M.mem n ω ∧ Fn0_d n l a) ∧ Rd_entry_d a U D)) : G = D := by
    rcases h with ⟨_, eq⟩ | ⟨loop, _⟩
    · exact eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l loop).elim
  have different : F ≠ F' := by
    intro equal
    have sameGraph := (complete restrict).symm.trans (equal.trans (complete restrict'))
    have absent := differs.selected_absent_l leftSingle rightSingle rA row
    subst H'
    obtain_dep ⟨v, tail, code⟩ := row
    obtain_dep ⟨v', tail', code'⟩ := row'
    have sameTail := kpair_unique_l M Z.1 tail tail'
    subst v'
    have sameRow := kpair_unique_l M Z.1 code code'
    subst r'
    exact absent rB
  constructor
  · intro eq
    subst p'
    exact different (left.payload.unique_l right.payload).2.2
  · intro compatible
    rcases compatible with h | h
    · exact different (js_cover_full_support_restriction_eq_l Z rightGraph rightFamily space h)
    · exact different (js_cover_full_support_restriction_eq_l Z leftGraph leftFamily space h).symm

/-- 较低层已经包含 `l` 的全部成员时，下一 Jensen 步中新出现的 `μ` 子集
    实际构造 `l ↪ μ`。所得图在同一个较晚比较载体内。 -/
private theoremₛ js_cover_index_shrink_from_birth_l
    {A b X l μ a U W C : M.Domain} (ob : M.IsOrdinal b) (level : Ja_value_d A b X)
    (accept : Ra_acceptable_d (ZF.modelsKP Z) A b) (ab : M.mem a b)
    (low : Ja_value_d A a U) (step : Ja_step_d A U W) (contains : M.MemberSubset l U)
    (ol : M.IsOrdinal l) (lX : M.mem l X) (small : M.mem μ l)
    (birth : M.mem C W ∧ ¬ M.mem C U ∧ M.MemberSubset C μ) :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f l μ := by
  have μU := contains μ small
  have μW := (ja_step_spec_l (ZF.models_kpi_l Z) step).2.1 μ μU
  obtain_dep ⟨g, gW, inject⟩ := accept a ab U W low step μ μW (ol.mem small) ⟨C, birth⟩
  have gX := (ja_value_equation_l (ZF.models_kpi_l Z) level g).mpr ⟨a, ab, U, low, W, step, gW⟩
  have μX := ja_value_trans_l (ZF.models_kpi_l Z) level l lX μ small
  exact ja_restrict_injection_l Z ob level gX lX μX inject contains

/-- 较早的左腿与较晚的右腿使用严格异长的扩张子时，排除可经直接初段条件
    读回的共同短限制。`indexBirth` 供给原谓词层中的新小子集与其出生步骤。
    正常性只用于较早的 `lh` 在同期左模型中的基数性。 -/
theoremₛ js_cover_asynchronous_short_restriction_excluded_l
    {ω β H J s t i j i' j' a α T Q G E Applied Degree N L D a' α' T' Q' G' E' Applied' Degree' N' L' D'
      S S' P P' A₀ A₁ A₀' A₁' p p' κ κ' ν ν' l l' F F' c X R b bound supports : M.Domain}
    (clock : Js_cover_disagreement_clock_d Z β H J)
    (early : Js_cover_synchronous_heads_d H s i j) (late : Js_cover_synchronous_heads_d H t i' j')
    (earlyIndex : Rd_entry_d s l J) (lateIndex : Rd_entry_d t l' J) (lengthOrder : M.mem l l')
    (leftTree : Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (rightTree : Js_phalanx_tables_d Z a' α' T' Q' G' E' Applied' Degree' N' L' D')
    (leftSequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) S) (rightSequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) S')
    (oldMove : Js_cover_indexed_move_d ω Q E N S P i A₀ p κ ν l F)
    (nextMove : Js_cover_indexed_move_d ω Q' E' N' S' P' j' A₁' p' κ' ν' l' F')
    (oldRight : Rd_entry_d j A₀' S') (lateLeft : Rd_entry_d i' A₁ S)
    (oldDiff : Js_cover_first_disagreement_d A₀ A₀' l)
    (boundOrdinal : M.IsOrdinal bound)
    (candidate : ∃ k, M.mem k bound ∧ Js_cover_sequence_disagree_d A₁ A₁' k)
    (lateSelection : ∀ k, M.mem k bound → Js_cover_first_disagreement_d A₁ A₁' k → Rd_entry_d t k J)
    (oldSingle : Js_cover_single_index_d A₀ l) (oldSingle' : Js_cover_single_index_d A₀' l)
    (nextSingle : Js_cover_single_index_d A₁ l') (nextSingle' : Js_cover_single_index_d A₁' l')
    (lateRow : Rd_entry_d i' c Q) (lateModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (ob : M.IsOrdinal b) (level : Ja_value_d A₁ b X) (accept : Ra_acceptable_d (ZF.modelsKP Z) A₁ b)
    (normalCardinal : M.mem i i' → Steel_indexed_application_d ω Q E S P i l →
      Rd_entry_d i' c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R →
      M.mem l X ∧ ∀ μ f, M.mem μ l → M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f l μ)
    (initialSegment : ∀ r K₀ r' K₁, Rd_entry_d i r P → Rd_triple_d r l κ K₀ →
      M.mem r A₀ → ¬ M.mem r A₀' → Rd_entry_d j' r' P' → Rd_triple_d r' l' κ' K₁ →
      M.mem r' A₁' → ¬ M.mem r' A₁ → Rd_entry_d j A₀' S' → Rd_entry_d i' A₁ S →
      Rd_entry_d i ν N → Rd_entry_d j' ν' N' →
      ((ν = l ∧ F = K₀) ∨ (M.mem ν l ∧ ∀ a U, Rd_entry_d a U F ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U K₀)) →
      ((ν' = l' ∧ F' = K₁) ∨ (M.mem ν' l' ∧ ∀ a U, Rd_entry_d a U F' ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν' a) ∧ Rd_entry_d a U K₁)) →
      ((Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ν supports ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F F' supports) ∨
        (Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ν' supports ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F' F supports)) → M.mem r A₁')
    (indexBirth : ∀ r K₀, M.mem r A₁ → Rd_triple_d r l κ K₀ →
      ∃ a U W μ Z₀, M.mem a b ∧ Ja_value_d A₁ a U ∧ Ja_step_d A₁ U W ∧ M.MemberSubset l U ∧
        M.mem μ l ∧ M.mem Z₀ W ∧ ¬ M.mem Z₀ U ∧ M.MemberSubset Z₀ μ) :
    ¬ ((Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ν supports ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F F' supports) ∨
      (Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ν' supports ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F' F supports)) := by
  intro compatible
  obtain_dep ⟨r, K₀, selected, owned, row, ol, restriction⟩ :=
    oldMove.completed_row_l Z leftTree.moves leftSequences
  obtain_dep ⟨r', K₁, selected', owned', row', ol', restriction'⟩ :=
    nextMove.completed_row_l Z rightTree.moves rightSequences
  obtain_dep ⟨k, kBound, least⟩ := js_cover_first_disagreement_l Z boundOrdinal candidate
  have sameIndex := clock.indices.2 t k l' (lateSelection k kBound least) lateIndex
  have nextDiff : Js_cover_first_disagreement_d A₁ A₁' l' := sameIndex ▸ least
  have iBefore := (clock.owners_before_l Z early late earlyIndex lateIndex ol' lengthOrder).1
  obtain ⟨lX, noSmall⟩ := normalCardinal iBefore oldMove.completed lateRow lateModel
  have miss := oldDiff.selected_absent_l oldSingle oldSingle' owned row
  have miss' := nextDiff.symm_l.selected_absent_l nextSingle' nextSingle owned' row'
  have onRight := initialSegment r K₀ r' K₁ selected row owned miss selected' row' owned' miss' oldRight lateLeft
    oldMove.support nextMove.support restriction restriction' compatible
  have onLeft := (nextDiff.below l r κ K₀ lengthOrder row).mpr onRight
  obtain_dep ⟨a₀, U, W, μ, C₀, ab, low, step, contains, small, birth⟩ := indexBirth r K₀ onLeft row
  obtain_dep ⟨f, fX, injection⟩ := js_cover_index_shrink_from_birth_l Z ob level accept ab low step contains
    ol lX small birth
  exact noSmall μ f small fX injection

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
