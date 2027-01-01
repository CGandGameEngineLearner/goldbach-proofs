import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.Support_CoverComparisonLastRoot
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalCommonLayer
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoveringTerminalComparisonLayer
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermReadback


/-! # Jensen–Steel 3.1 的有限度末端比较 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_terminal_rows_of_passive_cut_l
    {E F cut P i x y p : M.Domain}
    (left : Je_seq_passive_cut_d E cut P) (right : Je_seq_passive_cut_d F cut P)
    (hi : M.mem i cut) (tag : Rd_triple_d p i x y) : M.mem p E ↔ M.mem p F := by
  have low : Je_seq_index_below_d p cut := ⟨i, hi, x, y, tag⟩
  exact ⟨fun hp => ((right p).mp ((left p).mpr ⟨hp, low⟩)).1,
    fun hp => ((left p).mp ((right p).mpr ⟨hp, low⟩)).1⟩

/-- 原反射和替换保留的被动截取约束首次分歧。末端保留索引由同一普通树
    的首个实际活动行读取。若终点是树根，则用原模型表和序列表识别两端。
    两种情形均产出实际的共同层所给的幂集包含及平方编号。 -/
theoremₛ js_cover_terminal_common_power_from_original_comparison_l
    {ω κ K W RW S Y RY E F G μ ν η lam P w z r t b T Q J Moves Seq Chosen : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W RW) (limκ : M.IsLimitOrdinal κ)
    (next : Js_internal_cardinal_successor_d Z W κ lam) (limLam : M.IsLimitOrdinal lam)
    (oμ : M.IsOrdinal μ) (levelW : Ja_value_d E μ W) (accW : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (oν : M.IsOrdinal ν) (levelS : Ja_value_d F ν S) (ordS : M.MemberSubset lam S)
    (oη : M.IsOrdinal η) (levelY : Ja_value_d G η Y) (accY : Ra_acceptable_d (ZF.modelsKP Z) G η)
    (rowsW : Je_seq_indexed_d E) (rowsS : Je_seq_indexed_d F) (rowsY : Je_seq_indexed_d G)
    (passiveW : Je_seq_passive_cut_d E lam P) (passiveS : Je_seq_passive_cut_d F lam P)
    (left : It_tree_d Z ω w b T Q J Moves) (zero : ∀ x, ¬ M.mem x r)
    (wModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) w W RW) (yRow : Rd_entry_d t z Q) (yModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y RY)
    (seq : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq) (seqW : Rd_entry_d r E Seq) (seqY : Rd_entry_d t G Seq)
    (stage : t = r ∨ ∃ i ell first,
      M.mem i t ∧ Steel_indexed_application_d ω Q Moves Seq Chosen i ell ∧
      (∀ j l, M.mem j i → Steel_indexed_application_d ω Q Moves Seq Chosen j l → False) ∧
      M.IsOrdinal first ∧ Js_cover_first_disagreement_d E F first ∧ (first = ell ∨ M.mem first ell))
    (retained : ∀ i ell, M.mem i t → Steel_indexed_application_d ω Q Moves Seq Chosen i ell →
      (∀ j l, M.mem j i → Steel_indexed_application_d ω Q Moves Seq Chosen j l → False) →
      M.IsLimitOrdinal ell ∧ M.MemberSubset ell W ∧ M.mem ell Y ∧
      ∃ D, Je_seq_passive_cut_d E ell D ∧ Je_seq_passive_cut_d G ell D ∧
        ∀ a g, M.mem a ell → M.mem g Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g ell a) :
    M.mem κ Y ∧
    (∀ X, M.mem X Y → M.MemberSubset X κ → M.mem X W) ∧
    (∀ X, M.mem X W → M.MemberSubset X κ → M.mem X S) ∧
    ∃ B q, M.mem q W ∧ M.mem q Y ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) B κ κ ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q B κ := by
  obtain_dep ⟨oLam, κLam, lamW, cardW, _⟩ := js_phalanx_internal_successor_numbering_l Z root next
  have lowS i x y p (hi : M.mem i lam) (tag : Rd_triple_d p i x y) :=
    js_cover_terminal_rows_of_passive_cut_l passiveW passiveS hi tag
  have target : M.MemberSubset lam Y ∧
      (∀ i x y p, M.mem i lam → Rd_triple_d p i x y → (M.mem p E ↔ M.mem p G)) ∧
      (∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f lam κ) := by
    rcases stage with eq | ⟨i, ell, first, it, active, earliest, ofirst, disagreement, growth⟩
    · subst t
      have ez := left.diagram.model_function.2 r z w yRow (left.root r zero)
      subst z
      obtain ⟨ey, _⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) yModel.1 wModel.1
      subst Y
      have eg := seq.2 r G E seqY seqW
      subst G
      exact ⟨root.transitive lam lamW, fun _ _ _ _ _ _ => Iff.rfl,
        js_phalanx_no_small_injection_l Z root oLam lamW cardW κ κLam⟩
    · obtain_dep ⟨limEll, ellW, ellY, D, cutW, cutY, cardinal⟩ := retained i ell it active earliest
      have firstBound : lam = first ∨ M.mem lam first := by
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oLam ofirst with eq | lt | gt
        · exact Or.inl eq
        · exact Or.inr lt
        · obtain_dep ⟨p, x, y, tag, differs⟩ := disagreement.differs
          have agree := lowS first x y p gt tag
          exact (differs.elim (fun h => h.2 (agree.mp h.1)) (fun h => h.2 (agree.mpr h.1))).elim
      have bound : lam = ell ∨ M.mem lam ell := by
        rcases growth with eq | lt
        · exact eq ▸ firstBound
        · exact Or.inr (firstBound.elim (fun eq => eq.symm ▸ lt) (limEll.1.transitive first lt lam))
      have incl : M.MemberSubset lam ell := bound.elim (fun eq x hx => eq ▸ hx) (limEll.1.transitive lam)
      have lowEll i x y p (hi : M.mem i ell) (tag : Rd_triple_d p i x y) :=
        js_cover_terminal_rows_of_passive_cut_l cutW cutY hi tag
      exact ⟨fun x hx => ja_value_trans_l (ZF.models_kpi_l Z) levelY ell ellY x (incl x hx),
        fun i x y p hi tag => lowEll i x y p (incl i hi) tag,
        js_cover_terminal_no_shrink_at_index_l Z root next limLam oμ levelW oη levelY accY
          limEll ellW ellY bound rowsW rowsY lowEll cardinal⟩
  obtain_dep ⟨τ, B, D, τW, τS, τY, shareW, shareS, shareY, height, _, _, _⟩ :=
    js_cover_terminal_layer_from_rows_l Z root next limLam oμ levelW oν levelS oη levelY
      ordS target.1 rowsW rowsS rowsY lowS target.2.1
  exact js_cover_terminal_common_power_l Z root limκ next oμ levelW accW levelS oη levelY accY
    τW τS τY shareW shareS shareY height (fun _ => target.2.2)

/-- Case 1。最小项编号由原 κ-生成见证产生。`j` 是原末根到比较终点的
    实际箭头，κ 以下的固定性从其交换点行读出。同一箭头的谓词 Σ₁ 搬运
    将原编号送入终点求值载体，产生共同层必须送回 `S` 的遗漏对角集。 -/
theoremₛ js_cover_terminal_finite_from_original_comparison_l
    {ω κ K W RW S H Y RY E F G μ ν ζ η lam cut P w z r t b T Q J Moves Seq Chosen
      N V A D π ran img lamBar a β Tree Models Maps Ops Applied Degrees Exchange Lengths Drop
      s c₀ rs d₀ rh j c B BRel d C CRel ρ p seed : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W RW) (limκ : M.IsLimitOrdinal κ)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V) (reflect : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V D π)
    (atLam : Rd_entry_d lamBar lam π) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran π)
    (cofinal : ∀ x, M.mem x lam → ∃ y, M.mem y ran ∧ M.mem y lam ∧ M.mem x y)
    (image : ∀ y, M.mem y img ↔ ∃ x, M.mem x lamBar ∧ Rd_entry_d x y π)
    (union : M.IsUnionOf cut img)
    (oμ : M.IsOrdinal μ) (levelW : Ja_value_d E μ W) (accW : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (oν : M.IsOrdinal ν) (levelS : Ja_value_d F ν S) (ordS : M.MemberSubset cut S)
    (oη : M.IsOrdinal η) (levelY : Ja_value_d G η Y) (accY : Ra_acceptable_d (ZF.modelsKP Z) G η)
    (beforeY : M.mem ζ η) (levelH : Ja_value_d G ζ H)
    (rowsW : Je_seq_indexed_d E) (rowsS : Je_seq_indexed_d F) (rowsY : Je_seq_indexed_d G)
    (passiveW : Je_seq_passive_cut_d E cut P) (passiveS : Je_seq_passive_cut_d F cut P)
    (left : It_tree_d Z ω w b T Q J Moves) (zero : ∀ x, ¬ M.mem x r)
    (wModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) w W RW) (yRow : Rd_entry_d t z Q) (yModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y RY)
    (seq : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq) (seqW : Rd_entry_d r E Seq) (seqY : Rd_entry_d t G Seq)
    (stage : t = r ∨ ∃ i ell first,
      M.mem i t ∧ Steel_indexed_application_d ω Q Moves Seq Chosen i ell ∧
      (∀ j l, M.mem j i → Steel_indexed_application_d ω Q Moves Seq Chosen j l → False) ∧
      M.IsOrdinal first ∧ Js_cover_first_disagreement_d E F first ∧ (first = ell ∨ M.mem first ell))
    (retained : ∀ i ell, M.mem i t → Steel_indexed_application_d ω Q Moves Seq Chosen i ell →
      (∀ j l, M.mem j i → Steel_indexed_application_d ω Q Moves Seq Chosen j l → False) →
      M.IsLimitOrdinal ell ∧ M.MemberSubset ell W ∧ M.mem ell Y ∧
      ∃ D, Je_seq_passive_cut_d E ell D ∧ Je_seq_passive_cut_d G ell D ∧
        ∀ v g, M.mem v ell → M.mem g Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g ell v)
    (right : Js_phalanx_tables_d Z a β Tree Models Maps Ops Applied Degrees Exchange Lengths Drop)
    (actual : Js_phalanx_actual_maps_d Z ω a Tree Models Maps Drop)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω Tree Models Maps Ops i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d Tree Models Maps s)
    (sources : ∀ i e, Rd_entry_d i e Models → It_source_d Z ω e)
    (literal : ∀ i e, Rd_entry_d i e Models → It_mem_d (kp_pair_l (ZF.modelsKP Z)) e)
    (second : M.SuccessorOf a r)
    (firstExchange : Js_first_exchange_d Tree Ops Exchange) (atκ : Rd_entry_d r κ Exchange)
    (sRow : Rd_entry_d a c₀ Models) (sModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ S rs)
    (hRow : Rd_entry_d s d₀ Models) (hModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₀ H rh) (last : It_map_d Maps a s j)
    (sourceTrace : Ra_cut_d F S B) (targetTrace : Ra_cut_d G H C)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B BRel) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C CRel)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c BRel d CRel j sx.1 sy.1)
    (sound : Js_terminal_sound_projection_d Z ω κ F ν S c BRel ρ p seed) : False := by
  obtain_dep ⟨oLam, κLam, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z root next
  have cutEq := js_cover_terminal_reflection_cut_l Z root.omega tn tv reflect oLam atLam range cofinal image union
  subst cut
  have limLam : M.IsLimitOrdinal lam := ⟨oLam, ⟨κ, κLam⟩, fun x hx => by
    obtain ⟨y, _, hy, xy⟩ := cofinal x hx
    exact ⟨y, hy, xy⟩⟩
  obtain_dep ⟨κY, fromY, toS, B₀, q, qW, qY, square, pairNumber⟩ :=
    js_cover_terminal_common_power_from_original_comparison_l Z root limκ next limLam
      oμ levelW accW oν levelS ordS oη levelY accY rowsW rowsS rowsY passiveW passiveS
      left zero wModel yRow yModel seq seqW seqY stage retained
  have κS := ordS κ κLam
  have fixed := (js_cover_comparison_last_root_embedding_l Z right actual steps limits sources literal
    firstExchange second.predecessor_mem atκ limκ.1 rfl sRow sModel
    (fun x hx => ordS x (oLam.transitive κ κLam x hx)) hRow hModel last).2.2
  have tY := ja_value_trans_l (ZF.models_kpi_l Z) levelY
  have hHY := ja_value_mem_l (ZF.models_kpi_l Z) beforeY levelH levelY
  have cY := (ja_value_closed_l (ZF.models_kpi_l Z) oη levelY).2 H hHY C targetTrace
  obtain_dep ⟨Y₀, R₀, _, actualY, sourceY⟩ := (left.sources t z yRow).mem_l Z ⟨Y, RY, yModel, tY⟩
  obtain ⟨eY, eR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) actualY.1 yModel.1
  subst Y₀ R₀
  obtain_dep ⟨ν', oν', ss⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oν
  obtain_dep ⟨S', aboveS⟩ := ja_value_exists_l (ZF.models_kpi_l Z) F ν'
  obtain_dep ⟨F₀, γ, L, U, v, E₀, h, cutS, og, termOrder, pair, uS, vS, eS, _, _, number, least⟩ :=
    js_cover_terminal_original_least_term_numbering_l Z root.omega limκ κS oν levelS sound oν' aboveS
      (ja_value_mem_l (ZF.models_kpi_l Z) ss.predecessor_mem levelS aboveS)
  have levelCut := ja_value_trace_l (ZF.models_kpi_l Z) oν levelS cutS
  have sameCut := ra_cut_unique_l Z.1 cutS sourceTrace
  have sourceSame x (_ : M.mem x S) : M.mem x F₀ ↔ M.mem x B := by rw [sameCut]
  obtain_dep ⟨_, _, _, _, _, _, _, D₀, dW, dκ, omitted⟩ :=
    js_cover_terminal_finite_of_local_term_l Z root oν levelCut (ja_value_trans_l (ZF.models_kpi_l Z) levelH)
      sx sy sourceSame map fixed og termOrder pair κS sound.parameter_mem uS vS eS number least
      tY yModel sourceY.theory κY hHY cY qW qY square pairNumber fromY
  exact omitted (toS D₀ dW dκ)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
