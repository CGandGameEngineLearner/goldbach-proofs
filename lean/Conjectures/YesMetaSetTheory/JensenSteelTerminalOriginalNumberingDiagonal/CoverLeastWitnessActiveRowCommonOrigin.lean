import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessFirstActiveMoveAgreement
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CoverLeastWitnessNativeActiveShortFromSequence
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxCoverLimitLayer

/-! # Claim 5.4 的末活动行与支撑原像 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

section OriginalLeg

variable (Z : M.Models ZF)

/-- 同时把两个极限代表运到指定共尾集上的一条原入腿。 -/
private theoremₛ js_cover_limit_common_representatives_l
    {ω α s T Q G B d X R y z : M.Domain}
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G)
    (coverage : It_limit_d T Q G s)
    (top : Rd_entry_d s d Q) (topModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (cofinal : ∀ i, M.mem i s → Rd_entry_d i s T →
      ∃ j, M.mem j B ∧ M.mem j s ∧ Rd_entry_d i j T ∧ Rd_entry_d j s T)
    (hy : M.mem y X) (hz : M.mem z X) :
    ∃ i f y₀ z₀, M.mem i B ∧ M.mem i s ∧ Rd_entry_d i s T ∧
      It_map_d G i s f ∧ Rd_entry_d y₀ y f ∧ Rd_entry_d z₀ z f := by
  have transport {i j f g x w : M.Domain}
      (ij : Rd_entry_d i j T) (first : It_map_d G i s f) (last : It_map_d G j s g)
      (image : Rd_entry_d x w f) : ∃ x', Rd_entry_d x' w g := by
    obtain_dep ⟨h, middle⟩ := diagram.map_l Z ij
    have inside := diagram.order.bound i j ij
    obtain_dep ⟨c, Y, S, cRow, cModel⟩ := diagram.model_l Z inside.1
    obtain_dep ⟨e, V, W, eRow, eModel⟩ := diagram.model_l Z inside.2
    have fromI := diagram.elementary i s f c Y S d X R first cRow top cModel topModel
    have between := diagram.elementary i j h c Y S e V W middle cRow eRow cModel eModel
    have fromJ := diagram.elementary j s g e V W d X R last eRow top eModel topModel
    obtain_dep ⟨x', x'V, xx'⟩ := between.1.1.2.2 x (fromI.1.1.input_mem_of_pairMember image)
    obtain_dep ⟨w', _, x'w'⟩ := fromJ.1.1.2.2 x' x'V
    have same := fromI.1.1.1.2 x w' w
      (diagram.comp i j s h g f middle last first x x' w' xx' x'w') image
    exact ⟨x', same ▸ x'w'⟩
  obtain_dep ⟨i, hi, iTop, f, hf, y₀, yy⟩ := coverage d X R top topModel.1 y hy
  obtain_dep ⟨j, hj, jTop, g, hg, z₀, zz⟩ := coverage d X R top topModel.1 z hz
  rcases diagram.order.chain i j s iTop jTop with ij | ji
  · obtain_dep ⟨k, kB, ks, jk, kTop⟩ := cofinal j hj jTop
    obtain_dep ⟨h, hh⟩ := diagram.map_l Z kTop
    obtain_dep ⟨y₁, yy'⟩ := transport (diagram.order.trans i j k ij jk) hf hh yy
    obtain_dep ⟨z₁, zz'⟩ := transport jk hg hh zz
    exact ⟨k, h, y₁, z₁, kB, ks, kTop, hh, yy', zz'⟩
  · obtain_dep ⟨k, kB, ks, ik, kTop⟩ := cofinal i hi iTop
    obtain_dep ⟨h, hh⟩ := diagram.map_l Z kTop
    obtain_dep ⟨y₁, yy'⟩ := transport ik hf hh yy
    obtain_dep ⟨z₁, zz'⟩ := transport (diagram.order.trans j i k ji ik) hg hh zz
    exact ⟨k, h, y₁, z₁, kB, ks, kTop, hh, yy', zz'⟩

/-- 在同一原入腿上拆开完成行的两个有序对，并将末支撑的严格界拉回原阶段。 -/
theoremₛ js_least_witness_active_row_common_origin_l
    {ω a c₀ boundRank s B d X R r l κ H ν : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a boundRank v)
    (tree : It_tree_core_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4))
    (hs : M.mem s (v 0)) (limit : M.IsLimitOrdinal s)
    (cofinal : ∀ i, M.mem i s → Rd_entry_d i s (v 1) →
      ∃ j, M.mem j B ∧ M.mem j s ∧ Rd_entry_d i j (v 1) ∧ Rd_entry_d j s (v 1))
    (top : Rd_entry_d s d (v 2)) (topMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R) (topTrans : M.TransitiveSet X)
    (rX : M.mem r X) (row : Rd_triple_d r l κ H) (strict : M.mem ν l) :
    ∃ i f r₀ ν₀ l₀ κ₀ H₀, M.mem i B ∧ M.mem i s ∧ Rd_entry_d i s (v 1) ∧
      It_map_d (v 3) i s f ∧ Rd_entry_d r₀ r f ∧ Rd_entry_d ν₀ ν f ∧
      Rd_triple_d r₀ l₀ κ₀ H₀ ∧ Rd_entry_d l₀ l f ∧ Rd_entry_d κ₀ κ f ∧
      Rd_entry_d H₀ H f ∧ M.mem ν₀ l₀ := by
  obtain_dep ⟨tag, inner, outer⟩ := row
  have lX := (outer.mem_l M topTrans rX).1
  have νX := topTrans l lX ν strict
  obtain_dep ⟨i, f, r₀, ν₀, iB, hi, iTop, edge, rowImage, supportImage⟩ :=
    js_cover_limit_common_representatives_l Z tree.diagram (tree.limits s hs limit)
      top topMem.1 cofinal rX νX
  obtain_dep ⟨c, cRow⟩ := (tree.diagram.model_domain i).mp (tree.diagram.order.bound i s iTop).1
  obtain_dep ⟨Y, S, source, trans⟩ := side.literal i c cRow
  have map := tree.diagram.elementary i s f c Y S d X R edge cRow top source.1 topMem.1
  obtain_dep ⟨l₀, tag₀, _, _, outer₀, ll, tt⟩ :=
    map.kpair_preimage_l Z tree.omega trans topTrans source topMem rowImage outer
  obtain_dep ⟨κ₀, H₀, _, _, inner₀, kk, hh⟩ :=
    map.kpair_preimage_l Z tree.omega trans topTrans source topMem tt inner
  have strict₀ := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z tree.omega source topMem supportImage ll).mpr strict
  exact ⟨i, f, r₀, ν₀, l₀, κ₀, H₀, iB, hi, iTop, edge, rowImage, supportImage,
    ⟨tag₀, inner₀, outer₀⟩, ll, kk, hh, strict₀⟩

end OriginalLeg

section Successor

variable (CM : M.Models ZFC)

/-- 序列谓词、原使用索引和按完成行键控的支撑档案共同识别同腿原像。
    由此在末 Jensen 索引处施加实际短图，并保留短支撑在入腿下移动的证据。 -/
theoremₛ js_least_witness_active_top_actual_successor_of_archive_l
    {ω a c₀ boundRank s D k d c X R Y S K K' : M.Domain}
    {A r l κ H ν B η oldSelected support topSupport : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d (ZFC.models_zf_l CM) ω a boundRank v)
    (tree : It_pnice_d (ZFC.models_zf_l CM) ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 7))
    (succ : M.SuccessorOf (v 0) s) (limit : M.IsLimitOrdinal s)
    (top : Rd_entry_d s d (v 2)) (parentRow : Rd_entry_d k c (v 2))
    (topMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R) (parentMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c Y S)
    (owner : Ic_model_d (ZFC.models_zf_l CM) ω κ K X R) (parent : Ic_model_d (ZFC.models_zf_l CM) ω κ K' Y S)
    (predicate : Rd_entry_d s A (v 10)) (bound : M.MemberSubset A X)
    (owned : M.mem r A) (row : Rd_triple_d r l κ H) (strict : M.mem ν l)
    (cofinal : ∀ i, M.mem i s → Rd_entry_d i s (v 1) →
      ∃ j, M.mem j D ∧ M.mem j s ∧ Rd_entry_d i j (v 1) ∧ Rd_entry_d j s (v 1))
    (mark : ∀ i f x y, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A))
    (single : ∀ i C m, Rd_entry_d i C (v 10) → Js_cover_single_index_d C m)
    (oldIndexed : Steel_indexed_moves_d (ZFC.models_zf_l CM) ω (v 2) (v 4) (v 10) oldSelected)
    (indexRead : ∀ i f m, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d m l f →
      Steel_indexed_application_d ω (v 2) (v 4) (v 10) oldSelected i m)
    (choices : ∀ i, M.mem i D → ∃ j, Js_cover_indexed_active_choice_d (ZFC.models_zf_l CM) ω i j oldSelected support v)
    (supportFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) support) (targetShort : Rd_entry_d r ν topSupport)
    (supportRead : ∀ i f x y μ τ, M.mem i D → It_map_d (v 3) i s f →
      Rd_entry_d x y f → Rd_entry_d μ τ f →
      (Rd_entry_d x μ support ↔ Rd_entry_d y τ topSupport))
    (hBX : M.mem B X) (commonX : Vr_d X η B)
    (hBY : M.mem B Y) (commonY : Vr_d Y η B)
    (commonLimit : M.IsLimitOrdinal η) (hκB : M.mem κ B)
    (above : ∀ i ρ, Rd_entry_d i ρ (v 7) → M.mem ρ ν) :
    ∃ i f r₀ ν₀ F β U Q' G' E' L' b j p selected,
      M.mem i D ∧ M.mem i s ∧ It_map_d (v 3) i s f ∧
      Rd_entry_d i r₀ oldSelected ∧ Rd_entry_d i ν₀ (v 7) ∧
      Rd_entry_d r₀ r f ∧ Rd_entry_d ν₀ ν f ∧ ν₀ ≠ ν ∧
      M.mem F X ∧ Momega_support_cut_d ω ν H F ∧
      It_pnice_d (ZFC.models_zf_l CM) ω c₀ β U Q' G' E' L' ∧
      It_extension_d (v 0) s k (v 1) (v 2) (v 3) (v 4) β U Q' G' E' ∧
      It_limit_d U Q' G' s ∧ It_pred_d U k (v 0) ∧
      Rd_entry_d s d Q' ∧ Rd_entry_d k c Q' ∧ Rd_entry_d (v 0) b Q' ∧
      It_map_d G' k (v 0) j ∧ Rd_entry_d s p E' ∧ Rd_entry_d s ν L' ∧
      It_payload_d p κ ν F ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν F c b j ∧
      It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' s (v 0) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) selected ∧ Rd_entry_d s r selected ∧
      Steel_indexed_application_d ω Q' E' (v 10) selected s l := by
  obtain_dep ⟨i, f, r₀, ν₀, l₀, κ₀, H₀, iD, hi, _, incoming, rowImage, lengthImage,
    row₀, indexImage, _, _, _⟩ :=
    js_least_witness_active_row_common_origin_l (ZFC.models_zf_l CM) side tree.tree.toIt_tree_core_d
      succ.predecessor_mem limit cofinal top topMem owner.source.transitive (bound r owned) row strict
  have stageMark := (mark i f r₀ r iD incoming rowImage).mpr owned
  obtain_dep ⟨C, cPred, rC⟩ := stageMark
  obtain_dep ⟨_, C', r', p, κ', μ, F', H', _, readPred, picked, rC', tag,
    move, payload, _, _⟩ := indexRead i f l₀ iD incoming indexImage
  have samePred := side.predicates.2.1.2 i C' C readPred cPred
  subst C'
  have sameRow := single i C l₀ cPred r' r₀ κ' κ₀ H' H₀ rC' rC tag row₀
  subst r'
  obtain_dep ⟨_, choice⟩ := choices i iD
  obtain ⟨oldArchived, originalLength⟩ := choice.short_read C r₀ p κ' μ F' cPred rC picked move payload
  have expectedLength := (supportRead i f r₀ r ν₀ ν iD incoming rowImage lengthImage).mpr targetShort
  have sameLength := supportFunction.2 r₀ μ ν₀ oldArchived expectedLength
  have oldLength : Rd_entry_d i ν₀ (v 7) := sameLength ▸ originalLength
  have movedSupport : ν₀ ≠ ν := fun eq =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) ν (eq ▸ above i ν₀ oldLength)
  obtain_dep ⟨F, β, U, Q', G', E', L', b, j, p', selected, ownedF, cut, next, extension,
    coverage, pred, newTop, newParent, nextModel, edge, nextMove, nextLength,
    nextPayload, ultrapower, step, selector, pick, indexed⟩ :=
    js_least_witness_active_top_actual_successor_of_original_leg_l CM tree succ limit top parentRow
      topMem parentMem owner parent predicate owned row strict oldIndexed picked oldLength
      incoming rowImage lengthImage hBX commonX hBY commonY commonLimit hκB above
  exact ⟨i, f, r₀, ν₀, F, β, U, Q', G', E', L', b, j, p', selected,
    iD, hi, incoming, picked, oldLength, rowImage, lengthImage, movedSupport,
    ownedF, cut, next, extension, coverage, pred, newTop, newParent, nextModel,
    edge, nextMove, nextLength, nextPayload, ultrapower, step, selector, pick, indexed⟩

end Successor

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
