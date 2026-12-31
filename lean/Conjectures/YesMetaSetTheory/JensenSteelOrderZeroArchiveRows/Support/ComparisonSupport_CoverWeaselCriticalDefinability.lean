import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_CoverWeaselDefinability
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! # 共同目标中首个移动点的可定义性

Jensen–Steel 5.6 的后继基数等号分支。在左图的厚值域生成的壳中，
低于临界点的序数都在种子内，临界点本身被遗漏。若源在该点有可定义性，
则到同一目标的另一比较图也必须移动该点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 厚值域是原目标表的闭壳。它含有首个移动序数以下的整个参数段，
    从而直接给出一个见证该序数不可定义的厚种子。 -/
theoremₛ js_weasel_first_moved_omitted_l
    {ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C V
      T D F K D' K' κ κ' : M.Domain}
    (hω : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ) (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (targetSpec : ∀ B, M.mem B V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed B)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X e κ κ') :
    ∃ ran, M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran e ∧ M.mem ran V ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' ran ran ∧
      M.MemberSubset κ ran ∧ ¬ M.mem κ ran ∧ ¬ Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' V κ := by
  have fn := arrow.1.1
  obtain_dep ⟨ran, range, thick⟩ :=
    js_iteration_range_thick_l (kp_pair_l (ZF.modelsKP Z)) Z ordinalMap fn agrees strong continuous (fun a b aC _ ab => allowed a b aC ab)
  have ranV := (targetSpec ran).mpr thick
  have sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K X X := by
    refine ⟨fun _ h => h, fun _ h => h, ?_, fun _ includes _ => includes⟩
    rintro x ⟨_, _, _, p, _, _, _, _, px⟩
    exact sourceGraph.output_mem_of_pairMember px
  have seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e X ran := by
    intro y
    exact (range y).trans ⟨fun ⟨x, xy⟩ => ⟨x, fn.input_mem_of_pairMember xy, xy⟩,
      fun ⟨x, _, xy⟩ => ⟨x, xy⟩⟩
  obtain_dep ⟨H, imageHull, hull⟩ := js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow.1
    sourceGraph targetGraph tuples tableDomain rows seedImage sourceHull
  have equal := Z.1.eq_of_same_members H ran (fun y => (imageHull y).trans (seedImage y).symm)
  subst H
  have fixedInRange : M.MemberSubset κ ran := fun x hx => (range x).mpr ⟨x, critical.fixed x hx⟩
  have κκ' : M.mem κ κ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) critical.ordinal critical.ordinal_image with eq | lt | gt
    · exact (critical.moved eq).elim
    · exact lt
    · exact (critical.moved (arrow.1.2 κ κ' κ' critical.image (critical.fixed κ' gt))).elim
  have absent : ¬ M.mem κ ran := by
    intro h
    obtain_dep ⟨a, aκ⟩ := (range κ).mp h
    have below := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target arrow aκ critical.image).mpr κκ'
    have aEqκ := fn.1.2 a a κ (critical.fixed a below) aκ
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (aEqκ ▸ below)
  refine ⟨ran, range, ranV, hull, fixedInRange, absent, ?_⟩
  intro definable
  have union x : M.mem x ran ↔ M.mem x ran ∨ M.mem x κ :=
    ⟨Or.inl, fun h => h.elim id (fixedInRange x)⟩
  exact absent (definable.2 ran ranV ran ran union hull)

/-- 若比较的右图固定左图的首个移动点，就会把源端可定义性搬到
    左侧厚值域所见证的遗漏点。因此右图也须移动该点。 -/
theoremₛ js_cover_comparison_must_move_l
    {ω c d R S i e f X Y δ θ τ sourceAllowed targetAllowed C U V
      T D F K D' K' κ κ' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (targetSpec : ∀ B, M.mem B V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed B)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (refineRightSeed : ∀ B, M.mem B V →
      ∃ A B', M.mem A U ∧ M.MemberSubset B' B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f A B')
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e) (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' f)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X e κ κ') (definable : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U κ) :
    ¬ M.PairMember (kp_pair_l (ZF.modelsKP Z)) κ κ f := by
  intro fixed
  obtain_dep ⟨_, _, _, _, _, _, omitted⟩ := js_weasel_first_moved_omitted_l Z hω source target
    ordinalMap left agrees targetSpec strong continuous allowed sourceGraph targetGraph tuples tableDomain
    leftRows critical
  exact omitted (js_weasel_def_iteration_image_l Z hω tX source target right fixed sourceSeeds
    refineRightSeed sourceGraph targetGraph tuples tableDomain rightRows definable)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
