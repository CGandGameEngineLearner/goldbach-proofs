import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCommonLimitCollapseProduction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.ComparisonSupport_CoverLeastWitnessStrategyBranchAnchoring
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxLimitTableMerge

/-! # Claim 5.4：共同旧前缀与加极限点后的有序切口 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_limit_not_reverse_l (Z : M.Models ZF)
    {α T i j : M.Domain} (order : It_order_d α T) (ordinal : M.IsOrdinal i)
    (lt : M.mem i j) (reverse : Rd_entry_d j i T) : False := by
  rcases order.forward j i reverse with same | back
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) i (same ▸ lt)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) i (ordinal.transitive j back i lt)

private theoremₛ js_cover_limit_map_clear_l
    {ω a s i j f r : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a s v)
    (map : It_map_d (v 3) i j f) (ir : Rd_entry_d i r (v 1)) (rj : Rd_entry_d r j (v 1))
    (different : r ≠ i) (blocked : M.mem r a ∨ r = a ∨ M.mem r (v 9)) : False := by
  rcases blocked with root | root | drop
  · exact different (side.tree.map_root i j f r map (Or.inl root) ir rj).symm
  · exact different (side.tree.map_root i j f r map (Or.inr root) ir rj).symm
  · exact different (side.tree.map_drop i j f r map drop ir rj)

private theoremₛ js_cover_limit_prefix_branch_l
    {δ b : M.Domain} {old v : Fin 11 → M.Domain}
    (height : old 0 = δ) (cut : Js_cover_tree_restriction_d old v)
    (branch : It_branch_d δ (old 1) b) : It_branch_d δ (v 1) b := by
  refine ⟨branch.subset, ?_, ?_, branch.cofinal⟩
  · intro i j hi hj
    exact (branch.chain i j hi hj).imp
      (fun ij => ((cut.tables.order i j).mp ij).1)
      (fun ji => ((cut.tables.order j i).mp ji).1)
  · intro i j ij hj
    exact branch.down i j ((cut.tables.order i j).mpr ⟨ij, height.symm ▸ branch.subset j hj⟩) hj

/-- 旧前缀提供通往共同尾段的实际中间箭头。
    两侧原树的复合律给出同一对输入输出。 -/
private theoremₛ js_cover_limit_incoming_from_tail_l
    {ω a s t δ B c X R d Y S : M.Domain} {old v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = δ) (oldLower : Js_cover_tree_restriction_d old v)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (δv : M.mem δ (v 0)) (limit : M.IsLimitOrdinal δ)
    (inside : M.MemberSubset B δ)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j)
    (tailLegs : ∀ j, M.mem j B → ∃ h, It_map_d (v 3) j δ h ∧ It_map_d (w 3) j δ h)
    (lowerRow : Rd_entry_d δ c (v 2)) (upperRow : Rd_entry_d δ d (w 2))
    (lowerModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (upperModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    {i f : M.Domain} (hi : M.mem i δ) (hf : It_map_d (v 3) i δ f) :
    It_map_d (w 3) i δ f := by
  obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
  obtain_dep ⟨h, lowerLeg, upperLeg⟩ := tailLegs j hj
  have iTop := lower.tree.map_order i δ f hf
  have jTop := lower.tree.map_order j δ h lowerLeg
  have ijLower : Rd_entry_d i j (v 1) :=
    (lower.tree.order.chain i j δ iTop jTop).elim id
      (fun reverse => (js_cover_limit_not_reverse_l Z lower.tree.order (limit.1.mem hi) ij reverse).elim)
  obtain_dep ⟨k, lowerStep⟩ := lower.maps.available i j ijLower (by
    intro r ir rj different blocked
    exact js_cover_limit_map_clear_l Z lower hf ir
      (lower.tree.order.trans r j δ rj jTop) different blocked)
  have upperStep := ((oldUpper.tables.map i j k).mp
    ((oldLower.tables.map i j k).mpr ⟨height.symm ▸ inside j hj, lowerStep⟩)).2
  have ijUpper := upper.tree.map_order i j k upperStep
  have jUpper := upper.tree.map_order j δ h upperLeg
  have iUpper := upper.tree.order.trans i j δ ijUpper jUpper
  obtain_dep ⟨g, hg⟩ := upper.maps.available i δ iUpper (by
    intro r ir rTop different blocked
    rcases upper.tree.order.chain r j δ rTop jUpper with rj | jr
    · exact js_cover_limit_map_clear_l Z upper upperStep ir rj different blocked
    · by_cases equal : r = j
      · subst r
        exact js_cover_limit_map_clear_l Z upper upperStep ir
          (upper.tree.order.refl j (upper.tree.order.bound j δ jUpper).1) different blocked
      · exact js_cover_limit_map_clear_l Z upper upperLeg jr rTop equal blocked)
  have stage (l : M.Domain) (hl : M.mem l δ) :
      ∃ e A P, Rd_entry_d l e (v 2) ∧ Rd_entry_d l e (w 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e A P := by
    obtain_dep ⟨e, le⟩ := (lower.tree.model_domain l).mp
      (lower.tree.order.ordinal.transitive δ δv l hl)
    obtain_dep ⟨A, P, model, _⟩ := lower.literal l e le
    have leUpper := ((oldUpper.tables.model l e).mp
      ((oldLower.tables.model l e).mpr ⟨height.symm ▸ hl, le⟩)).2
    exact ⟨e, A, P, le, leUpper, model.1⟩
  obtain_dep ⟨e, A, P, loI, upI, modelI⟩ := stage i hi
  obtain_dep ⟨b, C, V, loJ, _, modelJ⟩ := stage j (inside j hj)
  have fTyped := (lower.maps.typed i δ f e A P c X R hf loI lowerRow modelI lowerModel).1.1
  have gTyped := (upper.maps.typed i δ g e A P d Y S hg upI upperRow modelI upperModel).1.1
  have kTyped := (lower.maps.typed i j k e A P b C V lowerStep loI loJ modelI modelJ).1.1
  have hTyped := (lower.maps.typed j δ h b C V c X R lowerLeg loJ lowerRow modelJ lowerModel).1.1
  have equal : f = g := by
    apply (fn0_of_function_l (ZF.modelsKP Z) fTyped).ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) gTyped)
    intro x hx
    obtain_dep ⟨z, hz, xz⟩ := kTyped.2.2 x hx
    obtain_dep ⟨y, _, zy⟩ := hTyped.2.2 z hz
    exact ⟨y, lower.maps.commute i j δ k h f lowerStep lowerLeg hf x z y xz zy,
      upper.maps.commute i j δ k h g upperStep upperLeg hg x z y xz zy⟩
  exact equal.symm ▸ hg

private theoremₛ js_cover_limit_diagonal_exists_l
    {ω a s δ : M.Domain} {v : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v) (hδ : M.mem δ (v 0)) :
    ∃ f, It_map_d (v 3) δ δ f :=
  row.maps.available δ δ (row.tree.order.refl δ hδ) (by
    intro r δr rδ different _
    rcases row.tree.order.forward r δ rδ with same | before
    · exact different same
    · exact js_cover_limit_not_reverse_l Z row.tree.order
        (row.tree.order.ordinal.mem (row.tree.order.bound r δ rδ).1) before δr)

private theoremₛ js_cover_limit_diagonal_fixed_l
    {ω a s δ c X R f : M.Domain} {v : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v)
    (coverage : It_limit_d (v 1) (v 2) (v 3) δ)
    (top : Rd_entry_d δ c (v 2)) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (map : It_map_d (v 3) δ δ f) :
    ∀ x, M.mem x X → Rd_entry_d x x f := by
  intro x hx
  have typed := (row.maps.typed δ δ f c X R c X R map top top model model).1.1
  obtain_dep ⟨y, _, xy⟩ := typed.2.2 x hx
  obtain_dep ⟨i, _, _, g, hg, z, zx⟩ := coverage c X R top model.1 x hx
  have iMem := (row.tree.order.bound i δ (row.tree.map_order i δ g hg)).1
  obtain_dep ⟨e, ie⟩ := (row.tree.model_domain i).mp iMem
  obtain_dep ⟨A, P, source, _⟩ := row.literal i e ie
  have incoming := (row.maps.typed i δ g e A P c X R hg ie top source.1 model).1.1
  have zy := row.maps.commute i δ δ g f g hg map hg z x y zx xy
  exact incoming.1.2 z y x zy zx ▸ xy

/-- 共同旧前缀和策略枝的两侧原共尾腿确定新极限处的树序、模型和完整映射列。 -/
private theoremₛ js_cover_common_limit_columns_from_prefix_l
    {ω a s t δ b : M.Domain} {old v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = δ) (oldLower : Js_cover_tree_restriction_d old v)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (δv : M.mem δ (v 0)) (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (lowerCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (v 3) j δ f)
    (upperCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ f)
    (lowerCoverage : It_limit_d (v 1) (v 2) (v 3) δ)
    (upperCoverage : It_limit_d (w 1) (w 2) (w 3) δ) :
    (∀ i, Rd_entry_d i δ (v 1) ↔ Rd_entry_d i δ (w 1)) ∧
    (∀ c, Rd_entry_d δ c (v 2) ↔ Rd_entry_d δ c (w 2)) ∧
    (∀ i f, It_map_d (v 3) i δ f ↔ It_map_d (w 3) i δ f) ∧
    (¬ M.mem δ (v 9)) ∧ ¬ M.mem δ (w 9) := by
  have branchV := js_cover_limit_prefix_branch_l height oldLower strategy
  have branchW := js_cover_limit_prefix_branch_l height oldUpper strategy
  obtain ⟨topV, readV⟩ := js_cover_strategy_branch_readback_of_copied_cofinal_legs_l Z
    (Urow := v) lower.tree limit branchV lowerCofinal
  obtain ⟨_, readW⟩ := js_cover_strategy_branch_readback_of_copied_cofinal_legs_l Z
    (Urow := w) upper.tree limit branchW upperCofinal
  let Gv := v 3
  let Gw := w 3
  obtainₛ B, readB := ⟪i ∈ b | (∃ f, It_map_d(Gv, i, δ, f)) ∧ (∃ g, It_map_d(Gw, i, δ, g))⟫
  have tail i (hi : M.mem i B) : M.mem i b := ((readB i).mp hi).1
  have inside i (hi : M.mem i B) : M.mem i δ := strategy.subset i (tail i hi)
  have lowerLegs i (hi : M.mem i B) : ∃ f, It_map_d (v 3) i δ f := ((readB i).mp hi).2.1
  have upperLegs i (hi : M.mem i B) : ∃ f, It_map_d (w 3) i δ f := ((readB i).mp hi).2.2
  have cofinal i (hi : M.mem i δ) : ∃ k, M.mem k B ∧ M.mem i k := by
    obtain_dep ⟨j, f, hj, ij, hf⟩ := lowerCofinal i hi
    have hjδ := strategy.subset j hj
    obtain_dep ⟨k, g, hk, jk, hg⟩ := upperCofinal j hjδ
    have jOrd := limit.1.mem hjδ
    have jkEdge : Rd_entry_d j k (v 1) :=
      (branchV.chain j k hj hk).elim id
        (fun reverse => (js_cover_limit_not_reverse_l Z lower.tree.order jOrd jk reverse).elim)
    obtain_dep ⟨h, hh⟩ := lower.maps.available k δ (topV k hk) (by
      intro r kr rTop different blocked
      have differentFromJ : r ≠ j := by
        intro same
        exact js_cover_limit_not_reverse_l Z lower.tree.order jOrd jk (same ▸ kr)
      exact js_cover_limit_map_clear_l Z lower hf
        (lower.tree.order.trans j k r jkEdge kr) rTop differentFromJ blocked)
    exact ⟨k, (readB k).mpr ⟨hk, ⟨h, hh⟩, ⟨g, hg⟩⟩,
      (limit.1.mem (strategy.subset k hk)).transitive j jk i ij⟩
  have oldModels i c (hi : M.mem i B) :
      Rd_entry_d i c (v 2) ↔ Rd_entry_d i c (w 2) :=
    ((oldLower.tables.model i c).trans (and_iff_right (height.symm ▸ inside i hi))).symm.trans
      ((oldUpper.tables.model i c).trans (and_iff_right (height.symm ▸ inside i hi)))
  have oldMaps i j f (_ : M.mem i B) (hj : M.mem j B) :
      It_map_d (v 3) i j f ↔ It_map_d (w 3) i j f :=
    ((oldLower.tables.map i j f).trans (and_iff_right (height.symm ▸ inside j hj))).symm.trans
      ((oldUpper.tables.map i j f).trans (and_iff_right (height.symm ▸ inside j hj)))
  obtain_dep ⟨c, lowerRow⟩ := (lower.tree.model_domain δ).mp δv
  obtain_dep ⟨d, upperRow⟩ := (upper.tree.model_domain δ).mp δw
  obtain_dep ⟨X, R, lowerModel, lowerTrans⟩ := lower.literal δ c lowerRow
  obtain_dep ⟨Y, S, upperModel, upperTrans⟩ := upper.literal δ d upperRow
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sameCode, models, tailMaps, _⟩ :=
    js_least_witness_common_limit_collapse_production_l Z lower upper δv δw limit branchV branchW tail
      (fun i hi => (cofinal i hi).imp fun _ hj => ⟨hj.1, Or.inr hj.2⟩)
      oldModels oldMaps lowerLegs upperLegs lowerRow upperRow lowerModel upperModel
      lowerTrans upperTrans lowerCoverage upperCoverage
  have shared i (hi : M.mem i B) : ∃ f, It_map_d (v 3) i δ f ∧ It_map_d (w 3) i δ f := by
    obtain_dep ⟨f, hf⟩ := lowerLegs i hi
    exact ⟨f, hf, (tailMaps i f hi).mp hf⟩
  have topOrder i : Rd_entry_d i δ (v 1) ↔ Rd_entry_d i δ (w 1) := by
    by_cases equal : i = δ
    · subst i
      exact ⟨fun _ => upper.tree.order.refl δ δw, fun _ => lower.tree.order.refl δ δv⟩
    · constructor
      · intro edge
        exact ((readW i).mp ((readV i).mpr
          ⟨(lower.tree.order.forward i δ edge).resolve_left equal, edge⟩)).2
      · intro edge
        exact ((readV i).mp ((readW i).mpr
          ⟨(upper.tree.order.forward i δ edge).resolve_left equal, edge⟩)).2
  have noDrop {q : Fin 11 → M.Domain} {h₀ : M.Domain}
      (row : Js_cover_tree_row_d Z ω a h₀ q) (hq : M.mem δ (q 0))
      {i f : M.Domain} (hi : M.mem i δ) (hf : It_map_d (q 3) i δ f) :
      ¬ M.mem δ (q 9) := by
    intro drop
    exact KP.mem_irrefl_d (ZF.modelsKP Z) i
      (row.tree.map_drop i δ f δ hf drop (row.tree.map_order i δ f hf)
        (row.tree.order.refl δ hq) ▸ hi)
  obtain_dep ⟨i₀, hi₀⟩ := limit.2.1
  obtain_dep ⟨j₀, hj₀, _⟩ := cofinal i₀ hi₀
  obtain_dep ⟨h₀, hl, hu⟩ := shared j₀ hj₀
  refine ⟨topOrder, models, ?_, noDrop lower δv (inside j₀ hj₀) hl,
    noDrop upper δw (inside j₀ hj₀) hu⟩
  intro i f
  by_cases equal : i = δ
  · subst i
    subst d
    obtain ⟨sameCarrier, sameRelation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) lowerModel.1 upperModel.1
    subst Y S
    obtain_dep ⟨g, hg⟩ := js_cover_limit_diagonal_exists_l Z lower δv
    obtain_dep ⟨h, hh⟩ := js_cover_limit_diagonal_exists_l Z upper δw
    have gTyped := (lower.maps.typed δ δ g c X R c X R hg lowerRow lowerRow
      lowerModel.1 lowerModel.1).1.1
    have hTyped := (upper.maps.typed δ δ h c X R c X R hh upperRow upperRow
      upperModel.1 upperModel.1).1.1
    have sameGraph : g = h := by
      apply (fn0_of_function_l (ZF.modelsKP Z) gTyped).ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) hTyped)
      intro x hx
      exact ⟨x, js_cover_limit_diagonal_fixed_l Z lower lowerCoverage lowerRow lowerModel.1 hg x hx,
        js_cover_limit_diagonal_fixed_l Z upper upperCoverage upperRow upperModel.1 hh x hx⟩
    subst h
    constructor
    · intro hf
      have same := js_phalanx_sparse_map_unique_l Z lower.tree.maps hg hf
      exact same ▸ hh
    · intro hf
      have same := js_phalanx_sparse_map_unique_l Z upper.tree.maps hh hf
      exact same ▸ hg
  · constructor
    · intro hf
      exact js_cover_limit_incoming_from_tail_l Z lower upper height oldLower oldUpper δv limit inside
        cofinal shared lowerRow upperRow lowerModel.1 upperModel.1
        ((lower.tree.order.forward i δ (lower.tree.map_order i δ f hf)).resolve_left equal) hf
    · intro hf
      exact js_cover_limit_incoming_from_tail_l Z upper lower height oldUpper oldLower δw limit inside
        cofinal (fun j hj => (shared j hj).imp fun _ h => ⟨h.2, h.1⟩)
        upperRow lowerRow upperModel.1 lowerModel.1
        ((upper.tree.order.forward i δ (upper.tree.map_order i δ f hf)).resolve_left equal) hf

/-- 把共同旧前缀延至极限点，再限制到上侧原树的最短见证截点。 -/
theoremₛ js_least_witness_nested_cut_of_common_limit_prefix_l
    {ω a s t δ b W κ : M.Domain} {old v w u : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = δ) (oldLower : Js_cover_tree_restriction_d old v)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (last : M.SuccessorOf (v 0) δ) (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (lowerCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (v 3) j δ f)
    (upperCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ f)
    (lowerCoverage : It_limit_d (v 1) (v 2) (v 3) δ)
    (upperCoverage : It_limit_d (w 1) (w 2) (w 3) δ)
    (applied : ∀ c, Rd_entry_d δ c (v 5) ↔ Rd_entry_d δ c (w 5))
    (degree : ∀ k, Rd_entry_d δ k (v 6) ↔ Rd_entry_d δ k (w 6))
    (predicate : ∀ A, Rd_entry_d δ A (v 10) ↔ Rd_entry_d δ A (w 10))
    (cut : Js_least_witness_cut_d Z ω a t W κ w u)
    (inside : M.MemberSubset (v 0) (u 0)) :
    Js_cover_tree_restriction_d v w ∧ Js_cover_tree_restriction_d v u := by
  obtain ⟨order, models, maps, lowerNoDrop, upperNoDrop⟩ :=
    js_cover_common_limit_columns_from_prefix_l Z lower upper height oldLower oldUpper
      last.predecessor_mem δw limit strategy lowerCofinal upperCofinal lowerCoverage upperCoverage
  have lowerNode (i : M.Domain) (hi : M.mem i (v 0)) : M.mem i (old 0) ∨ i = δ :=
    ((last i).mp hi).imp (fun before => height.symm ▸ before) (Z.1.eq_of_same_members i δ)
  have readNode (P : (Fin 11 → M.Domain) → M.Domain → Prop)
      (oldV : ∀ i, P old i ↔ M.mem i (old 0) ∧ P v i)
      (oldW : ∀ i, P old i ↔ M.mem i (old 0) ∧ P w i)
      (bound : ∀ i, P v i → M.mem i (v 0)) (top : P v δ ↔ P w δ) :
      ∀ i, P v i ↔ M.mem i (v 0) ∧ P w i := by
    intro i
    have agrees (hi : M.mem i (v 0)) : P v i ↔ P w i := by
      rcases lowerNode i hi with before | equal
      · exact ((oldV i).trans (and_iff_right before)).symm.trans
          ((oldW i).trans (and_iff_right before))
      · subst i
        exact top
    exact ⟨fun h => ⟨bound i h, (agrees (bound i h)).mp h⟩,
      fun ⟨hi, h⟩ => (agrees hi).mpr h⟩
  have succKey (i : M.Domain) :
      (∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) ↔
      (∃ j, M.mem j (old 0) ∧ M.SuccessorOf j i) := by
    constructor
    · rintro ⟨j, hj, step⟩
      rcases lowerNode j hj with before | equal
      · exact ⟨j, before, step⟩
      · subst j
        exact (it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit).elim
    · rintro ⟨j, hj, step⟩
      exact ⟨j, (last j).mpr (Or.inl (height ▸ hj)), step⟩
  have readSuccessor (P : (Fin 11 → M.Domain) → Prop) (i : M.Domain)
      (oldV : P old ↔ (∃ j, M.mem j (old 0) ∧ M.SuccessorOf j i) ∧ P v)
      (oldW : P old ↔ (∃ j, M.mem j (old 0) ∧ M.SuccessorOf j i) ∧ P w)
      (bound : P v → ∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) :
      P v ↔ (∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) ∧ P w := by
    constructor
    · intro h
      have valid := bound h
      exact ⟨valid, (oldW.mp (oldV.mpr ⟨(succKey i).mp valid, h⟩)).2⟩
    · rintro ⟨valid, h⟩
      exact (oldV.mp (oldW.mpr ⟨(succKey i).mp valid, h⟩)).2
  have restriction : Js_cover_tree_restriction_d v w := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j
      exact (readNode (fun q n => Rd_entry_d i n (q 1))
        (fun n => (oldLower.tables.order i n).trans and_comm)
        (fun n => (oldUpper.tables.order i n).trans and_comm)
        (fun n row => (lower.tree.order.bound i n row).2) (order i) j).trans and_comm
    · intro i c
      exact readNode (fun q n => Rd_entry_d n c (q 2))
        (fun n => oldLower.tables.model n c) (fun n => oldUpper.tables.model n c)
        (fun n row => (lower.tree.model_domain n).mpr ⟨c, row⟩) (models c) i
    · intro i j f
      exact readNode (fun q n => It_map_d (q 3) i n f)
        (fun n => oldLower.tables.map i n f) (fun n => oldUpper.tables.map i n f)
        (fun n row => (lower.tree.order.bound i n (lower.tree.map_order i n f row)).2) (maps i f) j
    · intro i p
      exact readSuccessor (fun q => Rd_entry_d i p (q 4)) i
        (oldLower.tables.move i p) (oldUpper.tables.move i p)
        (fun row => ((lower.tree.move_domain i).mp ⟨p, row⟩).2)
    · intro i c
      exact readNode (fun q n => Rd_entry_d n c (q 5))
        (fun n => oldLower.tables.applied n c) (fun n => oldUpper.tables.applied n c)
        (fun n row => (lower.tree.applied_bound n c row).1) (applied c) i
    · intro i k
      exact readNode (fun q n => Rd_entry_d n k (q 6))
        (fun n => oldLower.tables.degree n k) (fun n => oldUpper.tables.degree n k)
        (fun n row => (lower.tree.degree_domain n).mpr ⟨k, row⟩) (degree k) i
    · intro i n
      exact readSuccessor (fun q => Rd_entry_d i n (q 7)) i
        (oldLower.tables.nu i n) (oldUpper.tables.nu i n)
        (fun row => (lower.tree.nu_domain i).mp ⟨n, row⟩)
    · intro i l
      exact readSuccessor (fun q => Rd_entry_d i l (q 8)) i
        (oldLower.tables.lambda i l) (oldUpper.tables.lambda i l)
        (fun row => (lower.tree.lambda_domain i).mp ⟨l, row⟩)
    · intro i
      exact (readNode (fun q n => M.mem n (q 9))
        (fun n => (oldLower.tables.drop n).trans and_comm)
        (fun n => (oldUpper.tables.drop n).trans and_comm)
        (fun n h => (lower.tree.drop_bound n h).1) (iff_of_false lowerNoDrop upperNoDrop) i).trans and_comm
    · intro i A
      exact readNode (fun q n => Rd_entry_d n A (q 10))
        (fun n => oldLower.predicates n A) (fun n => oldUpper.predicates n A)
        (fun n row => (lower.predicates.2.2 n).mpr ⟨A, row⟩) (predicate A) i
  exact ⟨restriction, Js_cover_tree_restriction_d.of_ordered_cuts_l restriction cut.restriction inside⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
