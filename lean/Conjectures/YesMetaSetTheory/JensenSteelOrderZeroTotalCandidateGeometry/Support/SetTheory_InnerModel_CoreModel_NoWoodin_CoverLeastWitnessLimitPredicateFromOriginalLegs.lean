import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCommonLimitCutsFromPrefix
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxCoverLimitLayer

/-! # Claim 5.4 的共同极限顶谓词 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 把原极限覆盖的代表沿原过渡箭头移到指定尾段。 -/
private theoremₛ js_cover_limit_predicate_tail_rep_l
    {ω a s δ B c X R : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a s v) (hδ : M.mem δ (v 0))
    (limit : M.IsLimitOrdinal δ)
    (inside : M.MemberSubset B δ)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j)
    (legs : ∀ i, M.mem i B → ∃ f, It_map_d (v 3) i δ f)
    (top : Rd_entry_d δ c (v 2)) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (cover : It_limit_d (v 1) (v 2) (v 3) δ) :
    ∀ y, M.mem y X → ∃ j f x, M.mem j B ∧ It_map_d (v 3) j δ f ∧ Rd_entry_d x y f := by
  intro y hy
  obtain_dep ⟨i, hi, iTop, f, hf, x, xy⟩ := cover c X R top model.1.1 y hy
  obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
  obtain_dep ⟨g, hg⟩ := legs j hj
  have jTop := side.tree.map_order j δ g hg
  have edge : Rd_entry_d i j (v 1) := by
    rcases side.tree.order.chain i j δ iTop jTop with forward | reverse
    · exact forward
    · rcases side.tree.order.forward j i reverse with eq | ji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ ij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem hi).transitive j ji i ij)).elim
  obtain_dep ⟨k, hk⟩ := side.maps.available i j edge (by
    intro r ir rj different blocked
    have rTop := side.tree.order.trans r j δ rj jTop
    rcases blocked with root | root | drop
    · exact different (side.tree.map_root i δ f r hf (Or.inl root) ir rTop).symm
    · exact different (side.tree.map_root i δ f r hf (Or.inr root) ir rTop).symm
    · exact different (side.tree.map_drop i δ f r hf drop ir rTop))
  have stage (l : M.Domain) (hl : M.mem l δ) :
      ∃ d Y S, Rd_entry_d l d (v 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S := by
    obtain_dep ⟨d, ld⟩ := (side.tree.model_domain l).mp
      (side.tree.order.ordinal.transitive δ hδ l hl)
    obtain_dep ⟨Y, S, stageModel, _⟩ := side.literal l d ld
    exact ⟨d, Y, S, ld, stageModel.1⟩
  obtain_dep ⟨d, Y, S, idRow, source⟩ := stage i hi
  obtain_dep ⟨e, W, V, je, middle⟩ := stage j (inside j hj)
  have first := (side.maps.typed i δ f d Y S c X R hf idRow top source model.1).1.1
  have step := (side.maps.typed i j k d Y S e W V hk idRow je source middle).1.1
  have last := (side.maps.typed j δ g e W V c X R hg je top middle model.1).1.1
  obtain_dep ⟨z, hz, xz⟩ := step.2.2 x (first.input_mem_of_pairMember xy)
  obtain_dep ⟨y', _, zy⟩ := last.2.2 z hz
  have equal := first.1.2 x y' y (side.maps.commute i j δ k g f hk hg hf x z y' xz zy) xy
  exact ⟨j, g, z, hj, hg, equal ▸ zy⟩

/-- 共同旧前缀和两侧原覆盖确定同一标签商的坍塌和原入腿。
    尾段上的每个极限代表从旧谓词行读出同一个值。两侧谓词各自包含于
    其实际顶载体，因此逐点回读给出两个顶谓词集合相等。 -/
theoremₛ js_cover_limit_predicate_eq_of_original_legs_l
    {ω a s t δ b B c X R d Y S A A' : M.Domain} {old v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = δ) (oldLower : Js_cover_tree_restriction_d old v)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (δv : M.mem δ (v 0)) (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (tail : M.MemberSubset B b)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j)
    (lowerLegs : ∀ i, M.mem i B → ∃ f, It_map_d (v 3) i δ f)
    (upperLegs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f)
    (lowerTop : Rd_entry_d δ c (v 2)) (upperTop : Rd_entry_d δ d (w 2))
    (lowerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (lowerTrans : M.TransitiveSet X) (upperTrans : M.TransitiveSet Y)
    (lowerCoverage : It_limit_d (v 1) (v 2) (v 3) δ)
    (upperCoverage : It_limit_d (w 1) (w 2) (w 3) δ)
    (lowerBound : M.MemberSubset A X) (upperBound : M.MemberSubset A' Y)
    (lowerMark : ∀ i f x y, M.mem i B → It_map_d (v 3) i δ f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A))
    (upperMark : ∀ i f x y, M.mem i B → It_map_d (w 3) i δ f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (w 10) i x ↔ M.mem y A')) :
    A = A' := by
  have inside : M.MemberSubset B δ := fun i hi => strategy.subset i (tail i hi)
  have branchOf {q : Fin 11 → M.Domain} (cut : Js_cover_tree_restriction_d old q) :
      It_branch_d δ (q 1) b := by
    refine ⟨strategy.subset, ?_, ?_, strategy.cofinal⟩
    · intro i j hi hj
      exact (strategy.chain i j hi hj).imp
        (fun ij => ((cut.tables.order i j).mp ij).1)
        (fun ji => ((cut.tables.order j i).mp ji).1)
    · intro i j ij hj
      exact strategy.down i j
        ((cut.tables.order i j).mpr ⟨ij, height.symm ▸ strategy.subset j hj⟩) hj
  have oldModels i e (hi : M.mem i B) : Rd_entry_d i e (v 2) ↔ Rd_entry_d i e (w 2) := by
    have bound : M.mem i (old 0) := height.symm ▸ inside i hi
    exact ((oldLower.tables.model i e).trans (and_iff_right bound)).symm.trans
      ((oldUpper.tables.model i e).trans (and_iff_right bound))
  have oldMaps i j f (_ : M.mem i B) (hj : M.mem j B) :
      It_map_d (v 3) i j f ↔ It_map_d (w 3) i j f := by
    have bound : M.mem j (old 0) := height.symm ▸ inside j hj
    exact ((oldLower.tables.map i j f).trans (and_iff_right bound)).symm.trans
      ((oldUpper.tables.map i j f).trans (and_iff_right bound))
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, lowerCollapse, upperCollapse, _, _, _, sameLegs, _⟩ :=
    js_least_witness_common_limit_collapse_production_l Z lower upper δv δw limit
      (branchOf oldLower) (branchOf oldUpper) tail
      (fun i hi => (cofinal i hi).imp fun _ hj => ⟨hj.1, Or.inr hj.2⟩)
      oldModels oldMaps lowerLegs upperLegs lowerTop upperTop lowerModel upperModel
      lowerTrans upperTrans lowerCoverage upperCoverage
  have sameCarrier : X = Y := lowerCollapse.unique_l Z upperCollapse
  have oldMark {q : Fin 11 → M.Domain} (cut : Js_cover_tree_restriction_d old q)
      (i x : M.Domain) (hi : M.mem i B) :
      Js_cover_stage_mark_d (q 10) i x ↔ Js_cover_stage_mark_d (old 10) i x := by
    constructor
    · rintro ⟨C, row, hx⟩
      exact ⟨C, (cut.predicates i C).mpr ⟨height.symm ▸ inside i hi, row⟩, hx⟩
    · rintro ⟨C, row, hx⟩
      exact ⟨C, ((cut.predicates i C).mp row).2, hx⟩
  have read (y : M.Domain) (hy : M.mem y X) : M.mem y A ↔ M.mem y A' := by
    obtain_dep ⟨i, f, x, hi, hf, xy⟩ :=
      js_cover_limit_predicate_tail_rep_l Z lower δv limit inside cofinal lowerLegs
        lowerTop lowerModel lowerCoverage y hy
    have hg := (sameLegs i f hi).mp hf
    exact (lowerMark i f x y hi hf xy).symm.trans
      ((oldMark oldLower i x hi).trans
        ((oldMark oldUpper i x hi).symm.trans (upperMark i f x y hi hg xy)))
  apply Z.1.eq_of_same_members A A'
  intro y
  exact ⟨fun hy => (read y (lowerBound y hy)).mp hy,
    fun hy => (read y (sameCarrier.symm ▸ upperBound y hy)).mpr hy⟩

/-- 实际谓词行的函数性把同一个极限谓词集合送入共同极限的有序截点。
    度数与施加初段沿各自的读取式进入截点。 -/
theoremₛ js_least_witness_nested_cut_of_original_limit_predicates_l
    {ω a s t δ b B c X R d Y S A A' W κ : M.Domain} {old v w u : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = δ) (oldLower : Js_cover_tree_restriction_d old v)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (last : M.SuccessorOf (v 0) δ) (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (tail : M.MemberSubset B b)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j)
    (lowerLegs : ∀ i, M.mem i B → ∃ f, It_map_d (v 3) i δ f)
    (upperLegs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f)
    (lowerTop : Rd_entry_d δ c (v 2)) (upperTop : Rd_entry_d δ d (w 2))
    (lowerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (lowerTrans : M.TransitiveSet X) (upperTrans : M.TransitiveSet Y)
    (lowerCoverage : It_limit_d (v 1) (v 2) (v 3) δ)
    (upperCoverage : It_limit_d (w 1) (w 2) (w 3) δ)
    (lowerPredicate : Rd_entry_d δ A (v 10)) (upperPredicate : Rd_entry_d δ A' (w 10))
    (lowerBound : M.MemberSubset A X) (upperBound : M.MemberSubset A' Y)
    (lowerMark : ∀ i f x y, M.mem i B → It_map_d (v 3) i δ f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A))
    (upperMark : ∀ i f x y, M.mem i B → It_map_d (w 3) i δ f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (w 10) i x ↔ M.mem y A'))
    (applied : ∀ e, Rd_entry_d δ e (v 5) ↔ Rd_entry_d δ e (w 5))
    (degree : ∀ k, Rd_entry_d δ k (v 6) ↔ Rd_entry_d δ k (w 6))
    (cut : Js_least_witness_cut_d Z ω a t W κ w u)
    (inside : M.MemberSubset (v 0) (u 0)) :
    A = A' ∧ Js_cover_tree_restriction_d v w ∧ Js_cover_tree_restriction_d v u := by
  have same := js_cover_limit_predicate_eq_of_original_legs_l Z lower upper height oldLower oldUpper
    last.predecessor_mem δw limit strategy tail cofinal lowerLegs upperLegs lowerTop upperTop
    lowerModel upperModel lowerTrans upperTrans lowerCoverage upperCoverage lowerBound upperBound
    lowerMark upperMark
  have upperAt : Rd_entry_d δ A (w 10) := same.symm ▸ upperPredicate
  have predicates (C : M.Domain) : Rd_entry_d δ C (v 10) ↔ Rd_entry_d δ C (w 10) :=
    ⟨fun entry => lower.predicates.2.1.2 δ A C lowerPredicate entry ▸ upperAt,
      fun entry => upper.predicates.2.1.2 δ A C upperAt entry ▸ lowerPredicate⟩
  have cofinalLegs (q : Fin 11 → M.Domain)
      (legs : ∀ j, M.mem j B → ∃ f, It_map_d (q 3) j δ f) :
      ∀ i, M.mem i δ → ∃ j f, M.mem j b ∧ M.mem i j ∧ It_map_d (q 3) j δ f := by
    intro i hi
    obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
    obtain_dep ⟨f, hf⟩ := legs j hj
    exact ⟨j, f, tail j hj, ij, hf⟩
  exact ⟨same, js_least_witness_nested_cut_of_common_limit_prefix_l Z lower upper height oldLower oldUpper
    last δw limit strategy (cofinalLegs v lowerLegs) (cofinalLegs w upperLegs)
    lowerCoverage upperCoverage applied degree predicates cut inside⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
