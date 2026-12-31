import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCommonLimitCutsFromPrefix
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveActualMerge

/-! # Claim 5.4：由原最短前缀并生产共同极限的覆盖 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_cover_original_limit_mark_d / js_cover_original_limit_mark_m
    (F P y) in M :=
  ⟪∃ i f x, Rd_entry_d(i, f, P) ∧ Rd_entry_d(x, y, f) ∧ Js_cover_stage_mark_d(F, i, x)⟫

private theoremₛ js_cover_original_prefix_branch_l
    {δ b : M.Domain} {old side : Fin 11 → M.Domain}
    (height : old 0 = δ) (cut : Js_cover_tree_restriction_d old side)
    (branch : It_branch_d δ (old 1) b) : It_branch_d δ (side 1) b := by
  refine ⟨branch.subset, ?_, ?_, branch.cofinal⟩
  · intro i j hi hj
    exact (branch.chain i j hi hj).imp
      (fun ij => ((cut.tables.order i j).mp ij).1)
      (fun ji => ((cut.tables.order j i).mp ji).1)
  · intro i j ij hj
    exact branch.down i j ((cut.tables.order i j).mpr ⟨ij, height.symm ▸ branch.subset j hj⟩) hj

/-- 上侧的共尾原入腿锚定同一策略枝。原前缀的树序和下降表保证清洁尾段
    的每个指标都有进入上侧原极限的实际入腿。 -/
private theoremₛ js_cover_original_prefix_upper_legs_l
    {ω a δ t b B : M.Domain} {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = δ) (oldUpper : Js_cover_tree_restriction_d old w)
    (δw : M.mem δ (w 0)) (root : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (readB : ∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i)
    (cofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ f) :
    ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f := by
  have branch := js_cover_original_prefix_branch_l height oldUpper strategy
  obtain ⟨top, terminal⟩ := js_cover_strategy_branch_readback_of_copied_cofinal_legs_l Z
    (Urow := w) upper.tree limit branch cofinal
  have noTopDrop : ¬ M.mem δ (w 9) := by
    intro drop
    obtain_dep ⟨i, hi⟩ := limit.2.1
    obtain_dep ⟨j, f, hj, _, hf⟩ := cofinal i hi
    have equal := upper.tree.map_drop j δ f δ hf drop (top j hj) (upper.tree.order.refl δ δw)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) j (equal ▸ strategy.subset j hj)
  intro i hi
  have clean := (readB i).mp hi
  apply upper.maps.available i δ (top i clean.1)
  intro r ir rTop different blocked
  rcases upper.tree.order.forward r δ rTop with eq | before
  · subst r
    rcases blocked with belowRoot | atRoot | drop
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (limit.1.transitive a root δ belowRoot)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (atRoot ▸ root)
    · exact noTopDrop drop
  · have bound : M.mem r (old 0) := height.symm ▸ before
    exact clean.2 r ((terminal r).mpr ⟨before, rTop⟩)
      ((oldUpper.tables.order i r).mpr ⟨ir, bound⟩) different
      (blocked.imp_right fun h => h.imp_right fun drop =>
        (oldUpper.tables.drop r).mpr ⟨drop, bound⟩)

/-- 下侧极限的原规范商和坍塌给出每个载体元素的尾段代表。合并保留该
    入腿的实际图，并以它生产极限满性与新谓词行的回读公式。 -/
private theoremₛ js_cover_original_prefix_limit_merge_l
    {ω a δ F b Δ k : M.Domain} {old : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F δ old) (family : Js_cover_prefix_family_d Z ω a δ F)
    (limit : M.IsLimitOrdinal δ) (strategy : It_branch_d δ (old 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (old 9))
    (wellFounded : ∀ B J U p H R q C V,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (old 1)) →
      It_system_d B J (old 2) (old 3) U p H R → Di_limit_d U p H R q C V →
      Di_classes_d U H q → Wf_rel_d C V) :
    ∃ (v : Fin 11 → M.Domain) (B d X R P A : M.Domain),
      Js_cover_tree_row_d Z ω a (v 0) v ∧ Js_cover_tree_restriction_d old v ∧
      M.SuccessorOf (v 0) δ ∧
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i) ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j) ∧
      Rd_entry_d δ d (v 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R ∧ M.TransitiveSet X ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d (v 3) i δ f) ∧
      (∀ i, M.mem i B → ∃ f, Rd_entry_d i f P) ∧
      (∀ y, M.mem y X → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f) ∧
      It_limit_d (v 1) (v 2) (v 3) δ ∧
      Rd_entry_d δ A (v 10) ∧
      (∀ y, M.mem y A ↔ M.mem y X ∧
        ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f ∧ Js_cover_stage_mark_d (old 10) i x) ∧
      (∀ c, ¬ Rd_entry_d δ c (v 5)) ∧
      Rd_entry_d δ k (v 6) := by
  have certified := un.certify_l Z family
  have tree := certified.tree
  have predicates := certified.predicates
  rw [un.length] at tree predicates
  obtain_dep ⟨B, _, _, _, _, _, _, _, _, d, X, R, _, _, P, readB, _, system,
      quotient, _, collapse, target, cone, _, values, readP⟩ :=
    js_phalanx_construct_limit_l Z tree certified.maps limit strategy
      finite readDrop certified.literal wellFounded
  obtain_dep ⟨B', _, readB', _, _, cofinal', _⟩ :=
    js_phalanx_clean_branch_l Z tree certified.maps limit strategy finite readDrop
  have same : B' = B := Z.1.eq_of_same_members B' B
    (fun i => (readB' i).trans (readB i).symm)
  have cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j := same ▸ cofinal'
  have representatives (y : M.Domain) (hy : M.mem y X) :
      ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f := by
    obtain_dep ⟨c, hc, cy⟩ := collapse.onto y hy
    obtain_dep ⟨u, uc⟩ := (quotient.range c).mp hc
    have hu := (quotient.projection.bound_l uc).1
    obtain_dep ⟨i, x, hi, tag, _⟩ := (system.tags.nodes u).mp hu
    obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
    have uy := (values u y).mpr ⟨hu, c, uc, cy⟩
    exact ⟨i, f, x, hf, (((readP i f).mp hf).2.2 x y).mpr ⟨u, tag, uy⟩⟩
  obtain_dep ⟨β, T', Q', G', degrees, _, next, merged, maps, _, readT, readQ,
      finish, readDegree, _, keys⟩ :=
    js_phalanx_merge_limit_with_keys_l Z (k := k) tree certified.maps limit strategy readB cone
  have oldMaps (i j f : M.Domain) (hj : M.mem j δ) :
      It_map_d G' i j f ↔ It_map_d (old 3) i j f := by
    refine (finish i j f).trans ⟨?_, Or.inl⟩
    rintro (entry | ⟨eq, _⟩)
    · exact entry
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hj)).elim
  have legs (i f : M.Domain) :
      Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G' i δ f := by
    constructor
    · intro hf
      exact ⟨(cone.domain i).mpr ⟨f, hf⟩, (finish i δ f).mpr (Or.inr ⟨rfl, Or.inr hf⟩)⟩
    · rintro ⟨hi, hf⟩
      rcases (finish i δ f).mp hf with oldEntry | ⟨_, diag | entry⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound i δ (tree.map_order i δ f oldEntry)).2).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (diag.1 ▸ strategy.subset i ((readB i).mp hi).1)).elim
      · exact entry
  let F₀ := old 10
  obtainₛ A, marks := ⟪y ∈ X | Js_cover_original_limit_mark_d(F₀, P, y)⟫
  obtain_dep ⟨F', predicates', readPredicates⟩ := Structure.IsSequenceOfLength.exists_append
    (value := A) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) predicates merged.order.ordinal next
  have top := (readQ δ d).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain_dep ⟨v, rowEq, row, oldLower, _, topRow⟩ :=
    js_cover_actual_merge_row_l Z un family merged maps keys predicates'
      readT readQ oldMaps readPredicates readDegree top target collapse.transitive
  let v' : Fin 11 → M.Domain := fun i =>
    [β, T', Q', G', old 4, old 5, degrees, old 7, old 8, old 9, F'].get i
  change v = v' at rowEq
  subst v
  have cover : It_limit_d (v' 1) (v' 2) (v' 3) δ := by
    intro c Y S hc tag y hy
    have code := row.tree.models.2 δ c d hc topRow
    have tag' : KPair_d M d Y S := code ▸ tag
    have carrier := (kpair_injective_l M tag' target.1.1).1
    obtain_dep ⟨i, f, x, hf, xy⟩ := representatives y (carrier ▸ hy)
    obtain ⟨hi, map⟩ := (legs i f).mp hf
    exact ⟨i, strategy.subset i ((readB i).mp hi).1, row.tree.map_order i δ f map, f, map, x, xy⟩
  refine ⟨v', B, d, X, R, P, A, row, oldLower, next, readB, cofinal, topRow, target,
    collapse.transitive, legs, (fun i hi => (cone.domain i).mp hi), representatives, cover,
    ?_, ?_, ?_, ?_⟩
  · exact (readPredicates δ A).mpr (Or.inr ⟨rfl, rfl⟩)
  · exact marks
  · intro c entry
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.applied_bound δ c entry).1
  · exact (readDegree δ k).mpr (Or.inr ⟨rfl, rfl⟩)

/-- 同一批尾段代表经过两侧原入腿读回同一顶谓词。下侧覆盖由最短前缀并的
    原商和坍塌生产，直接供共同比较和原有序截点定理使用。 -/
theoremₛ js_least_witness_nested_cut_of_original_prefix_coverage_l
    {ω a δ t F b Δ W₀ W κ d Y S A' : M.Domain}
    {original old w u : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a δ F W₀ original)
    (un : Js_cover_prefix_union_d F δ old)
    (upper : Js_cover_tree_row_d Z ω a t w)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (old 9))
    (wellFounded : ∀ B J U p H R q C V,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (old 1)) →
      It_system_d B J (old 2) (old 3) U p H R → Di_limit_d U p H R q C V →
      Di_classes_d U H q → Wf_rel_d C V)
    (upperCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ f)
    (upperCoverage : It_limit_d (w 1) (w 2) (w 3) δ)
    (upperRow : Rd_entry_d δ d (w 2)) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (upperTrans : M.TransitiveSet Y)
    (upperPredicate : Rd_entry_d δ A' (w 10))
    (upperBound : M.MemberSubset A' Y)
    (upperMark : ∀ i f x y,
      Js_phalanx_limit_index_d a b (old 1) (old 9) i →
      It_map_d (w 3) i δ f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (w 10) i x ↔ M.mem y A'))
    (upperAppliedOrigin : ∀ c, Rd_entry_d δ c (w 5) →
      ∃ i p critical length extender, M.SuccessorOf δ i ∧
        Rd_entry_d i p (w 4) ∧ It_payload_d p critical length extender)
    (cut : Js_least_witness_cut_d Z ω a t W κ w u) :
    ∃ (v : Fin 11 → M.Domain) (B A : M.Domain),
      Js_cover_tree_row_d Z ω a (v 0) v ∧ Js_cover_tree_restriction_d old v ∧
      M.SuccessorOf (v 0) δ ∧
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i) ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j) ∧
      (∀ y, M.mem y Y → ∃ i f x, M.mem i B ∧
        It_map_d (v 3) i δ f ∧ It_map_d (w 3) i δ f ∧ Rd_entry_d x y f) ∧
      Rd_entry_d δ A (v 10) ∧ A = A' ∧
      (M.MemberSubset (v 0) (u 0) →
        Js_cover_tree_restriction_d v w ∧ Js_cover_tree_restriction_d v u) := by
  obtain_dep ⟨k, degreeUpper⟩ := (upper.tree.degree_domain δ).mp δw
  have family := source.to_cover_prefix_family_l Z
  obtain_dep ⟨v, B, c, X, R, P, A, lower, oldLower, last, readB, cofinal, lowerRow,
      lowerModel, lowerTrans, legs, domainP, representatives, lowerCoverage, lowerPredicate,
      marks, noLowerApplied, degreeLower⟩ :=
    js_cover_original_prefix_limit_merge_l Z (k := k) un family limit strategy finite readDrop wellFounded
  have tail : M.MemberSubset B b := fun i hi => ((readB i).mp hi).1
  have bound (i : M.Domain) (hi : M.mem i B) : M.mem i (old 0) :=
    un.length.symm ▸ strategy.subset i (tail i hi)
  have lowerLegs (i : M.Domain) (hi : M.mem i B) : ∃ f, It_map_d (v 3) i δ f := by
    obtain_dep ⟨f, hf⟩ := domainP i hi
    exact ⟨f, ((legs i f).mp hf).2⟩
  have strategyCofinal (i : M.Domain) (hi : M.mem i δ) :
      ∃ j g, M.mem j b ∧ M.mem i j ∧ It_map_d (v 3) j δ g := by
    obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
    obtain_dep ⟨g, hg⟩ := lowerLegs j hj
    exact ⟨j, g, tail j hj, ij, hg⟩
  have branchLower := js_cover_original_prefix_branch_l un.length oldLower strategy
  obtain_dep ⟨topLower, terminalLower⟩ := js_cover_strategy_branch_readback_of_copied_cofinal_legs_l Z
    (Urow := v) lower.tree limit branchLower strategyCofinal
  have noLowerDrop : ¬ M.mem δ (v 9) := by
    intro drop
    obtain_dep ⟨i, hi⟩ := limit.2.1
    obtain_dep ⟨j, f, hj, _, hf⟩ := strategyCofinal i hi
    have equal := lower.tree.map_drop j δ f δ hf drop (topLower j hj)
      (lower.tree.order.refl δ last.predecessor_mem)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) j (equal ▸ strategy.subset j hj)
  have upperLegs := js_cover_original_prefix_upper_legs_l Z upper un.length oldUpper δw
    family.root limit strategy readB upperCofinal
  have branchUpper := js_cover_original_prefix_branch_l un.length oldUpper strategy
  have oldModels (i e : M.Domain) (hi : M.mem i B) :
      Rd_entry_d i e (v 2) ↔ Rd_entry_d i e (w 2) :=
    ((oldLower.tables.model i e).trans (and_iff_right (bound i hi))).symm.trans
      ((oldUpper.tables.model i e).trans (and_iff_right (bound i hi)))
  have oldMaps (i j f : M.Domain) (_ : M.mem i B) (hj : M.mem j B) :
      It_map_d (v 3) i j f ↔ It_map_d (w 3) i j f :=
    ((oldLower.tables.map i j f).trans (and_iff_right (bound j hj))).symm.trans
      ((oldUpper.tables.map i j f).trans (and_iff_right (bound j hj)))
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, lowerCollapse,
      upperCollapse, _, _, _, sameLegs, _⟩ :=
    js_least_witness_common_limit_collapse_production_l Z lower upper last.predecessor_mem δw
      limit branchLower branchUpper tail
      (fun i hi => (cofinal i hi).imp fun _ hj => ⟨hj.1, Or.inr hj.2⟩)
      oldModels oldMaps lowerLegs upperLegs lowerRow upperRow lowerModel upperModel
      lowerTrans upperTrans lowerCoverage upperCoverage
  have carrier : X = Y := lowerCollapse.unique_l Z upperCollapse
  have readMark (i x : M.Domain) (hi : M.mem i B) :
      Js_cover_stage_mark_d (old 10) i x ↔ Js_cover_stage_mark_d (w 10) i x := by
    constructor
    · rintro ⟨E, row, hx⟩
      exact ⟨E, ((oldUpper.predicates i E).mp row).2, hx⟩
    · rintro ⟨E, row, hx⟩
      exact ⟨E, (oldUpper.predicates i E).mpr ⟨bound i hi, row⟩, hx⟩
  have shared (y : M.Domain) (hy : M.mem y Y) :
      ∃ i f x, Rd_entry_d i f P ∧ M.mem i B ∧
        It_map_d (v 3) i δ f ∧ It_map_d (w 3) i δ f ∧ Rd_entry_d x y f := by
    obtain_dep ⟨i, f, x, leg, xy⟩ := representatives y (carrier.symm ▸ hy)
    obtain ⟨hi, hf⟩ := (legs i f).mp leg
    exact ⟨i, f, x, leg, hi, hf, (sameLegs i f hi).mp hf, xy⟩
  have same : A = A' := by
    apply Z.1.eq_of_same_members A A'
    intro y
    constructor
    · intro hy
      obtain_dep ⟨_, i, f, x, leg, xy, marked⟩ := (marks y).mp hy
      obtain ⟨hi, hf⟩ := (legs i f).mp leg
      exact (upperMark i f x y ((readB i).mp hi) ((sameLegs i f hi).mp hf) xy).mp
        ((readMark i x hi).mp marked)
    · intro hy
      have memX : M.mem y X := carrier.symm ▸ upperBound y hy
      obtain_dep ⟨i, f, x, leg, hi, _, hf, xy⟩ := shared y (upperBound y hy)
      exact (marks y).mpr ⟨memX, i, f, x, leg, xy, (readMark i x hi).mpr
        ((upperMark i f x y ((readB i).mp hi) hf xy).mpr hy)⟩
  have upperAt : Rd_entry_d δ A (w 10) := same.symm ▸ upperPredicate
  have predicate (E : M.Domain) : Rd_entry_d δ E (v 10) ↔ Rd_entry_d δ E (w 10) :=
    ⟨fun h => lower.predicates.2.1.2 δ A E lowerPredicate h ▸ upperAt,
      fun h => upper.predicates.2.1.2 δ A E upperAt h ▸ lowerPredicate⟩
  have applied (e : M.Domain) : Rd_entry_d δ e (v 5) ↔ Rd_entry_d δ e (w 5) := by
    apply iff_of_false (noLowerApplied e)
    intro h
    obtain_dep ⟨i, _, _, _, _, step, _, _⟩ := upperAppliedOrigin e h
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  have degree (n : M.Domain) : Rd_entry_d δ n (v 6) ↔ Rd_entry_d δ n (w 6) :=
    ⟨fun h => lower.tree.degrees.2 δ k n degreeLower h ▸ degreeUpper,
      fun h => upper.tree.degrees.2 δ k n degreeUpper h ▸ degreeLower⟩
  have lowerCofinal (i : M.Domain) (hi : M.mem i δ) :
      ∃ j f, M.mem j b ∧ M.mem i j ∧ It_map_d (v 3) j δ f := by
    obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
    obtain_dep ⟨f, hf⟩ := lowerLegs j hj
    exact ⟨j, f, tail j hj, ij, hf⟩
  refine ⟨v, B, A, lower, oldLower, last, readB, cofinal, ?_, lowerPredicate, same, ?_⟩
  · intro y hy
    obtain_dep ⟨i, f, x, _, hi, hf, hg, xy⟩ := shared y hy
    exact ⟨i, f, x, hi, hf, hg, xy⟩
  · intro inside
    exact js_least_witness_nested_cut_of_common_limit_prefix_l Z lower upper un.length
      oldLower oldUpper last δw limit strategy lowerCofinal upperCofinal
      lowerCoverage upperCoverage applied degree predicate cut inside

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
