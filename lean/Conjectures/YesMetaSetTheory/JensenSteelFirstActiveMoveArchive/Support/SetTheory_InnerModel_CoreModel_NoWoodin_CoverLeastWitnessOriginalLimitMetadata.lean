import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCommonLimitCutsFromPrefix
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveActualMerge

/-! # Claim 5.4：原极限节点的施加表读回 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原并树沿所选枝作实际极限合并。合并保留原施加图，故新顶没有施加条目。
    上侧原施加图的条目追溯到同一目标的实际扩张子后继。极限节点排除该来源。
    两侧在施加列的读回送入共同极限的最短截点证明。 -/
theoremₛ js_least_witness_nested_cut_of_actual_limit_applied_l
    {ω a δ t F b Δ k A W κ : M.Domain}
    {old w u : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F δ old)
    (family : Js_cover_prefix_family_d Z ω a δ F)
    (upper : Js_cover_tree_row_d Z ω a t w)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (old 9))
    (wellFounded : ∀ B J X p H R q C V,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (old 1)) →
      It_system_d B J (old 2) (old 3) X p H R → Di_limit_d X p H R q C V →
      Di_classes_d X H q → Wf_rel_d C V)
    (upperCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ f)
    (upperCoverage : It_limit_d (w 1) (w 2) (w 3) δ)
    (upperAppliedOrigin : ∀ source, Rd_entry_d δ source (w 5) →
      ∃ i p critical length extender, M.SuccessorOf δ i ∧
        Rd_entry_d i p (w 4) ∧ It_payload_d p critical length extender)
    (cut : Js_least_witness_cut_d Z ω a t W κ w u) :
    ∃ v : Fin 11 → M.Domain,
      Js_cover_tree_row_d Z ω a (v 0) v ∧ Js_cover_tree_restriction_d old v ∧
      M.SuccessorOf (v 0) δ ∧
      (∀ c, Rd_entry_d δ c (v 5) ↔ Rd_entry_d δ c (w 5)) ∧
      ((∀ n, Rd_entry_d δ n (v 6) ↔ Rd_entry_d δ n (w 6)) →
        (∀ C, Rd_entry_d δ C (v 10) ↔ Rd_entry_d δ C (w 10)) →
        M.MemberSubset (v 0) (u 0) →
        Js_cover_tree_restriction_d v w ∧ Js_cover_tree_restriction_d v u) := by
  have certified := un.certify_l Z family
  have oldTree := certified.tree
  have oldPredicates := certified.predicates
  rw [un.length] at oldTree oldPredicates
  obtain_dep ⟨B, _, _, _, _, _, _, _, _, d, _, _, _, _, _,
      readB, _, _, _, _, collapse, target, cone, _, _, _⟩ :=
    js_phalanx_construct_limit_l Z oldTree certified.maps limit strategy
      finite readDrop certified.literal wellFounded
  obtain_dep ⟨tail, _, readTail, _, _, cofinal, _⟩ :=
    js_phalanx_clean_branch_l Z oldTree certified.maps limit strategy finite readDrop
  obtain_dep ⟨β, T', Q', G', degreeTable, _, next, tree, maps, cover,
      readT, readQ, readFinish, readDegree, _, keys⟩ :=
    js_phalanx_merge_limit_with_keys_l Z (k := k) oldTree certified.maps limit strategy readB cone
  have readG (i j f : M.Domain) (hj : M.mem j δ) :
      It_map_d G' i j f ↔ It_map_d (old 3) i j f := by
    refine (readFinish i j f).trans ⟨?_, Or.inl⟩
    rintro (entry | ⟨eq, _⟩)
    · exact entry
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hj)).elim
  obtain_dep ⟨predicateTable, predicates, readPredicate⟩ :=
    Structure.IsSequenceOfLength.exists_append (value := A) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) oldPredicates tree.order.ordinal next
  have top : Rd_entry_d δ d Q' := (readQ δ d).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain_dep ⟨merged, rowEq, lower, oldLower, _, _⟩ :=
    js_cover_actual_merge_row_l Z un family tree maps keys predicates readT readQ readG
      readPredicate readDegree top target collapse.transitive
  let v : Fin 11 → M.Domain := fun i =>
    [β, T', Q', G', old 4, old 5, degreeTable, old 7, old 8, old 9, predicateTable].get i
  change merged = v at rowEq
  subst merged
  have noLower (c : M.Domain) : ¬ Rd_entry_d δ c (v 5) := by
    intro entry
    change Rd_entry_d δ c (old 5) at entry
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (oldTree.applied_bound δ c entry).1
  have noUpper (c : M.Domain) : ¬ Rd_entry_d δ c (w 5) := by
    intro entry
    obtain_dep ⟨i, _, _, _, _, step, _, _⟩ := upperAppliedOrigin c entry
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  have applied (c : M.Domain) : Rd_entry_d δ c (v 5) ↔ Rd_entry_d δ c (w 5) :=
    iff_of_false (noLower c) (noUpper c)
  have lowerCofinal (i : M.Domain) (hi : M.mem i δ) :
      ∃ j f, M.mem j b ∧ M.mem i j ∧ It_map_d (v 3) j δ f := by
    obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
    have clean := (readTail j).mp hj
    obtain_dep ⟨f, leg⟩ := (cone.domain j).mp ((readB j).mpr clean)
    have incoming : It_map_d G' j δ f :=
      (readFinish j δ f).mpr (Or.inr ⟨rfl, Or.inr leg⟩)
    exact ⟨j, f, clean.1, ij, incoming⟩
  refine ⟨v, lower, oldLower, next, applied, ?_⟩
  intro degree predicate inside
  exact js_least_witness_nested_cut_of_common_limit_prefix_l Z lower upper un.length
    oldLower oldUpper next δw limit strategy lowerCofinal upperCofinal cover upperCoverage
    applied degree predicate cut inside

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
