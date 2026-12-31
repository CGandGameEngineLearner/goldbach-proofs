import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCommonLimitCutsFromPrefix
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveActualMerge
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_WeakBranchPartialMaps

/-! # Claim 5.4：共同无下降尾段的极限度数 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_common_limit_clean_tail_l
    {ω a t δ b Δ Γ J : M.Domain} {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = δ) (oldUpper : Js_cover_tree_restriction_d old w)
    (δw : M.mem δ (w 0)) (aδ : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (old 9))
    (finiteDegreeDrops : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Γ)
    (readDegreeDrops : ∀ i, M.mem i Γ ↔ M.mem i b ∧ M.mem i J)
    (upperCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ f) :
    ∃ Tail,
      (∀ i, M.mem i Tail → M.mem i b ∧ M.mem a i ∧
        M.MemberSubset Δ i ∧ M.MemberSubset Γ i) ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j Tail ∧ M.mem i j) ∧
      (∀ i, M.mem i Tail → ∃ f, It_map_d (w 3) i δ f) ∧
      (∀ i, M.mem i b ↔ M.mem i δ ∧ Rd_entry_d i δ (w 1)) := by
  have upperStrategy : It_branch_d δ (w 1) b := by
    refine ⟨strategy.subset, ?_, ?_, strategy.cofinal⟩
    · intro i j hi hj
      exact (strategy.chain i j hi hj).imp
        (fun ij => ((oldUpper.tables.order i j).mp ij).1)
        (fun ji => ((oldUpper.tables.order j i).mp ji).1)
    · intro i j ij hj
      exact strategy.down i j
        ((oldUpper.tables.order i j).mpr ⟨ij, height.symm ▸ strategy.subset j hj⟩) hj
  obtain ⟨_, readTerminal⟩ := js_cover_strategy_branch_readback_of_copied_cofinal_legs_l Z
    (Urow := w) upper.tree limit upperStrategy upperCofinal
  have upperDrops i :
      M.mem i Δ ↔ M.mem i δ ∧ Rd_entry_d i δ (w 1) ∧ M.mem i (w 9) := by
    constructor
    · intro hi
      obtain ⟨branch, drop⟩ := (readDrop i).mp hi
      obtain ⟨below, edge⟩ := (readTerminal i).mp branch
      exact ⟨below, edge, ((oldUpper.tables.drop i).mp drop).1⟩
    · rintro ⟨below, edge, drop⟩
      exact (readDrop i).mpr ⟨(readTerminal i).mpr ⟨below, edge⟩,
        (oldUpper.tables.drop i).mpr ⟨drop, height.symm ▸ below⟩⟩
  have noTopModelDrop : ¬ M.mem δ (w 9) := by
    intro drop
    obtain_dep ⟨i, hi⟩ := limit.2.1
    obtain_dep ⟨j, f, branch, _, map⟩ := upperCofinal i hi
    have edge := upper.tree.map_order j δ f map
    have equal := upper.tree.map_drop j δ f δ map drop edge (upper.tree.order.refl δ δw)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (equal.symm ▸ strategy.subset j branch)
  obtain_dep ⟨H, _, readH, _, _, cofinalH, available⟩ :=
    js_phalanx_limit_tail_l Z upper.tree upper.maps δw aδ limit finite upperDrops noTopModelDrop
  have boundedDegreeDrops : M.MemberSubset Γ δ :=
    fun i hi => strategy.subset i ((readDegreeDrops i).mp hi).1
  have startExists : ∃ start, M.mem start δ ∧ M.MemberSubset Γ start := by
    by_cases nonempty : ∃ i, M.mem i Γ
    · obtain_dep ⟨m, hm, maximum⟩ :=
        ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z upper.maps.omega limit.1 finiteDegreeDrops boundedDegreeDrops nonempty
      obtain_dep ⟨start, hs, ms⟩ := limit.2.2 m (boundedDegreeDrops m hm)
      exact ⟨start, hs, fun i hi => (maximum i hi).elim
        (fun im => (limit.1.mem hs).transitive m ms i im) (fun eq => eq ▸ ms)⟩
    · exact ⟨a, aδ, fun i hi => (nonempty ⟨i, hi⟩).elim⟩
  obtain_dep ⟨start, hs, degreeBefore⟩ := startExists
  obtainₛ Tail, readTail := ⟪i ∈ H | start ∈ i⟫
  refine ⟨Tail, ?_, ?_, ?_, readTerminal⟩
  · intro i hi
    obtain ⟨hiH, si⟩ := (readTail i).mp hi
    obtain ⟨below, edge, ai, modelBefore⟩ := (readH i).mp hiH
    exact ⟨(readTerminal i).mpr ⟨below, edge⟩, ai, modelBefore,
      fun r hr => (limit.1.mem below).transitive start si r (degreeBefore r hr)⟩
  · intro i hi
    have commonBound : ∃ j, M.mem j δ ∧ (i = j ∨ M.mem i j) ∧ (start = j ∨ M.mem start j) := by
      rcases limit.1.compare_eq_l Z.1 hi hs with eq | iStart | startI
      · exact ⟨start, hs, Or.inl eq, Or.inl rfl⟩
      · exact ⟨start, hs, Or.inr iStart, Or.inl rfl⟩
      · exact ⟨i, hi, Or.inl rfl, Or.inr startI⟩
    obtain_dep ⟨j, hj, ij, sj⟩ := commonBound
    obtain_dep ⟨k, hk, jk⟩ := cofinalH j hj
    have ok := limit.1.mem ((readH k).mp hk).1
    have liftBound (r : M.Domain) (hr : r = j ∨ M.mem r j) : M.mem r k :=
      hr.elim (fun eq => eq.symm ▸ jk) (ok.transitive j jk r)
    exact ⟨k, (readTail k).mpr ⟨hk, liftBound start sj⟩, liftBound i ij⟩
  · intro i hi
    have hiH := ((readTail i).mp hi).1
    exact available i δ hiH ((readH i).mp hiH).2.1 (upper.tree.order.refl δ δw)

private theoremₛ js_cover_limit_degree_readback_l
    {ω a t δ b Tail B J Γ degreeRange : M.Domain} {old w : Fin 11 → M.Domain}
    (oldRow : Js_cover_tree_row_d Z ω a δ old) (upper : Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = δ) (oldUpper : Js_cover_tree_restriction_d old w)
    (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (readTerminal : ∀ i, M.mem i b ↔ M.mem i δ ∧ Rd_entry_d i δ (w 1))
    (tail : ∀ i, M.mem i Tail → M.mem i b ∧ M.MemberSubset Γ i)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j Tail ∧ M.mem i j)
    (upperBranch : It_maximal_branch_d (w 0) (w 1) B) (upperTip : M.mem δ B)
    (upperRules : It_weak_partial_branch_d (kp_pair_l (ZF.modelsKP Z)) degreeRange (w 0) (w 1) B
      (w 2) (w 3) (w 9) J (w 6))
    (readDegreeDrops : ∀ i, M.mem i Γ ↔ M.mem i b ∧ M.mem i J)
    (degreeDropSteps : ∀ i, M.mem i J → ∃ p, M.SuccessorOf i p) :
    ∃ k,
      (∀ i n, M.mem i Tail → (Rd_entry_d i n (old 6) ↔ n = k)) ∧
      (∀ n, Rd_entry_d δ n (w 6) ↔ n = k) := by
  have readOld i n (hi : M.mem i b) : Rd_entry_d i n (old 6) ↔ Rd_entry_d i n (w 6) :=
    (oldUpper.tables.degree i n).trans (and_iff_right (height.symm ▸ ((readTerminal i).mp hi).1))
  have noTopDegreeDrop : ¬ M.mem δ J := by
    intro drop
    obtain_dep ⟨p, step⟩ := degreeDropSteps δ drop
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  have sameAlong {i j n m : M.Domain} (hi : M.mem i Tail)
      (jTop : Rd_entry_d j δ (w 1)) (ij : M.mem i j)
      (iDegree : Rd_entry_d i n (w 6)) (jDegree : Rd_entry_d j m (w 6)) : n = m := by
    have iTerminal := (readTerminal i).mp (tail i hi).1
    have edge : Rd_entry_d i j (w 1) := by
      rcases upper.tree.order.chain i j δ iTerminal.2 jTop with edge | reverse
      · exact edge
      · rcases upper.tree.order.forward j i reverse with equal | ji
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (equal ▸ ij)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem iTerminal.1).transitive j ji i ij)).elim
    apply Classical.byContradiction
    intro different
    obtain_dep ⟨r, rJ, ir, _, rj⟩ := upperRules.degree_drop i j n m
      (upperBranch.down i δ iTerminal.2 upperTip) (upperBranch.down j δ jTop upperTip)
      edge ij iDegree jDegree different
    have rTop := upper.tree.order.trans r j δ rj jTop
    have rδ := (upper.tree.order.forward r δ rTop).resolve_left
      (fun eq => noTopDegreeDrop (eq ▸ rJ))
    have rb := (readTerminal r).mpr ⟨rδ, rTop⟩
    have ri := (tail i hi).2 r ((readDegreeDrops r).mpr ⟨rb, rJ⟩)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) r ((limit.1.mem rδ).transitive i ir r ri)
  obtain_dep ⟨x, hx⟩ := limit.2.1
  obtain_dep ⟨i, hi, _⟩ := cofinal x hx
  have ib := (tail i hi).1
  have iTerminal := (readTerminal i).mp ib
  obtain_dep ⟨k, ik⟩ := (oldRow.tree.degree_domain i).mp (height.symm ▸ iTerminal.1)
  have ikUpper := (readOld i k ib).mp ik
  have readTailDegree j n (hj : M.mem j Tail) (jn : Rd_entry_d j n (old 6)) : n = k := by
    have jb := (tail j hj).1
    have jTerminal := (readTerminal j).mp jb
    have jnUpper := (readOld j n jb).mp jn
    rcases limit.1.compare_eq_l Z.1 jTerminal.1 iTerminal.1 with eq | ji | ij
    · subst j
      exact oldRow.tree.degrees.2 i n k jn ik
    · exact sameAlong hj iTerminal.2 ji jnUpper ikUpper
    · exact (sameAlong hi jTerminal.2 ij ikUpper jnUpper).symm
  obtain_dep ⟨n, hn⟩ := (upper.tree.degree_domain δ).mp δw
  have eq := sameAlong hi (upper.tree.order.refl δ δw) iTerminal.1 ikUpper hn
  have upperEntry : Rd_entry_d δ k (w 6) := eq.symm ▸ hn
  refine ⟨k, ?_, fun n => ⟨fun hn => upper.tree.degrees.2 δ n k hn upperEntry,
    fun eq => eq.symm ▸ upperEntry⟩⟩
  intro j n hj
  refine ⟨readTailDegree j n hj, ?_⟩
  intro nk
  have jδ := ((readTerminal j).mp (tail j hj).1).1
  obtain_dep ⟨m, jm⟩ := (oldRow.tree.degree_domain j).mp (height.symm ▸ jδ)
  exact ((readTailDegree j m hj jm).trans nk.symm) ▸ jm

/-- 共同策略枝的尾段越过原模型与度数下降。上侧原分支规则将每次度数改变
    追溯到区间内的降度点。旧度数表在该尾段给出合并用值，上侧限点也读回此值。
    两侧真实的入腿及新行送入最短见证截点。 -/
theoremₛ js_least_witness_nested_cut_of_actual_limit_degree_l
    {ω a δ t F b Δ A W κ B J Γ degreeRange : M.Domain}
    {old w u : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F δ old)
    (family : Js_cover_prefix_family_d Z ω a δ F)
    (upper : Js_cover_tree_row_d Z ω a t w)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (old 9))
    (upperBranch : It_maximal_branch_d (w 0) (w 1) B) (upperTip : M.mem δ B)
    (upperRules : It_weak_partial_branch_d (kp_pair_l (ZF.modelsKP Z)) degreeRange (w 0) (w 1) B
      (w 2) (w 3) (w 9) J (w 6))
    (finiteDegreeDrops : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Γ)
    (readDegreeDrops : ∀ i, M.mem i Γ ↔ M.mem i b ∧ M.mem i J)
    (degreeDropSteps : ∀ i, M.mem i J → ∃ p, M.SuccessorOf i p)
    (wellFounded : ∀ B₀ L X p H R q C V,
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i) →
      (∀ i j, Rd_entry_d i j L ↔ M.mem i B₀ ∧ M.mem j B₀ ∧ Rd_entry_d i j (old 1)) →
      It_system_d B₀ L (old 2) (old 3) X p H R → Di_limit_d X p H R q C V →
      Di_classes_d X H q → Wf_rel_d C V)
    (upperCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ f)
    (upperCoverage : It_limit_d (w 1) (w 2) (w 3) δ)
    (upperAppliedOrigin : ∀ source, Rd_entry_d δ source (w 5) →
      ∃ i p critical length extender, M.SuccessorOf δ i ∧
        Rd_entry_d i p (w 4) ∧ It_payload_d p critical length extender)
    (cut : Js_least_witness_cut_d Z ω a t W κ w u) :
    ∃ (v : Fin 11 → M.Domain) (Tail k : M.Domain),
      Js_cover_tree_row_d Z ω a (v 0) v ∧ Js_cover_tree_restriction_d old v ∧
      M.SuccessorOf (v 0) δ ∧
      (∀ i, M.mem i Tail → M.mem i b ∧ M.mem a i ∧
        M.MemberSubset Δ i ∧ M.MemberSubset Γ i ∧
        ∃ f g, It_map_d (v 3) i δ f ∧ It_map_d (w 3) i δ g) ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j Tail ∧ M.mem i j) ∧
      (∀ i n, M.mem i Tail → (Rd_entry_d i n (old 6) ↔ n = k)) ∧
      (∀ n, Rd_entry_d δ n (v 6) ↔ n = k) ∧
      (∀ n, Rd_entry_d δ n (w 6) ↔ n = k) ∧
      ((∀ C, Rd_entry_d δ C (v 10) ↔ Rd_entry_d δ C (w 10)) →
        M.MemberSubset (v 0) (u 0) →
        Js_cover_tree_restriction_d v w ∧ Js_cover_tree_restriction_d v u) := by
  have certified := un.certify_l Z family
  have oldTree := certified.tree
  have oldPredicates := certified.predicates
  rw [un.length] at oldTree oldPredicates
  obtain_dep ⟨Tail, tailBounds, cofinal, upperLegs, readTerminal⟩ :=
    js_cover_common_limit_clean_tail_l Z upper un.length oldUpper δw oldTree.last_root
      limit strategy finite readDrop finiteDegreeDrops readDegreeDrops upperCofinal
  obtain_dep ⟨k, stable, upperDegree⟩ :=
    js_cover_limit_degree_readback_l Z certified upper un.length oldUpper δw limit readTerminal
      (fun i hi => ⟨(tailBounds i hi).1, (tailBounds i hi).2.2.2⟩) cofinal
      upperBranch upperTip upperRules readDegreeDrops degreeDropSteps
  obtain_dep ⟨B₀, _, _, _, _, _, _, _, _, d, _, _, _, _, _,
      readB, _, _, _, _, collapse, target, cone, _, _, _⟩ :=
    js_phalanx_construct_limit_l Z oldTree certified.maps limit strategy
      finite readDrop certified.literal wellFounded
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
  have lowerDegree n : Rd_entry_d δ n (v 6) ↔ n = k := by
    change Rd_entry_d δ n degreeTable ↔ n = k
    refine (readDegree δ n).trans ⟨?_, fun nk => Or.inr ⟨rfl, nk⟩⟩
    rintro (oldEntry | ⟨_, nk⟩)
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ ((oldTree.degree_domain δ).mpr ⟨n, oldEntry⟩)).elim
    · exact nk
  have noLowerApplied (c : M.Domain) : ¬ Rd_entry_d δ c (v 5) := by
    intro entry
    change Rd_entry_d δ c (old 5) at entry
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (oldTree.applied_bound δ c entry).1
  have noUpperApplied (c : M.Domain) : ¬ Rd_entry_d δ c (w 5) := by
    intro entry
    obtain_dep ⟨i, _, _, _, _, step, _, _⟩ := upperAppliedOrigin c entry
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  have tailLegs (i : M.Domain) (hi : M.mem i Tail) :
      ∃ f g, It_map_d (v 3) i δ f ∧ It_map_d (w 3) i δ g := by
    obtain ⟨ib, ai, afterDrops, _⟩ := tailBounds i hi
    have clean : Js_phalanx_limit_index_d a b (old 1) (old 9) i := by
      refine ⟨ib, ?_⟩
      intro r rb ir different blocked
      have lt := (oldTree.order.forward i r ir).resolve_left (fun eq => different eq.symm)
      have oi := limit.1.mem (strategy.subset i ib)
      rcases blocked with ra | eq | drop
      · have ia := (limit.1.mem oldTree.last_root).transitive r ra i lt
        exact KP.mem_irrefl_d (ZF.modelsKP Z) i (oi.transitive a ai i ia)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) i (oi.transitive a ai i (eq ▸ lt))
      · have ri := afterDrops r ((readDrop r).mpr ⟨rb, drop⟩)
        exact KP.mem_irrefl_d (ZF.modelsKP Z) r ((limit.1.mem (strategy.subset r rb)).transitive i lt r ri)
    obtain_dep ⟨f, hf⟩ := (cone.domain i).mp ((readB i).mpr clean)
    obtain_dep ⟨g, hg⟩ := upperLegs i hi
    have incoming : It_map_d G' i δ f := (readFinish i δ f).mpr (Or.inr ⟨rfl, Or.inr hf⟩)
    exact ⟨f, g, incoming, hg⟩
  have bothCofinal (i : M.Domain) (hi : M.mem i δ) :
      ∃ j f g, M.mem j b ∧ M.mem i j ∧ It_map_d (v 3) j δ f ∧ It_map_d (w 3) j δ g := by
    obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
    obtain_dep ⟨f, g, hf, hg⟩ := tailLegs j hj
    exact ⟨j, f, g, (tailBounds j hj).1, ij, hf, hg⟩
  refine ⟨v, Tail, k, lower, oldLower, next, ?_, cofinal, stable, lowerDegree, upperDegree, ?_⟩
  · intro i hi
    obtain ⟨ib, ai, afterModel, afterDegree⟩ := tailBounds i hi
    exact ⟨ib, ai, afterModel, afterDegree, tailLegs i hi⟩
  · intro predicate inside
    have lowerCofinal (i : M.Domain) (hi : M.mem i δ) : ∃ j f,
        M.mem j b ∧ M.mem i j ∧ It_map_d (v 3) j δ f := by
      obtain_dep ⟨j, f, _, jb, ij, hf, _⟩ := bothCofinal i hi
      exact ⟨j, f, jb, ij, hf⟩
    have commonUpperCofinal (i : M.Domain) (hi : M.mem i δ) : ∃ j g,
        M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ g := by
      obtain_dep ⟨j, _, g, jb, ij, _, hg⟩ := bothCofinal i hi
      exact ⟨j, g, jb, ij, hg⟩
    exact js_least_witness_nested_cut_of_common_limit_prefix_l Z lower upper un.length
      oldLower oldUpper next δw limit strategy lowerCofinal commonUpperCofinal cover upperCoverage
      (fun c => iff_of_false (noLowerApplied c) (noUpperApplied c))
      (fun n => (lowerDegree n).trans (upperDegree n).symm) predicate cut inside

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
