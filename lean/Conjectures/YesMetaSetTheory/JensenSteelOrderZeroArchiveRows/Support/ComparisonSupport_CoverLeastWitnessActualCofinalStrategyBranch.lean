import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_CoverLeastWitnessPassiveLimitConePullback
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoverLeastWitnessPassiveLimitLayer

/-! # Claim 5.4：跨极限复制后的分枝读回

已完成的复制若包含新增极限节点，则复制方阵把原枝清洁尾段的实际入腿
送到策略极限。利用策略枝的共尾性与极限节点的树序，再读回共同节点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原加顶表的清洁尾段沿跨极限复制得到同指标的两侧实际入腿。 -/
theoremₛ js_cover_common_strategy_tail_of_limit_copy_l
    {ω a δ F B W β α T Q G E A K N L D Δ Fcopy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameLowerDrops : D = V 9)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy)
    {strategy : M.Domain} (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1)) :
    ∃ b Tail,
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) ∧
      M.MemberSubset Tail δ ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j Tail ∧ M.mem i j) ∧
      (∀ i, M.mem i Tail → M.mem i b ∧ M.mem i strategy) ∧
      (∀ i, M.mem i Tail → ∃ f, It_map_d G i δ f) ∧
      (∀ i, M.mem i Tail → ∃ g, It_map_d (Urow 3) i δ g) := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have readCurrentDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i D := by
    intro i
    constructor
    · intro hi
      obtain ⟨hib, hd⟩ := (readDrop b branch readB i).mp hi
      exact ⟨branch.subset i hib, (mergeRead branch readB i δ).mpr (Or.inr ⟨rfl, Or.inr hib⟩),
        sameLowerDrops.symm ▸ hd⟩
    · rintro ⟨hi, edge, hd⟩
      rcases (mergeRead branch readB i δ).mp edge with old | ⟨_, eq | hib⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound i δ old).2).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hi)).elim
      · exact (readDrop b branch readB i).mpr ⟨hib, sameLowerDrops ▸ hd⟩
  have noTopDrop : ¬ M.mem δ D := by
    intro hd
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.drop_bound δ (sameLowerDrops ▸ hd)).1
  obtain_dep ⟨Tail, _, readTail, _, _, cofinalTail, availableTail⟩ :=
    js_phalanx_limit_tail_l Z lowerTop lowerMaps δlower tree.last_root
      limit finite readCurrentDrop noTopDrop
  have inside : M.MemberSubset Tail δ := fun i hi => ((readTail i).mp hi).1
  have lowerLegs (i : M.Domain) (hi : M.mem i Tail) : ∃ f, It_map_d G i δ f :=
    availableTail i δ hi ((readTail i).mp hi).2.1 (lowerTop.order.refl δ δlower)
  have upperLegs (i : M.Domain) (hi : M.mem i Tail) : ∃ g, It_map_d (Urow 3) i δ g := by
    obtain_dep ⟨f, hf⟩ := lowerLegs i hi
    obtain_dep ⟨g, hg, _⟩ := copy.square i δ f
      (lowerTop.order.ordinal.transitive δ δlower i (inside i hi)) δlower hf
    exact ⟨g, hg⟩
  refine ⟨b, Tail, branch, readB, inside, cofinalTail, ?_, lowerLegs, upperLegs⟩
  intro i hi
  have hiδ := inside i hi
  have hib : M.mem i b := by
    rcases (mergeRead branch readB i δ).mp ((readTail i).mp hi).2.1 with old | ⟨_, eq | hb⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound i δ old).2).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hiδ)).elim
    · exact hb
  refine ⟨hib, ?_⟩
  obtain_dep ⟨g, hg⟩ := upperLegs i hi
  obtain_dep ⟨k, hk, hik⟩ := limit.2.2 i hiδ
  obtain_dep ⟨j, hj, above⟩ := strategyBranch.cofinal k hk
  have hij : M.mem i j := by
    rcases above with eq | hkj
    · simpa only [eq] using hik
    · exact (limit.1.mem (strategyBranch.subset j hj)).transitive k hkj i hik
  have topI := upperTree.map_order i δ g hg
  rcases upperTree.order.chain i j δ topI (strategyTop j hj) with ij | ji
  · exact strategyBranch.down i j ij hj
  · rcases upperTree.order.forward j i ji with eq | hji
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hij)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem hiδ).transitive j hji i hij)).elim

/-- 复制极限行给出原 terminal 并枝与策略枝的共同共尾节点。
    实际合并消费者沿同一批节点构造原枝的传递极限锥。 -/
theoremₛ js_least_witness_passive_limit_common_of_limit_copy_l
    {ω a δ F B W β α T Q G E A K N L D Δ Fcopy d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β) (δupper : M.mem δ α)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameLowerDrops : D = V 9)
    (readModels : ∀ i c, M.mem i δ → (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2)))
    (readMaps : ∀ i j f, M.mem j δ → (It_map_d G i j f ↔ It_map_d (V 3) i j f))
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy)
    {strategy : M.Domain} (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ i, M.mem i (Urow 9) → ∃ j, M.SuccessorOf i j)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S') :
    ∃ b Tail B₀ d Y S P,
      It_branch_d δ (V 1) b ∧ strategy = b ∧
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) ∧
      (∀ i, M.mem i δ → ∃ j f g, M.mem j Tail ∧ M.mem j b ∧ M.mem j strategy ∧
        M.mem i j ∧ It_map_d G j δ f ∧ It_map_d (Urow 3) j δ g) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P := by
  obtain_dep ⟨b, Tail, branch, readB, inside, cofinal, common, lowerLegs, upperLegs⟩ :=
    js_cover_common_strategy_tail_of_limit_copy_l Z source un lowerTop lowerMaps
      upperTree δlower mergeRead sameLowerDrops limit finite readDrop copy strategyBranch strategyTop
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have oldBound := lowerTop.order.ordinal.transitive δ δlower
  have prefixCopy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy := by
    refine ⟨copy.function, fun i hi => copy.total i (oldBound i hi), ?_, ?_⟩
    · intro i p c X R d Y S ip ic id lower upper
      have hi : M.mem i δ := (tree.model_domain i).mpr ⟨c, ic⟩
      exact copy.typed i p c X R d Y S ip ((readModels i c hi).mpr ic) id lower upper
    · intro i j f hi hj hf
      exact copy.square i j f (oldBound i hi) (oldBound j hj) ((readMaps i j f hj).mpr hf)
  have limitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f) ∧
        (∀ j, M.mem j J → ∃ g, It_map_d (Urow 3) j ell g) := by
    intro ell hell ha hlim
    obtain_dep ⟨J, bound, above, legs⟩ := lowerLimitRows ell hell ha hlim
    refine ⟨J, bound, above, legs, ?_⟩
    intro j hj
    obtain_dep ⟨f, hf⟩ := legs j hj
    obtain_dep ⟨g, hg, _⟩ := prefixCopy.square j ell f
      (limit.1.transitive ell hell j (bound j hj)) hell hf
    exact ⟨g, hg⟩
  have steps : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d (V 1) (Urow 1) (V 9) (Urow 9) j := by
    intro i j hj ha succ
    obtain_dep ⟨k, c, b, b₀, d, p, κ, L, F, degree,
      c', b', b₀', d', p', κ', L', F', degree', old, copied, sameSource⟩ :=
      successorRows i j hj ha succ
    exact Js_phalanx_applied_step_d.copy_geometry_l old copied sameSource
  have limits : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∀ i, M.mem i ell → ∃ j, M.mem j ell ∧ Rd_entry_d j ell (V 1) ∧
        Rd_entry_d j ell (Urow 1) ∧ (i = j ∨ M.mem i j) := by
    intro ell hell ha hlim i hi
    obtain_dep ⟨J, bound, above, oldLegs, copiedLegs⟩ := limitRows ell hell ha hlim
    obtain_dep ⟨j, hj, before⟩ := above i hi
    obtain_dep ⟨f, hf⟩ := oldLegs j hj
    obtain_dep ⟨g, hg⟩ := copiedLegs j hj
    exact ⟨j, bound j hj, tree.map_order j ell f hf, upperTree.map_order j ell g hg, before⟩
  have sync := js_cover_copy_order_l Z tree upperTree
    (upperTree.order.ordinal.transitive δ δupper) steps limits
  have strategyInPrefix : It_branch_d δ (V 1) strategy := by
    refine ⟨strategyBranch.subset, ?_, ?_, strategyBranch.cofinal⟩
    · intro i j hi hj
      exact (strategyBranch.chain i j hi hj).imp
        (sync i j (strategyBranch.subset j hj)).mpr (sync j i (strategyBranch.subset i hi)).mpr
    · intro i j ij hj
      exact strategyBranch.down i j ((sync i j (strategyBranch.subset j hj)).mp ij) hj
  have strategyTips : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i strategy := by
    intro n r i v nr code last
    have hib := source.tip_mem_of_readback_l Z readB nr code last
    have hiδ := branch.subset i hib
    obtain_dep ⟨j, hj, hij⟩ := cofinal i hiδ
    obtain ⟨hjb, hjs⟩ := common j hj
    have edge : Rd_entry_d i j (V 1) := by
      rcases branch.chain i j hib hjb with ij | ji
      · exact ij
      · rcases tree.order.forward j i ji with eq | hji
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hij)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem hiδ).transitive j hji i hij)).elim
    exact strategyInPrefix.down i j edge hjs
  have same := source.branch_eq_union_of_tips_l Z un branch readB strategyInPrefix strategyTips
  have cofinalIdx : ∀ i, M.mem i δ → ∃ j, M.mem j Tail ∧ (i = j ∨ M.mem i j) := by
    intro i hi
    obtain_dep ⟨j, hj, hij⟩ := cofinal i hi
    exact ⟨j, hj, Or.inr hij⟩
  obtain_dep ⟨b₀, B₀, d, Y, S, P, branch₀, tips, readIndex, memModel, cone⟩ :=
    js_least_witness_passive_limit_common_of_actual_strategy_row_l Z source un lowerTop
      upperTree δupper successorRows limitRows limit inside cofinalIdx lowerLegs upperLegs
      mergeRead finite readDrop upperMaps dropSteps coverage upperLiteral row target prefixCopy
  have sameLower := source.branch_eq_union_of_tips_l Z un branch readB branch₀ tips
  subst b₀
  refine ⟨b, Tail, B₀, d, Y, S, P, branch, same, readB, ?_, readIndex, memModel, cone⟩
  intro i hi
  obtain_dep ⟨j, hj, hij⟩ := cofinal i hi
  obtain_dep ⟨f, hf⟩ := lowerLegs j hj
  obtain_dep ⟨g, hg⟩ := upperLegs j hj
  exact ⟨j, f, g, hj, (common j hj).1, (common j hj).2, hij, hf, hg⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
