import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_CoverLeastWitnessActualCofinalStrategyBranch
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_SpecialPhalanxCopyOrder

/-! # Claim 5.4：从实际复制列恢复策略枝的终端锚点

实际选中的策略指标给出一个严格共尾的下侧入腿族。复制方阵把每个入腿送到
上侧新极限，上侧映射读回再给出终端树边。策略枝的向下闭合性于是把整条
策略枝精确读回为新极限节点的严格前驱，无需预先假设 `strategyTop`。
最后把该读回送入既有的共同尾段与被动极限锥消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际复制列把策略选中的严格共尾指标族送到上侧极限。

`strategyIdx` 是实际策略标签给出的成员性；`lowerLegs` 是下侧已经取得的
终端入腿。这里不假设任何上侧终端边，输出仅是同一批指标的上侧实际映射。 -/
theoremₛ js_cover_copied_cofinal_strategy_legs_l
    {ω a δ β T Q G E Applied Degree N L D Fcopy strategy Idx : M.Domain}
    {Urow : Fin 11 → M.Domain}
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E Applied Degree N L D)
    (δlower : M.mem δ β)
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ → ∃ j, M.mem j Idx ∧ M.mem i j)
    (strategyIdx : ∀ j, M.mem j Idx → M.mem j strategy)
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f) :
    ∀ i, M.mem i δ → ∃ j g, M.mem j strategy ∧ M.mem i j ∧
      It_map_d (Urow 3) j δ g := by
  intro i hi
  obtain_dep ⟨j, hj, hij⟩ := cofinalIdx i hi
  obtain_dep ⟨f, hf⟩ := lowerLegs j hj
  obtain_dep ⟨g, hg, _⟩ := copy.square j δ f
    (lowerTop.order.ordinal.transitive δ δlower j (insideIdx j hj)) δlower hf
  exact ⟨j, g, strategyIdx j hj, hij, hg⟩

/-- 复制的共尾入腿族把实际策略枝精确读回为新极限节点的严格前驱。

正向使用策略枝向下闭合：每个策略节点都在某个带复制入腿的策略节点之下。
反向使用上侧树在共同终端处的线性：任一终端前驱都在该共尾族之下，因而属于
策略枝。终端边全部由 `upperTree.map_order` 从实际映射读回。 -/
theoremₛ js_cover_strategy_branch_readback_of_copied_cofinal_legs_l
    {a δ α strategy : M.Domain} {Urow : Fin 11 → M.Domain}
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (limit : M.IsLimitOrdinal δ)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (copiedCofinal : ∀ i, M.mem i δ → ∃ j g,
      M.mem j strategy ∧ M.mem i j ∧ It_map_d (Urow 3) j δ g) :
    (∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1)) ∧
    (∀ i, M.mem i strategy ↔ M.mem i δ ∧ Rd_entry_d i δ (Urow 1)) := by
  have top : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1) := by
    intro i hi
    have hiδ := strategyBranch.subset i hi
    obtain_dep ⟨j, g, hj, hij, hg⟩ := copiedCofinal i hiδ
    have topj := upperTree.map_order j δ g hg
    rcases strategyBranch.chain i j hi hj with ij | ji
    · exact upperTree.order.trans i j δ ij topj
    · rcases upperTree.order.forward j i ji with eq | hji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
          ((limit.1.mem hiδ).transitive j hji i hij)).elim
  refine ⟨top, ?_⟩
  intro i
  constructor
  · intro hi
    exact ⟨strategyBranch.subset i hi, top i hi⟩
  · rintro ⟨hiδ, topi⟩
    obtain_dep ⟨j, g, hj, hij, hg⟩ := copiedCofinal i hiδ
    have topj := upperTree.map_order j δ g hg
    rcases upperTree.order.chain i j δ topi topj with ij | ji
    · exact strategyBranch.down i j ij hj
    · rcases upperTree.order.forward j i ji with eq | hji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
          ((limit.1.mem hiδ).transitive j hji i hij)).elim

/-- 从实际策略标签与复制极限附件消费共同尾段结果。

该定理把 `js_cover_copied_cofinal_strategy_legs_l` 产生的映射族送入精确枝读回，
再把读回得到的 `strategyTop` 交给既有共同尾段消费者。结论与
`js_least_witness_passive_limit_common_of_limit_copy_l` 相同，但不再把
`strategyTop` 或任何上侧终端边作为前提。 -/
theoremₛ js_least_witness_passive_limit_common_of_indexed_limit_copy_l
    {ω a δ F B W β α T Q G E A K N L D Δ Fcopy d' Y' S' Idx : M.Domain}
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
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ → ∃ j, M.mem j Idx ∧ M.mem i j)
    (strategyIdx : ∀ j, M.mem j Idx → M.mem j strategy)
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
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
  have copiedCofinal := js_cover_copied_cofinal_strategy_legs_l Z
    (lowerTop := lowerTop) (δlower := δlower) (copy := copy)
    (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (strategyIdx := strategyIdx) (lowerLegs := lowerLegs)
  have anchored := js_cover_strategy_branch_readback_of_copied_cofinal_legs_l Z
    (upperTree := upperTree) (limit := limit)
    (strategyBranch := strategyBranch) (copiedCofinal := copiedCofinal)
  exact js_least_witness_passive_limit_common_of_limit_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (lowerMaps := lowerMaps)
    (upperTree := upperTree) (δlower := δlower) (δupper := δupper)
    (mergeRead := mergeRead) (sameLowerDrops := sameLowerDrops)
    (readModels := readModels) (readMaps := readMaps)
    (successorRows := successorRows) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (finite := finite) (readDrop := readDrop)
    (copy := copy) (strategyBranch := strategyBranch) (strategyTop := anchored.1)
    (upperMaps := upperMaps) (dropSteps := dropSteps) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
