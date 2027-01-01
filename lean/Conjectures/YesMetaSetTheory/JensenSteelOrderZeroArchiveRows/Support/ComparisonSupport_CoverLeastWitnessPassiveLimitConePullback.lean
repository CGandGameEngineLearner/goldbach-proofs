import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveStrategyCone
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_SpecialPhalanxCopyActualLimit

/-! # 原 terminal 并枝上的策略极限锥

原 terminal 记录给出并枝，实际的下侧加顶表与策略表在同一共尾指标集
上给出进入新极限的边。用这些边调用实际极限复制，把策略极限行下拉成
原并枝的共同锥，并保留原每条记录的末顶成员性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_least_witness_passive_limit_common_of_actual_strategy_row_l
    {ω a δ F B W β α T Q G E A K N L D Idx : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    {Δ Fcopy d' Y' S' : M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δupper : M.mem δ α)
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ B₀, M.MemberSubset B₀ ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j B₀ ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (V 3) j ell f) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (Urow 3) j ell f))
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (cofinalIdx : ∀ i, M.mem i δ →
      ∃ j, M.mem j Idx ∧ (i = j ∨ M.mem i j))
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (upperLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d (Urow 3) j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy) :
    ∃ b B₀ d Y S P,
      It_branch_d δ (V 1) b ∧
      (∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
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
    obtain_dep ⟨B₀, inside, cofinal, oldLegs, copiedLegs⟩ := limitRows ell hell ha hlim
    obtain_dep ⟨j, hj, above⟩ := cofinal i hi
    obtain_dep ⟨f, hf⟩ := oldLegs j hj
    obtain_dep ⟨g, hg⟩ := copiedLegs j hj
    exact ⟨j, inside j hj, tree.map_order j ell f hf, upperTree.map_order j ell g hg, above⟩
  have selected : ∀ i, M.mem i δ →
      ∃ j, M.mem j b ∧ Rd_entry_d j δ (Urow 1) ∧ (i = j ∨ M.mem i j) := by
    intro i hi
    obtain_dep ⟨j, hj, above⟩ := cofinalIdx i hi
    obtain_dep ⟨f, hf⟩ := lowerLegs j hj
    have edge := lowerTop.map_order j δ f hf
    have inBranch : M.mem j b := by
      rcases (mergeRead branch readB j δ).mp edge with old | ⟨_, eq | jB⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound j δ old).2).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ insideIdx j hj)).elim
      · exact jB
    obtain_dep ⟨g, hg⟩ := upperLegs j hj
    exact ⟨j, inBranch, upperTree.map_order j δ g hg, above⟩
  have branchCopy : Js_cover_copy_rows_d Z ω b (V 2) (V 3) (Urow 2) (Urow 3) Fcopy :=
    ⟨copy.function, fun i hi => copy.total i (branch.subset i hi), copy.typed,
      fun i j f hi hj edge => copy.square i j f (branch.subset i hi)
        (branch.subset j hj) edge⟩
  obtain_dep ⟨_, _, B₀, _, _, _, _, _, _, _, _, d, Y, S, _, _, P, _,
    _, _, _, readIndex, _, _, _, _, _, _, _, _, target₀, _, _, cone, _⟩ :=
    js_cover_special_copy_actual_limit_l Z tree certified.maps limit branch finite
      (readDrop b branch readB) certified.literal upperTree upperMaps δupper steps limits
      selected dropSteps coverage upperLiteral row target branchCopy
  refine ⟨b, B₀, d, Y, S, P, branch, ?_, readIndex, target₀, cone⟩
  intro n r i v nr code last
  exact source.tip_mem_of_readback_l Z readB nr code last

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
