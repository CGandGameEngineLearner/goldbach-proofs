import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActualConeNoDrop
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveLimitComparisonWF
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_CoverLeastWitnessActualCofinalStrategyBranch
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_CoverLeastWitnessTerminalLegsFromColimit


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_actual_merge_upper_legs_of_selected_tail_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δupper : M.mem δ α)
    (limit : M.IsLimitOrdinal δ)
    (insideIdx : M.MemberSubset Idx δ)
    (lowerLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d G j δ f)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i) :
    ∀ j, M.mem j Idx → ∃ f, It_map_d (Urow 3) j δ f := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have branchMem : ∀ j, M.mem j Idx → M.mem j b := by
    intro j hj
    obtain_dep ⟨f, hf⟩ := lowerLegs j hj
    have edge := lowerTop.map_order j δ f hf
    rcases (mergeRead branch readB j δ).mp edge with old | ⟨_, eq | jB⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound j δ old).2).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ insideIdx j hj)).elim
    · exact jB
  have tipEdges : ∀ j, M.mem j Idx → Rd_entry_d j δ (Urow 1) := by
    intro j hj
    exact upperTipEdges branch readB j (branchMem j hj)
  exact js_cover_terminal_upper_legs_of_selected_tail_l Z upperTree upperMaps δupper
    source.family.root limit finite upperReadDrop insideIdx upperAboveRoot
    upperAboveDrops tipEdges dropStepsUpper

theoremₛ js_cover_actual_merge_comparison_evidence_of_limit_copy_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Fcopy d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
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
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy) :
    ∃ b B₀ J A₀ p H R q C₀ V₀ d Y S e r j,
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      (∀ i k, Rd_entry_d i k J ↔
        M.mem i B₀ ∧ M.mem k B₀ ∧ Rd_entry_d i k (V 1)) ∧
      It_system_d B₀ J (V 2) (V 3) A₀ p H R ∧
      Di_limit_d A₀ p H R q C₀ V₀ ∧ Di_classes_d A₀ H q ∧
      Wf_rel_d C₀ V₀ ∧ Wc_graph_d C₀ V₀ e ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C₀ Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧
      Di_limit_d A₀ p H R r Y S ∧
      (∀ t y, Rd_entry_d t y r ↔ M.mem t A₀ ∧
        ∃ z, Rd_entry_d t z q ∧ Rd_entry_d z y e) ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ u v x y, Rd_entry_d u v S → Rd_entry_d u x j → Rd_entry_d v y j →
        Rd_entry_d x y S' := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have upperLegs : ∀ j, M.mem j Idx → ∃ f, It_map_d (Urow 3) j δ f :=
    js_cover_actual_merge_upper_legs_of_selected_tail_l Z source un lowerTop upperTree
      δupper limit insideIdx lowerLegs mergeRead finite upperReadDrop
      upperAboveRoot upperAboveDrops upperTipEdges upperMaps dropStepsUpper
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
  obtain_dep ⟨B', P', B₀, J, A₀, p, H, R, q, C₀, V₀, d, Y, S, e, r, P, j,
      readUpper, upper, incoming, readIndex, subset, readJ, system, quotient, classes,
      wf, collapse, bij, target₀, transY, limitY, cone, readR, readP, mapJ, law⟩ :=
    js_cover_special_copy_actual_limit_l Z tree certified.maps limit branch finite
      (readDrop b branch readB) certified.literal upperTree upperMaps δupper steps limits
      selected dropStepsUpper coverage upperLiteral row target branchCopy
  refine ⟨b, B₀, J, A₀, p, H, R, q, C₀, V₀, d, Y, S, e, r, j,
    branch, readB, readIndex, readJ, system, quotient, classes, wf, collapse, bij,
    target₀, transY, limitY, readR, mapJ, ?_⟩
  intro u v x y huv hux hvy
  exact (mapJ.relation_l (kp_pair_l (ZF.modelsKP Z)) Z certified.maps.omega target₀.1 target.1 hux hvy).mp huv

private theoremₛ it_system_reindex_l
    {B L L' Q G A p H R : M.Domain}
    (system : It_system_d B L Q G A p H R)
    (read : ∀ i j, Rd_entry_d i j L' ↔ Rd_entry_d i j L) :
    It_system_d B L' Q G A p H R := by
  have order : Di_order_d B L' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (read i i).mpr (system.system.order.refl i hi)
    · intro i j k ij jk
      exact (read i k).mpr (system.system.order.trans i j k
        ((read i j).mp ij) ((read j k).mp jk))
    · intro i j ij
      exact system.system.order.bound i j ((read i j).mp ij)
    · intro i j hi hj
      obtain_dep ⟨k, hk, ik, jk⟩ := system.system.order.directed i j hi hj
      exact ⟨k, hk, (read i k).mpr ik, (read j k).mpr jk⟩
  have base : Di_system_d B L' A p H R := by
    refine ⟨order, system.system.index, system.system.bound, ?_,
      system.system.identity, system.system.comp, ?_, system.system.unique,
      system.system.injective, system.system.locality, system.system.relation⟩
    · intro x y i j xi yj xy
      exact (read i j).mpr (system.system.forward x y i j xi yj xy)
    · intro x i j xi ij
      obtain_dep ⟨y, yj, xy⟩ := system.system.total x i j xi ((read i j).mp ij)
      exact ⟨y, yj, xy⟩
  exact ⟨system.tags, base, system.arrows⟩

theoremₛ js_least_witness_actual_merge_comparison_wf_of_limit_copy_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Fcopy d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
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
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy) :
    ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B₀ J X p H R q C W,
        (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) →
        (∀ i j, Rd_entry_d i j J ↔
          M.mem i B₀ ∧ M.mem j B₀ ∧ Rd_entry_d i j (V 1)) →
        It_system_d B₀ J (V 2) (V 3) X p H R →
        Di_limit_d X p H R q C W → Di_classes_d X H q → Wf_rel_d C W := by
  obtain_dep ⟨b, B₁, J₁, A₁, p₁, H₁, R₁, q₁, C₁, V₁, _, _, _, _, _, _,
      branch, readB, readIndex₁, readJ₁, system₁, quotient₁, _, wf, _, _, _, _, _, _, _, _⟩ :=
    js_cover_actual_merge_comparison_evidence_of_limit_copy_l Z source un lowerTop upperTree
      δupper successorRows limitRows limit insideIdx cofinalIdx lowerLegs mergeRead finite
      readDrop upperReadDrop upperAboveRoot upperAboveDrops upperTipEdges upperMaps
      dropStepsUpper coverage upperLiteral row target copy
  intro b' branch' readB' B₀ J X p H R q C W readIndex readJ system quotient classes
  have tips' : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b' := by
    intro n r i v nr code last
    exact source.tip_mem_of_readback_l Z readB' nr code last
  have sameBranch : b' = b :=
    source.branch_eq_union_of_tips_l Z un branch readB branch' tips'
  subst b'
  have sameB : B₁ = B₀ := Z.1.eq_of_same_members B₁ B₀ fun i =>
    (readIndex₁ i).trans (readIndex i).symm
  subst B₁
  have sameEdges i j : Rd_entry_d i j J ↔ Rd_entry_d i j J₁ :=
    (readJ i j).trans (readJ₁ i j).symm
  have system₁' : It_system_d B₀ J (V 2) (V 3) A₁ p₁ H₁ R₁ :=
    it_system_reindex_l system₁ sameEdges
  obtain_dep ⟨sameA, sameP, sameH, sameR⟩ := system.same_l (ZF.modelsKP Z) system₁'
  subst X
  subst p
  have sameEq x y : Di_eq_d H x y ↔ Di_eq_d H₁ x y :=
    exists_congr fun z => and_congr (sameH x z) (sameH y z)
  have sameRel x y : Di_rel_d p₁ H R x y ↔ Di_rel_d p₁ H₁ R₁ x y := by
    constructor
    · rintro ⟨i, u, v, ui, vi, xu, yv, uv⟩
      exact ⟨i, u, v, ui, vi, (sameH x u).mp xu, (sameH y v).mp yv, (sameR u v).mp uv⟩
    · rintro ⟨i, u, v, ui, vi, xu, yv, uv⟩
      exact ⟨i, u, v, ui, vi, (sameH x u).mpr xu, (sameH y v).mpr yv, (sameR u v).mpr uv⟩
  have quotient₁' : Di_limit_d A₁ p₁ H R q₁ C₁ V₁ := by
    refine ⟨quotient₁.projection, quotient₁.range, ?_, ?_, quotient₁.bounded, quotient₁.graph⟩
    · intro x y B D hx hy
      exact (quotient₁.kernel x y B D hx hy).trans (sameEq x y).symm
    · intro x y B D hx hy
      exact (quotient₁.relation x y B D hx hy).trans (sameRel x y).symm
  obtain_dep ⟨graph, bijective, _, atom, _⟩ := di_compare_limits_l Z quotient quotient₁'
  exact wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) bijective.1.1)
    (fun _ _ _ _ rel uu vv => (atom _ _ _ _ uu vv).mp rel)

theoremₛ js_cover_actual_merge_stable_tail_cone_no_drop_of_strategy_graph_l
    {ω a δ F B W β α T Q G E A K N L D Idx Δ Fcopy d' Y' S' : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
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
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperAboveRoot : ∀ j, M.mem j Idx → M.mem a j)
    (upperAboveDrops : ∀ j, M.mem j Idx → M.MemberSubset Δ j)
    (upperTipEdges : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropStepsUpper : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy)
    (k : M.Domain)
    (dropSteps : ∀ i, M.mem i (V 9) → ∃ j, M.SuccessorOf i j) :
    ∃ β T' Q' G' Degree' d Y S b H Btail F P,
      M.SuccessorOf β δ ∧
      Js_phalanx_tables_d Z a β T' Q' G' (V 4) (V 5) Degree' (V 7) (V 8) (V 9) ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' (V 9) ∧
      It_limit_d T' Q' G' δ ∧
      (∀ i j, Rd_entry_d i j T' ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (V 2) ∨ i = δ ∧ c = d) ∧
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      (∀ i, M.mem i H ↔ M.mem i δ ∧ Rd_entry_d i δ T' ∧
        M.mem a i ∧ M.MemberSubset Δ i) ∧
      Di_order_d H Btail ∧
      (∀ i j, Rd_entry_d i j Btail ↔ M.mem i H ∧ M.mem j H ∧ Rd_entry_d i j T') ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j H ∧ M.mem i j) ∧
      (∀ i, M.mem i H → ¬ M.mem i (V 9)) ∧
      (∀ i j f, It_map_d F i j f ↔ Rd_entry_d i j Btail ∧ It_map_d G' i j f) ∧
      (∀ i j, Rd_entry_d i j Btail → ∃ f, It_map_d F i j f) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω H Q' F d Y S P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i H ∧ It_map_d G' i δ f) ∧
      (∀ {i j f g x y}, Rd_entry_d i j Btail → Rd_entry_d i f P → Rd_entry_d j g P →
        Rd_entry_d x y f → ∃ z, Rd_entry_d z y g) ∧
      (∀ i, M.mem i H → ∃ model X R incoming : M.Domain,
        Rd_entry_d i model Q' ∧ It_map_d G' i δ incoming ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) model X R ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      M.TransitiveSet Y ∧ M.MemberSubset H δ := by
  exact js_cover_actual_merge_stable_tail_cone_no_drop_l Z
    (source := source) (un := un) (limit := limit) (finite := finite)
    (readDrop := readDrop)
    (wellFounded := js_least_witness_actual_merge_comparison_wf_of_limit_copy_l Z
      (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
      (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
      (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
      (lowerLegs := lowerLegs) (mergeRead := mergeRead) (finite := finite)
      (readDrop := readDrop) (upperReadDrop := upperReadDrop)
      (upperAboveRoot := upperAboveRoot) (upperAboveDrops := upperAboveDrops)
      (upperTipEdges := upperTipEdges) (upperMaps := upperMaps)
      (dropStepsUpper := dropStepsUpper) (coverage := coverage)
      (upperLiteral := upperLiteral) (row := row) (target := target) (copy := copy))
    (k := k) (dropSteps := dropSteps)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
