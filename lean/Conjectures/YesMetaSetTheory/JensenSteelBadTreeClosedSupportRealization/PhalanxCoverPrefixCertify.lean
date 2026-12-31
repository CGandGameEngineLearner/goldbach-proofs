import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixOrder
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.PhalanxCoverLimitLayer

/-! # 原见证树的并与第 5.4 节极限步

原操作和两张交换点表仍使用后继指标，实际映射不跨越新下降。
并后的模型、映射和阶段谓词可直接交给原分支的规范极限构造。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ Js_cover_prefix_union_d.certify_l {ω a s F : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) (family : Js_cover_prefix_family_d Z ω a s F) :
    Js_cover_tree_row_d Z ω a s U := by
  have order := un.order_l Z family
  have mapOrder {i j f} (edge : It_map_d (U 3) i j f) := un.map_order_l Z family edge
  have nodeDomain (h : Fin 11)
      (original : ∀ {v : Fin 11 → M.Domain}, Js_cover_tree_row_d Z ω a s v →
        M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) (v 0) (v h)) : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) s (U h) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro hi
      obtain_dep ⟨n, r, v, nr, code, iv⟩ := family.covers i hi
      obtain_dep ⟨c, row⟩ := (original (family.row_l Z nr code) i).mp iv
      exact ⟨c, (un.entries_l h).mpr ⟨n, r, v, nr, code, row⟩⟩
    · rintro ⟨c, ic⟩
      obtain_dep ⟨n, r, v, nr, code, row⟩ := (un.entries_l h).mp ic
      have witness := family.row_l Z nr code
      exact witness.bounded i ((original witness i).mpr ⟨c, row⟩)
  have successorDomain (h : Fin 11) (side : M.Domain → Prop)
      (original : ∀ {v : Fin 11 → M.Domain}, Js_cover_tree_row_d Z ω a s v → ∀ i,
        (∃ p, Rd_entry_d i p (v h)) ↔ side i ∧ ∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) :
      ∀ i, (∃ p, Rd_entry_d i p (U h)) ↔ side i ∧ ∃ j, M.mem j s ∧ M.SuccessorOf j i := by
    intro i
    refine ⟨?_, ?_⟩
    · rintro ⟨p, ip⟩
      obtain_dep ⟨n, r, v, nr, code, row⟩ := (un.entries_l h).mp ip
      have witness := family.row_l Z nr code
      obtain_dep ⟨condition, j, jv, step⟩ := (original witness i).mp ⟨p, row⟩
      exact ⟨condition, j, witness.bounded j jv, step⟩
    · rintro ⟨condition, j, js, step⟩
      obtain_dep ⟨n, r, v, nr, code, jv⟩ := family.covers j js
      obtain_dep ⟨p, row⟩ := (original (family.row_l Z nr code) i).mpr ⟨condition, j, jv, step⟩
      exact ⟨p, (un.entries_l h).mpr ⟨n, r, v, nr, code, row⟩⟩
  have models := un.function_l Z family 2 (fun row => row.tree.models)
    (fun _ cut i c row => ((cut.tables.model i c).mp row).2)
  have moves := un.function_l Z family 4 (fun row => row.tree.moves)
    (fun _ cut i p row => ((cut.tables.move i p).mp row).2)
  have applied := un.function_l Z family 5 (fun row => row.tree.applied)
    (fun _ cut j c row => ((cut.tables.applied j c).mp row).2)
  have degrees := un.function_l Z family 6 (fun row => row.tree.degrees)
    (fun _ cut j k row => ((cut.tables.degree j k).mp row).2)
  have nus := un.function_l Z family 7 (fun row => row.tree.nus)
    (fun _ cut i ν row => ((cut.tables.nu i ν).mp row).2)
  have lambdas := un.function_l Z family 8 (fun row => row.tree.lambdas)
    (fun _ cut i lam row => ((cut.tables.lambda i lam).mp row).2)
  have predicates := un.function_l Z family 10 (fun row => row.predicates.2.1)
    (fun _ cut i A row => ((cut.predicates i A).mp row).2)
  have nuDomain i : (∃ ν, Rd_entry_d i ν (U 7)) ↔ ∃ j, M.mem j s ∧ M.SuccessorOf j i :=
    (successorDomain 7 (fun _ => True)
      (fun row i => (row.tree.nu_domain i).trans ⟨fun h => ⟨True.intro, h⟩, And.right⟩) i).trans
        ⟨And.right, fun h => ⟨True.intro, h⟩⟩
  have lambdaDomain i : (∃ lam, Rd_entry_d i lam (U 8)) ↔ ∃ j, M.mem j s ∧ M.SuccessorOf j i :=
    (successorDomain 8 (fun _ => True)
      (fun row i => (row.tree.lambda_domain i).trans ⟨fun h => ⟨True.intro, h⟩, And.right⟩) i).trans
        ⟨And.right, fun h => ⟨True.intro, h⟩⟩
  have tree : Js_phalanx_tables_d Z a s (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) (U 7) (U 8) (U 9) := by
    refine ⟨order, family.root, ?_, models, nodeDomain 2 (fun row => row.tree.model_domain),
      un.map_function_l Z family, (fun _ _ _ => mapOrder), ?_, moves,
      successorDomain 4 (fun i => i = a ∨ M.mem a i) (fun row => row.tree.move_domain),
      applied, ?_, degrees, nodeDomain 6 (fun row => row.tree.degree_domain), nus, nuDomain,
      lambdas, lambdaDomain, ?_, ?_⟩
    · intro i j jr ij
      obtain_dep ⟨n, r, v, nr, code, _⟩ := family.covers a family.root
      exact (un.entries_l 1).mpr ⟨n, r, v, nr, code, (family.row_l Z nr code).tree.root_order i j jr ij⟩
    · intro i j f r edge rt ir rj
      obtain_dep ⟨n, u, v, nu, code, old⟩ := un.maps_l.mp edge
      have witness := family.row_l Z nu code
      have cut := (un.restriction nu code).tables
      have jv := (witness.tree.order.bound i j (witness.tree.map_order i j f old)).2
      have oldRJ := (cut.order r j).mpr ⟨rj, jv⟩
      have rv := (witness.tree.order.bound r j oldRJ).1
      exact witness.tree.map_root i j f r old rt ((cut.order i r).mpr ⟨ir, rv⟩) oldRJ
    · intro j c jc
      obtain_dep ⟨n, r, v, nr, code, row⟩ := (un.entries_l 5).mp jc
      have witness := family.row_l Z nr code
      obtain ⟨jv, ja⟩ := witness.tree.applied_bound j c row
      exact ⟨witness.bounded j jv, ja⟩
    · intro i hi
      obtain_dep ⟨v, n, r, nr, code, old⟩ := (un.member 9 i).mp hi
      have witness := family.row_l Z nr code
      obtain ⟨iv, ai⟩ := witness.tree.drop_bound i old
      exact ⟨witness.bounded i iv, ai⟩
    · intro i j f r edge rd ir rj
      obtain_dep ⟨n, u, v, nu, code, old⟩ := un.maps_l.mp edge
      have witness := family.row_l Z nu code
      have cut := (un.restriction nu code).tables
      have jv := (witness.tree.order.bound i j (witness.tree.map_order i j f old)).2
      have oldRJ := (cut.order r j).mpr ⟨rj, jv⟩
      have rv := (witness.tree.order.bound r j oldRJ).1
      exact witness.tree.map_drop i j f r old ((cut.drop r).mpr ⟨rd, rv⟩)
        ((cut.order i r).mpr ⟨ir, rv⟩) oldRJ
  have maps : Js_phalanx_actual_maps_d Z ω a (U 1) (U 2) (U 3) (U 9) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain_dep ⟨n, r, v, nr, code, _⟩ := family.covers a family.root
      exact (family.row_l Z nr code).maps.omega
    · intro i j f c X R d Y S edge ic jd ce de
      obtain_dep ⟨n, r, v, nr, code, old⟩ := un.maps_l.mp edge
      have witness := family.row_l Z nr code
      have cut := (un.restriction nr code).tables
      obtain ⟨iv, jv⟩ := witness.tree.order.bound i j (witness.tree.map_order i j f old)
      exact witness.maps.typed i j f c X R d Y S old ((cut.model i c).mpr ⟨iv, ic⟩)
        ((cut.model j d).mpr ⟨jv, jd⟩) ce de
    · intro i j ij clean
      obtain_dep ⟨n, r, v, nr, code, old⟩ := (un.entries_l 1).mp ij
      have witness := family.row_l Z nr code
      have cut := (un.restriction nr code).tables
      obtain_dep ⟨f, map⟩ := witness.maps.available i j old (by
        intro t it tj different blocked
        apply clean t ((cut.order i t).mp it).1 ((cut.order t j).mp tj).1 different
        exact blocked.imp_right (fun h => h.imp_right (fun td => ((cut.drop t).mp td).1)))
      exact ⟨f, un.maps_l.mpr ⟨n, r, v, nr, code, map⟩⟩
    · intro i j k f g h ij jk ik x y z xy yz
      obtain_dep ⟨n, r, v, nr, code, oldJK⟩ := un.maps_l.mp jk
      have witness := family.row_l Z nr code
      have cut := (un.restriction nr code).tables
      obtain ⟨jv, kv⟩ := witness.tree.order.bound j k (witness.tree.map_order j k g oldJK)
      exact witness.maps.commute i j k f g h ((cut.map i j f).mpr ⟨jv, ij⟩) oldJK
        ((cut.map i k h).mpr ⟨kv, ik⟩) x y z xy yz
  have literal i c (ic : Rd_entry_d i c (U 2)) : It_mem_d (kp_pair_l (ZF.modelsKP Z)) c := by
    obtain_dep ⟨n, r, v, nr, code, row⟩ := (un.entries_l 2).mp ic
    exact (family.row_l Z nr code).literal i c row
  have keys r f (rf : Rd_entry_d r f (U 3)) : ∃ i j, KPair_d M r i j := by
    obtain_dep ⟨n, u, v, nu, code, row⟩ := (un.entries_l 3).mp rf
    exact (family.row_l Z nu code).map_keys r f row
  have bound : M.MemberSubset (U 0) s := by
    rw [un.length]
    exact fun _ hx => hx
  have originalTree : Js_phalanx_tables_d Z a (U 0) (U 1) (U 2) (U 3) (U 4) (U 5)
      (U 6) (U 7) (U 8) (U 9) := by
    rw [un.length]
    exact tree
  have originalPredicates : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) (U 10) (U 0) := by
    rw [un.length]
    exact ⟨family.ordinal, predicates, nodeDomain 10 (fun row => row.predicates.2.2)⟩
  exact ⟨bound, originalTree, maps, keys, literal, originalPredicates⟩

/-- 构造同时带逐列回读和原树数据的并。分支所用的树序就是这张并表的树序。 -/
theoremₛ Js_cover_prefix_family_d.certified_union_l {ω a s F : M.Domain}
    (family : Js_cover_prefix_family_d Z ω a s F) :
    ∃ U : Fin 11 → M.Domain, Js_cover_prefix_union_d F s U ∧ Js_cover_tree_row_d Z ω a s U := by
  obtain_dep ⟨U, un⟩ := family.union_l Z
  exact ⟨U, un, un.certify_l Z family⟩

/-- 原枝上的谓词相容性可逐个旧前缀验证。该相容性和并表的源数据
    直接进入同一规范极限，保留原操作、实际施加初段及交换点。 -/
theoremₛ Js_cover_prefix_union_d.extend_limit_l
    {ω a s F b Δ Ebar τ V : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) (family : Js_cover_prefix_family_d Z ω a s F)
    (k : M.Domain) (limit : M.IsLimitOrdinal s) (branch : It_branch_d s (U 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (wellFounded : ∀ B J X p H R q C W,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (U 1) (U 9) i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (U 1)) →
      It_system_d B J (U 2) (U 3) X p H R → Di_limit_d X p H R q C W → Di_classes_d X H q → Wf_rel_d C W)
    (oldCoherent : ∀ {n r i j f x y : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r →
      Js_phalanx_limit_index_d a b (U 1) (U 9) i → Js_phalanx_limit_index_d a b (U 1) (U 9) j →
      It_map_d (v 3) i j f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ Js_cover_stage_mark_d (v 10) j y))
    (oτ : M.IsOrdinal τ) (reflected : Ja_value_d Ebar τ V)
    (anchors : ∀ x, M.mem x V → ∃ i A, Js_phalanx_limit_index_d a b (U 1) (U 9) i ∧
      M.mem x A ∧ M.TransitiveSet A ∧
      (∀ y, M.mem y A → (Js_cover_stage_mark_d (U 10) i y ↔ M.mem y Ebar)) ∧
      (∀ j f, Js_phalanx_limit_index_d a b (U 1) (U 9) j → It_map_d (U 3) i j f →
        ∀ y, M.mem y A → Rd_entry_d y y f)) :
    ∃ β T' Q' G' Degree' F' d Y S A C,
      M.SuccessorOf β s ∧ Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9) ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9) ∧ It_limit_d T' Q' G' s ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F' β ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (U 2) ∨ i = s ∧ c = d) ∧
      (∀ i B, Rd_entry_d i B F' ↔ Rd_entry_d i B (U 10) ∨ i = s ∧ B = A) ∧
      (∀ i f x y, M.mem i s → It_map_d G' i s f → Rd_entry_d x y f →
        (Js_cover_stage_mark_d (U 10) i x ↔ M.mem y A)) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ M.MemberSubset V Y ∧
      Ja_value_d A τ V ∧ Ra_cut_d A V C ∧ Ra_cut_d Ebar V C := by
  have certified := un.certify_l Z family
  have tree := certified.tree
  have predicates := certified.predicates
  rw [un.length] at tree predicates
  refine js_phalanx_cover_extend_limit_l Z k tree certified.maps limit branch finite readDrop
    certified.literal wellFounded predicates ?_ oτ reflected anchors
  intro i j f x y hi hj edge xy
  obtain_dep ⟨n, r, v, nr, code, old⟩ := un.maps_l.mp edge
  have row := family.row_l Z nr code
  obtain ⟨iv, jv⟩ := row.tree.order.bound i j (row.tree.map_order i j f old)
  have cut := (un.restriction nr code).predicates
  have marked t z (tv : M.mem t (v 0)) :
      Js_cover_stage_mark_d (U 10) t z ↔ Js_cover_stage_mark_d (v 10) t z := by
    exact ⟨fun ⟨B, tB, zB⟩ => ⟨B, (cut t B).mpr ⟨tv, tB⟩, zB⟩,
      fun ⟨B, tB, zB⟩ => ⟨B, ((cut t B).mp tB).2, zB⟩⟩
  exact (marked i x iv).trans ((oldCoherent nr code hi hj old xy).trans (marked j y jv).symm)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
