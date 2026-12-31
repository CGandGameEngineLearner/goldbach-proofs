import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActualMergeConeBranch
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveLimitComparisonWF
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxDirectedLimitHeight
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_actual_cone_compose_restrictions_l
    {v u w : Fin 11 → M.Domain}
    (vu : Js_cover_tree_restriction_d v u) (uw : Js_cover_tree_restriction_d u w)
    (inside : M.MemberSubset (v 0) (u 0)) : Js_cover_tree_restriction_d v w := by
  have left {P A B : Prop} (h : A → B) : (A ∧ B ∧ P) ↔ A ∧ P :=
    ⟨fun x => ⟨x.1, x.2.2⟩, fun x => ⟨x.1, h x.1, x.2⟩⟩
  have right {P A B : Prop} (h : A → B) : ((P ∧ B) ∧ A) ↔ P ∧ A :=
    ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, h x.2⟩, x.2⟩⟩
  have step i (h : ∃ j, M.mem j (v 0) ∧ M.SuccessorOf j i) :
      ∃ j, M.mem j (u 0) ∧ M.SuccessorOf j i := by
    obtain_dep ⟨j, hj, next⟩ := h
    exact ⟨j, inside j hj, next⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    rw [vu.tables.order, uw.tables.order]
    exact right (inside j)
  · intro i c
    rw [vu.tables.model, uw.tables.model]
    exact left (inside i)
  · intro i j f
    rw [vu.tables.map, uw.tables.map]
    exact left (inside j)
  · intro i p
    rw [vu.tables.move, uw.tables.move]
    exact left (step i)
  · intro i x
    rw [vu.tables.applied, uw.tables.applied]
    exact left (inside i)
  · intro i n
    rw [vu.tables.degree, uw.tables.degree]
    exact left (inside i)
  · intro i n
    rw [vu.tables.nu, uw.tables.nu]
    exact left (step i)
  · intro i n
    rw [vu.tables.lambda, uw.tables.lambda]
    exact left (step i)
  · intro i
    rw [vu.tables.drop, uw.tables.drop]
    exact right (inside i)
  · intro i A
    rw [vu.predicates, uw.predicates]
    exact left (inside i)

theoremₛ js_cover_actual_merge_drop_prefix_readback_l
    {ω a δ F B W β : M.Domain} {u U U' : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (ambient : Js_cover_tree_row_d Z ω a β U')
    (lengthEq : U' 0 = β)
    (cutUU' : Js_cover_tree_restriction_d U U')
    (next : M.SuccessorOf β δ) (limit : M.IsLimitOrdinal δ)
    (dropSteps : ∀ i, M.mem i (U' 9) → ∃ j, M.SuccessorOf i j)
    (q : M.Domain) (hqDrop : M.mem q (U' 9)) :
    ∃ n r v, Rd_entry_d n r F ∧ Rt_tuple_d v r ∧
      Js_cover_tree_restriction_d v U' ∧ M.mem q (v 0) ∧ M.mem q (v 9) := by
  have hqβ : M.mem q β := lengthEq ▸ (ambient.tree.drop_bound q hqDrop).1
  have hqδ : M.mem q δ := by
    rcases (next q).mp hqβ with hqδ | same
    · exact hqδ
    · have eq : q = δ := Z.1.eq_of_same_members q δ same
      subst q
      obtain_dep ⟨j, step⟩ := dropSteps δ hqDrop
      exact (it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit).elim
  have hqU0 : M.mem q (U 0) := by
    rw [un.length]
    exact hqδ
  have hqU9 : M.mem q (U 9) := (cutUU'.tables.drop q).mpr ⟨hqDrop, hqU0⟩
  obtain_dep ⟨v, n, r, nr, code, hqv⟩ := (un.member 9 q).mp hqU9
  have rowV := source.family.row_cut_l Z nr code
  have hqv0 : M.mem q (v 0) := (rowV.row.tree.drop_bound q hqv).1
  have subVU : M.MemberSubset (v 0) (U 0) := by
    rw [un.length]
    exact rowV.row.bounded
  exact ⟨n, r, v, nr, code,
    js_cover_actual_cone_compose_restrictions_l (un.restriction nr code) cutUU' subVU,
    hqv0, hqv⟩

theoremₛ js_phalanx_limit_tail_cone_of_readback_l
    {ω a α T Q G E Applied Degree N L D s Δ H B d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hs : M.mem s α) (limit : M.IsLimitOrdinal s)
    (readH : ∀ i, M.mem i H ↔ M.mem i s ∧ Rd_entry_d i s T ∧
      M.mem a i ∧ M.MemberSubset Δ i)
    (order : Di_order_d H B)
    (readB : ∀ i j, Rd_entry_d i j B ↔ M.mem i H ∧ M.mem j H ∧ Rd_entry_d i j T)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j H ∧ M.mem i j)
    (available : ∀ i j, M.mem i H → Rd_entry_d i j T → Rd_entry_d j s T →
      ∃ f, It_map_d G i j f)
    (coverage : It_limit_d T Q G s)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d s d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) :
    ∃ F P, M.MemberSubset H s ∧
      (∀ i j f, It_map_d F i j f ↔ Rd_entry_d i j B ∧ It_map_d G i j f) ∧
      (∀ i j, Rd_entry_d i j B → ∃ f, It_map_d F i j f) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω H Q F d Y S P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i H ∧ It_map_d G i s f) ∧
      ∀ {i j f g x y}, Rd_entry_d i j B → Rd_entry_d i f P → Rd_entry_d j g P →
        Rd_entry_d x y f → ∃ z, Rd_entry_d z y g := by
  have inside : M.MemberSubset H s := fun i hi => ((readH i).mp hi).1
  obtainₛ F, restrict := ⟪G ↾ B⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readF i j f : It_map_d F i j f ↔ Rd_entry_d i j B ∧ It_map_d G i j f := by
    constructor
    · rintro ⟨p, pair, pf⟩
      obtain ⟨pB, old⟩ := (restrict.2 p f).mp pf
      exact ⟨⟨p, pair, pB⟩, ⟨p, pair, old⟩⟩
    · rintro ⟨⟨p, pair, pB⟩, ⟨q, tag, old⟩⟩
      exact ⟨q, tag, (restrict.2 q f).mpr ⟨kpair_unique_l M Z.1 pair tag ▸ pB, old⟩⟩
  have transition i j (ij : Rd_entry_d i j B) : ∃ f, It_map_d F i j f := by
    obtain ⟨hi, hj⟩ := order.bound i j ij
    obtain_dep ⟨f, hf⟩ :=
      available i j hi ((readB i j).mp ij).2.2 ((readH j).mp hj).2.1
    exact ⟨f, (readF i j f).mpr ⟨ij, hf⟩⟩
  obtainₛ _R, _range, P, pf, readP := ⟪i ∈ H ↦ f | It_map_d(G, i, s, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    exact available i s hi ((readH i).mp hi).2.1 (tree.order.refl s hs)
  case unique =>
    intro i _ f g hf hg
    obtain_dep ⟨p, pair, pf⟩ := hf
    obtain_dep ⟨q, tag, qg⟩ := hg
    exact tree.maps.2 p f g pf (kpair_unique_l M Z.1 tag pair ▸ qg)
  have stage i (hi : M.mem i s) : ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (tree.order.ordinal.transitive s hs i hi)
    obtain_dep ⟨X, R, source, _⟩ := literal i c ic
    exact ⟨c, X, R, ic, source.1⟩
  have advance {i j f g k x y} (hi : M.mem i s) (hj : M.mem j s)
      (hf : It_map_d G i s f) (hg : It_map_d G j s g) (hk : It_map_d G i j k)
      (xy : Rd_entry_d x y f) : ∃ z, Rd_entry_d x z k ∧ Rd_entry_d z y g := by
    obtain_dep ⟨c, X, R, ic, source⟩ := stage i hi
    obtain_dep ⟨b, W, V, jb, middle⟩ := stage j hj
    have first := (maps.typed i s f c X R d Y S hf ic row source target.1).1.1
    have last := (maps.typed j s g b W V d Y S hg jb row middle target.1).1.1
    have step := (maps.typed i j k c X R b W V hk ic jb source middle).1.1
    obtain_dep ⟨z, hz, xz⟩ := step.2.2 x (first.input_mem_of_pairMember xy)
    obtain_dep ⟨v, _, zv⟩ := last.2.2 z hz
    have eq := first.1.2 x v y (maps.commute i j s k g f hk hg hf x z v xz zv) xy
    exact ⟨z, xz, eq ▸ zv⟩
  have cover y (hy : M.mem y Y) : ∃ j g z, Rd_entry_d j g P ∧ Rd_entry_d z y g := by
    obtain_dep ⟨i, hi, isEdge, f, hf, x, xy⟩ := coverage d Y S row target.1.1 y hy
    obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
    have js := ((readH j).mp hj).2.1
    have ijEdge : Rd_entry_d i j T := by
      rcases tree.order.chain i j s isEdge js with edge | edge
      · exact edge
      · rcases tree.order.forward j i edge with eq | ji
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ ij)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j ((limit.1.mem (inside j hj)).transitive i ij j ji)).elim
    obtain_dep ⟨k, hk⟩ := maps.available i j ijEdge (by
      intro r ir rj different blocked
      have rs := tree.order.trans r j s rj js
      rcases blocked with ra | eq | drop
      · exact different (tree.map_root i s f r hf (Or.inl ra) ir rs).symm
      · exact different (tree.map_root i s f r hf (Or.inr eq) ir rs).symm
      · exact different (tree.map_drop i s f r hf drop ir rs))
    obtain_dep ⟨g, jg⟩ := (pf.2.1 j).mp hj
    obtain_dep ⟨z, _, zy⟩ := advance hi (inside j hj) hf ((readP j g).mp jg).2 hk xy
    exact ⟨j, g, z, jg, zy⟩
  refine ⟨F, P, inside, readF, transition, ?_, readP, ?_⟩
  · refine ⟨⟨target.1, pf.1, pf.2.1, ?_, ?_⟩, cover⟩
    · intro i f c X R hf ic source
      exact maps.typed i s f c X R d Y S ((readP i f).mp hf).2 ic row source target.1
    · intro i j k f g hk hf hg x z y xz zy
      exact maps.commute i j s k g f ((readF i j k).mp hk).2
        ((readP j g).mp hg).2 ((readP i f).mp hf).2 x z y xz zy
  · intro i j f g x y ij hf hg xy
    obtain ⟨hi, oldF⟩ := (readP i f).mp hf
    obtain ⟨hj, oldG⟩ := (readP j g).mp hg
    obtain_dep ⟨k, hk⟩ := transition i j ij
    obtain_dep ⟨z, _, zy⟩ := advance (inside i hi) (inside j hj) oldF oldG ((readF i j k).mp hk).2 xy
    exact ⟨z, zy⟩

theoremₛ js_cover_actual_merge_stable_tail_cone_no_drop_l
    {ω a δ F B W Δ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (wellFounded : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B J X p H R q C V,
        (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (U 1) (U 9) i) →
        (∀ i j, Rd_entry_d i j J ↔
          M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (U 1)) →
        It_system_d B J (U 2) (U 3) X p H R →
        Di_limit_d X p H R q C V → Di_classes_d X H q → Wf_rel_d C V)
    (k : M.Domain)
    (dropSteps : ∀ i, M.mem i (U 9) → ∃ j, M.SuccessorOf i j) :
    ∃ β T' Q' G' Degree' d Y S b H Btail F P,
      M.SuccessorOf β δ ∧
      Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9) ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9) ∧
      It_limit_d T' Q' G' δ ∧
      (∀ i j, Rd_entry_d i j T' ↔
        Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (U 2) ∨ i = δ ∧ c = d) ∧
      It_branch_d δ (U 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      (∀ i, M.mem i H ↔ M.mem i δ ∧ Rd_entry_d i δ T' ∧
        M.mem a i ∧ M.MemberSubset Δ i) ∧
      Di_order_d H Btail ∧
      (∀ i j, Rd_entry_d i j Btail ↔ M.mem i H ∧ M.mem j H ∧ Rd_entry_d i j T') ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j H ∧ M.mem i j) ∧
      (∀ i, M.mem i H → ¬ M.mem i (U 9)) ∧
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
  obtain_dep ⟨b, branch, readBranchB⟩ := source.union_readback_l Z un
  have family := source.family.to_cover_prefix_family_l Z
  have certified := un.certify_l Z family
  have tree := certified.tree
  have maps := certified.maps
  rw [un.length] at tree
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, d, Y, S, _, _, _,
      readLimitB, _, _, _, _, collapse, target, cone, _, _, _⟩ :=
    js_phalanx_construct_limit_l Z tree maps limit branch finite
      (readDrop b branch readBranchB) certified.literal (wellFounded b branch readBranchB)
  obtain_dep ⟨β, T', Q', G', Degree', _, next, newTree, newMaps, cover,
      readT, readQ, _, _, _, _⟩ :=
    js_phalanx_merge_limit_with_keys_l Z (k := k) tree maps limit branch readLimitB cone
  have tailReadDrop (i : M.Domain) :
      M.mem i Δ ↔ M.mem i δ ∧ Rd_entry_d i δ T' ∧ M.mem i (U 9) := by
    constructor
    · intro hi
      have recorded := (readDrop b branch readBranchB i).mp hi
      exact ⟨branch.subset i recorded.1,
        (readT i δ).mpr (Or.inr ⟨rfl, Or.inr recorded.1⟩), recorded.2⟩
    · rintro ⟨hiδ, hiEdge, hiDrop⟩
      have hiBranch : M.mem i b := by
        rcases (readT i δ).mp hiEdge with old | ⟨_, eq | hiBranch⟩
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound i δ old).2).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hiδ)).elim
        · exact hiBranch
      exact (readDrop b branch readBranchB i).mpr ⟨hiBranch, hiDrop⟩
  have noDrop : ¬ M.mem δ (U 9) := by
    intro hd
    obtain_dep ⟨j, step⟩ := dropSteps δ hd
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  have hs : M.mem δ β := next.predecessor_mem
  have ha : M.mem a δ := source.family.root
  obtain_dep ⟨H, Btail, readH, order, readBtail, cofinal, available⟩ :=
    js_phalanx_limit_tail_l Z newTree newMaps hs ha limit finite tailReadDrop noDrop
  have literalMerged : ∀ i c, Rd_entry_d i c Q' → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c := by
    intro i c hc
    rcases (readQ i c).mp hc with old | ⟨rfl, rfl⟩
    · exact certified.literal i c old
    · exact ⟨Y, S, target, collapse.transitive⟩
  have row : Rd_entry_d δ d Q' := (readQ δ d).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain_dep ⟨F, P, inside, readF, transition, tailCone, legs, move⟩ :=
    js_phalanx_limit_tail_cone_of_readback_l Z newTree newMaps hs limit readH order
      readBtail cofinal available cover literalMerged row target
  have tailNoDrop (i : M.Domain) (hi : M.mem i H) : ¬ M.mem i (U 9) := by
    intro hd
    have recorded := ((readH i).mp hi)
    have hiΔ : M.mem i Δ :=
      (tailReadDrop i).mpr ⟨recorded.1, recorded.2.1, hd⟩
    exact KP.mem_irrefl_d (ZF.modelsKP Z) i (recorded.2.2.2 i hiΔ)
  have typedLegs (i : M.Domain) (hi : M.mem i H) :
      ∃ model X R incoming : M.Domain, Rd_entry_d i model Q' ∧
        It_map_d G' i δ incoming ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) model X R ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming := by
    have hiδ := inside i hi
    have hiβ : M.mem i β := newTree.order.ordinal.transitive δ hs i hiδ
    obtain_dep ⟨model, im⟩ := (newTree.model_domain i).mp hiβ
    obtain_dep ⟨X, R, modelProof, _⟩ := literalMerged i model im
    obtain_dep ⟨incoming, hIncoming⟩ :=
      available i δ hi ((readH i).mp hi).2.1 (newTree.order.refl δ hs)
    exact ⟨model, X, R, incoming, im, hIncoming, modelProof,
      newMaps.typed i δ incoming model X R d Y S hIncoming im row modelProof.1 target.1⟩
  exact ⟨β, T', Q', G', Degree', d, Y, S, b, H, Btail, F, P,
    next, newTree, newMaps, cover, readT, readQ, branch, readBranchB, readH, order, readBtail, cofinal,
    tailNoDrop, readF, transition, tailCone, legs, move, typedLegs, target,
    collapse.transitive, inside⟩

section

variable (C : M.Models ZFC)

theoremₛ js_cover_actual_cone_stable_tail_height_le_l
    {ω Ω a δ F B W Δ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d (ZFC.models_zf_l C) ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (wellFounded : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B J X p H R q C V,
        (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (U 1) (U 9) i) →
        (∀ i j, Rd_entry_d i j J ↔
          M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (U 1)) →
        It_system_d B J (U 2) (U 3) X p H R →
        Di_limit_d X p H R q C V → Di_classes_d X H q → Wf_rel_d C V)
    (k : M.Domain)
    (dropSteps : ∀ i, M.mem i (U 9) → ∃ j, M.SuccessorOf i j)
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Ω)
    (heightBound : ∀ β, M.SuccessorOf β δ → M.mem β Ω)
    (earlier : ∀ i c X R, M.mem i δ → Rd_entry_d i c (U 2) →
      Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R → Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R ∧ M.TransitiveSet X ∧ ¬ M.mem Ω X) :
    ∃ β d Y S, M.SuccessorOf β δ ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y S ∧ ¬ M.mem Ω Y := by
  obtain_dep ⟨β, T', Q', G', _, d, Y, S, _, H, Btail, F, P,
      next, newTree, newMaps, _, _, readQ, _, _, readH, _, readBtail, _, _, _, _,
      tailCone, legs, move, typedLegs, target, transY, inside⟩ :=
    js_cover_actual_merge_stable_tail_cone_no_drop_l (ZFC.models_zf_l C)
      source un limit finite readDrop wellFounded k dropSteps
  have insideβ : M.MemberSubset H β := fun i hi =>
    newTree.order.ordinal.transitive δ next.predecessor_mem i (inside i hi)
  have edgeTop (i : M.Domain) (hi : M.mem i H) : Rd_entry_d i δ T' :=
    ((readH i).mp hi).2.1
  have chain (i j : M.Domain) (hi : M.mem i H) (hj : M.mem j H) :
      Rd_entry_d i j T' ∨ Rd_entry_d j i T' :=
    newTree.order.chain i j δ (edgeTop i hi) (edgeTop j hj)
  have models (i : M.Domain) (hi : M.mem i H) :
      ∃ c X R, Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R := by
    obtain_dep ⟨c, X, R, _, hc, _, model, _⟩ := typedLegs i hi
    exact ⟨c, X, R, hc, model.1⟩
  have earlierMerged (i c X R : M.Domain) (hi : M.mem i H)
      (hc : Rd_entry_d i c Q') (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R) :
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R ∧ M.TransitiveSet X ∧ ¬ M.mem Ω X := by
    have hiδ := inside i hi
    have old : Rd_entry_d i c (U 2) := by
      rcases (readQ i c).mp hc with old | ⟨eq, _⟩
      · exact old
      · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) δ (eq ▸ hiδ)).elim
    exact earlier i c X R hiδ old model
  have moveOnTree {i j f g x y} (ij : Rd_entry_d i j T')
      (hf : Rd_entry_d i f P) (hg : Rd_entry_d j g P) (xy : Rd_entry_d x y f) :
      ∃ z, Rd_entry_d z y g :=
    move ((readBtail i j).mpr ⟨((legs i f).mp hf).1, ((legs j g).mp hg).1, ij⟩)
      hf hg xy
  have noΩ : ¬ M.mem Ω Y :=
    js_phalanx_directed_cone_ordinal_height_le_l C newMaps.omega wΩ regular
      (heightBound β next) newTree.order insideβ chain tailCone target
      transY models moveOnTree earlierMerged
  exact ⟨β, d, Y, S, next, target, noΩ⟩

end

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
