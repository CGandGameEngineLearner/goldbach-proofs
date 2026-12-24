import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTail

/-! # 同一极限结点的共尾锥和高度

将原极限代表沿原过渡图移到有限下降之后。尾段的实际锥保留原入腿，
从而在原极限的同一传递载体应用 Jensen–Steel 4.8 的正则性反证。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在原共尾尾段上限制原过渡表，并将原极限入腿收集为集合图。
    原代表的极限值经一次实际过渡保持，故该图仍覆盖同一极限载体。 -/
theoremₛ js_phalanx_limit_tail_cone_l
    {ω a α T Q G E A K N L D s d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∃ Δ, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s T ∧ M.mem i D)
    (coverage : It_limit_d T Q G s)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d s d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) :
    ∃ H B F P, M.MemberSubset H s ∧
      (∀ i, M.mem i s → ∃ j, M.mem j H ∧ M.mem i j) ∧
      Di_order_d H B ∧
      (∀ i j, Rd_entry_d i j B ↔ M.mem i H ∧ M.mem j H ∧ Rd_entry_d i j T) ∧
      (∀ i j f, It_map_d F i j f ↔ Rd_entry_d i j B ∧ It_map_d G i j f) ∧
      (∀ i j, Rd_entry_d i j B → ∃ f, It_map_d F i j f) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω H Q F d Y S P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i H ∧ It_map_d G i s f) ∧
      ∀ {i j f g x y}, Rd_entry_d i j B → Rd_entry_d i f P → Rd_entry_d j g P →
        Rd_entry_d x y f → ∃ z, Rd_entry_d z y g := by
  obtain_dep ⟨Δ, finite, readDrop⟩ := finiteDrops
  have noDrop : ¬ M.mem s D := by
    intro h
    obtain_dep ⟨i, step⟩ := dropSteps s h
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  obtain_dep ⟨H, B, readH, order, readB, cofinal, available⟩ :=
    js_phalanx_limit_tail_l Z tree maps hs ha limit finite readDrop noDrop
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
    obtain_dep ⟨f, hf⟩ := available i j hi ((readB i j).mp ij).2.2 ((readH j).mp hj).2.1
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
  refine ⟨H, B, F, P, inside, cofinal, order, readB, readF, transition, ?_, readP, ?_⟩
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

variable (C : M.Models ZFC)

/-- 极限高度归纳的实际分支，从同一行的编码读出载体的序数部分。
    第一分量可直接用于原多根高度归纳的极限回调。 -/
theoremₛ js_phalanx_limit_tail_height_le_l
    {ω Ω a α T Q G E A K N L D s d Y S : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l C) a α T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l C) ω a T Q G D)
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Ω) (short : M.mem s Ω)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∃ Δ, Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s T ∧ M.mem i D)
    (coverage : It_limit_d T Q G s)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c)
    (earlier : ∀ i c X R, M.mem i s → Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X)
    (row : Rd_entry_d s d Q) (tag : KPair_d M d Y S) :
    (¬ M.mem Ω Y) ∧ ∃ δ, M.IsOrdinal δ ∧ M.MemberSubset δ Ω ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  obtain_dep ⟨Y₀, S₀, target, trans⟩ := literal s d row
  obtain ⟨eY, eS⟩ := kpair_injective_l M target.1.1 tag
  subst Y₀ S₀
  obtain_dep ⟨U, Q', G', E', A', K', N', L', D', prefixTree, cut⟩ := tree.prefix_l (ZFC.models_zf_l C) hs ha
  obtain_dep ⟨H, B, F, P, inside, _, _, readB, _, _, cone, legs, move⟩ :=
    js_phalanx_limit_tail_cone_l (ZFC.models_zf_l C) tree maps hs ha limit dropSteps finiteDrops coverage literal row target
  have branch i (hi : M.mem i H) : Rd_entry_d i s T := by
    obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
    exact tree.map_order i s f ((legs i f).mp hf).2
  have chain i j (hi : M.mem i H) (hj : M.mem j H) : Rd_entry_d i j U ∨ Rd_entry_d j i U := by
    rcases tree.order.chain i j s (branch i hi) (branch j hj) with ij | ji
    · exact Or.inl ((cut.order i j).mpr ⟨ij, inside j hj⟩)
    · exact Or.inr ((cut.order j i).mpr ⟨ji, inside i hi⟩)
  have source i (hi : M.mem i H) : ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (tree.order.ordinal.transitive s hs i (inside i hi))
    obtain_dep ⟨X, R, model, _⟩ := literal i c ic
    exact ⟨c, X, R, ic, model.1⟩
  have noΩ : ¬ M.mem Ω Y := by
    refine js_phalanx_directed_cone_ordinal_height_le_l C maps.omega wΩ regular short
      prefixTree.order inside chain cone target trans source ?_ ?_
    · intro i j f g x y ij hf hg xy
      have hi := (cone.domain i).mpr ⟨f, hf⟩
      have hj := (cone.domain j).mpr ⟨g, hg⟩
      exact move ((readB i j).mpr ⟨hi, hj, ((cut.order i j).mp ij).1⟩) hf hg xy
    · intro i c X R hi ic model
      obtain_dep ⟨X₀, R₀, native, tx⟩ := literal i c ic
      obtain ⟨ex, er⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) native.1 model
      subst X₀ R₀
      exact ⟨native, tx, earlier i c X R (inside i hi) ic model.1⟩
  obtain_dep ⟨δ, od, height⟩ := KP.ordinal_part_l (ZF.modelsKP (ZFC.models_zf_l C)) trans
  refine ⟨noΩ, δ, od, ?_, height⟩
  intro x hx
  obtain ⟨xY, ox⟩ := (height x).mp hx
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) ox regular.isCardinal.1 with eq | below | above
  · exact (noΩ (eq ▸ xY)).elim
  · exact below
  · exact (noΩ (trans x xY Ω above)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
