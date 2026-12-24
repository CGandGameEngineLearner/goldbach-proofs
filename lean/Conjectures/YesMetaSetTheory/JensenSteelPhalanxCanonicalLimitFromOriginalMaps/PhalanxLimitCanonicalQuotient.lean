import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitFromOriginalMaps.PhalanxLimitLabelledSystem

/-! # 从原树构造极限商并核对原入腿

CMIP 6.6(4)、9.7 与 Jensen–Steel 4.8。有限下降之后重建标签系统及规范商。
把全枝上任意一条已有原入腿的值搬到所选共尾尾段。原结点满足直极限的覆盖
条件，恰好当且仅当由原入腿确定的商因子是到该结点的 Mostowski 坍塌。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 不另给标签系统、商呈示或入腿一致性证书。共尾尾段的规范商具有到原目标的
    实际关系嵌入，其复合逐值等于原入腿。与全尾的比较保留实际值而非抽象同构类型。 -/
theoremₛ js_phalanx_canonical_limit_from_maps_l
    {ω a α T Q G E Applied Degree N L D s Δ d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ i, M.mem i D → ∃ k, M.SuccessorOf i k)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s T ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d s d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (transitive : M.TransitiveSet Y) :
    ∃ B J U p H R r q C V e,
      (∀ i, M.mem i B ↔ M.mem i s ∧ Rd_entry_d i s T ∧ M.mem a i ∧ M.MemberSubset Δ i) ∧
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
      It_system_d B J Q G U p H R ∧ Di_limit_d U p H R q C V ∧ Di_classes_d U H q ∧ Fn0_d U Y r ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y ∧
      (∀ w y, Rd_entry_d w y r ↔ M.mem w U ∧ ∃ v, Rd_entry_d w v q ∧ Rd_entry_d v y e) ∧
      (∀ i f, M.mem i B → It_map_d G i s f → It_project_d r i f) ∧
      (∀ y, (∃ v, Rd_entry_d v y e) ↔ ∃ i f x, M.mem i s ∧ It_map_d G i s f ∧ Rd_entry_d x y f) ∧
      (It_limit_d T Q G s ↔ Wc_iso_d C V Y e) := by
  have noDrop : ¬ M.mem s D := by
    intro drop
    obtain_dep ⟨k, step⟩ := dropSteps s drop
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  obtain_dep ⟨B, J, readB, order, readJ, cofinal, available⟩ :=
    js_phalanx_limit_tail_l Z tree maps hs ha limit finite readDrop noDrop
  have inside : M.MemberSubset B s := fun i hi => ((readB i).mp hi).1
  have incoming i (hi : M.mem i B) : ∃ f, It_map_d G i s f :=
    available i s hi ((readB i).mp hi).2.1 (tree.order.refl s hs)
  obtain_dep ⟨U, p, H, R, r, system, value, projects, compatible, fiber⟩ :=
    js_phalanx_labelled_system_l Z tree maps hs literal row target.1 inside order readJ incoming
  obtain_dep ⟨q, C, V, quotient, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) system.system
  obtain_dep ⟨e, embedding, law, atom, _⟩ := di_factor_embedding_l Z
    (relation := fun x y => Rd_entry_d x y S) system.system quotient value compatible fiber
  have projection w y : Rd_entry_d w y r ↔ M.mem w U ∧ ∃ v, Rd_entry_d w v q ∧ Rd_entry_d v y e := by
    constructor
    · intro wy
      have hw := (value.bound_l wy).1
      obtain_dep ⟨v, _, wv⟩ := quotient.projection.2.1 w hw
      exact ⟨hw, v, wv, law w v y wv wy⟩
    · rintro ⟨hw, v, wv, vy⟩
      obtain_dep ⟨y', _, wy⟩ := value.2.1 w hw
      exact embedding.1.1.2 v y' y (law w v y' wv wy) vy ▸ wy
  have stage i (hi : M.mem i s) : ∃ c X W, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (tree.order.ordinal.transitive s hs i hi)
    obtain_dep ⟨X, W, source, _⟩ := literal i c ic
    exact ⟨c, X, W, ic, source.1⟩
  have liftFull {i f x y : M.Domain} (hi : M.mem i s) (fs : It_map_d G i s f)
      (xy : Rd_entry_d x y f) : ∃ u, Rd_entry_d u y r := by
    obtain_dep ⟨j, hj, ij⟩ := cofinal i hi
    have hjs := ((readB j).mp hj).2.1
    have isTree := tree.map_order i s f fs
    have ijTree : Rd_entry_d i j T := by
      rcases tree.order.chain i j s isTree hjs with forward | back
      · exact forward
      · rcases tree.order.forward j i back with equal | ji
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (equal ▸ ij)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem hi).transitive j ji i ij)).elim
    obtain_dep ⟨k, ik⟩ := maps.available i j ijTree (by
      intro h ih hj' different blocked
      have hs' := tree.order.trans h j s hj' hjs
      rcases blocked with root | root | drop
      · exact different (tree.map_root i s f h fs (Or.inl root) ih hs').symm
      · exact different (tree.map_root i s f h fs (Or.inr root) ih hs').symm
      · exact different (tree.map_drop i s f h fs drop ih hs'))
    obtain_dep ⟨g, gs⟩ := incoming j hj
    obtain_dep ⟨c, X, W, ic, source⟩ := stage i hi
    obtain_dep ⟨b, X', W', jb, middle⟩ := stage j (inside j hj)
    have first := (maps.typed i s f c X W d Y S fs ic row source target.1).1.1
    have last := (maps.typed j s g b X' W' d Y S gs jb row middle target.1).1.1
    have step := (maps.typed i j k c X W b X' W' ik ic jb source middle).1.1
    obtain_dep ⟨z, hz, xz⟩ := step.2.2 x (first.input_mem_of_pairMember xy)
    obtain_dep ⟨y', _, zy⟩ := last.2.2 z hz
    have same := first.1.2 x y' y (maps.commute i j s k g f ik gs fs x z y' xz zy) xy
    obtain_dep ⟨u, _, uy⟩ := ((projects j g hj gs).2 z y).mp (same ▸ zy)
    exact ⟨u, uy⟩
  have image y : (∃ v, Rd_entry_d v y e) ↔
      ∃ i f x, M.mem i s ∧ It_map_d G i s f ∧ Rd_entry_d x y f := by
    constructor
    · rintro ⟨v, vy⟩
      obtain_dep ⟨u, uv⟩ := (quotient.range v).mp (embedding.1.input_mem_of_pairMember vy)
      have hu := (quotient.projection.bound_l uv).1
      obtain_dep ⟨i, x, hi, label, _⟩ := (system.tags.nodes u).mp hu
      obtain_dep ⟨f, fs⟩ := incoming i hi
      have uy := (projection u y).mpr ⟨hu, v, uv, vy⟩
      exact ⟨i, f, x, inside i hi, fs, ((projects i f hi fs).2 x y).mpr ⟨u, label, uy⟩⟩
    · rintro ⟨i, f, x, hi, fs, xy⟩
      obtain_dep ⟨u, uy⟩ := liftFull hi fs xy
      exact ((projection u y).mp uy).2.imp (fun _ h => h.2)
  refine ⟨B, J, U, p, H, R, r, q, C, V, e, readB, readJ, system, quotient, classes,
    value, embedding, projection, projects, image, ⟨?_, ?_⟩⟩
  · intro coverage
    refine ⟨transitive, fn0_of_function_l (ZF.modelsKP Z) embedding.1, ?_, ?_, ?_⟩
    · intro y hy
      obtain_dep ⟨i, hi, _, f, fs, x, xy⟩ := coverage d Y S row target.1.1 y hy
      obtain_dep ⟨v, vy⟩ := (image y).mpr ⟨i, f, x, hi, fs, xy⟩
      exact ⟨v, embedding.1.input_mem_of_pairMember vy, vy⟩
    · intro v _ w _ y _ vy wy
      exact embedding.2 v w y vy wy
    · intro v _ w _ y hy z hz vy wz
      exact (atom v w y z vy wz).trans ((target.2 y z).trans
        ⟨fun h => h.2.2, fun h => ⟨hy, hz, h⟩⟩)
  · intro collapse c X W sc tag y hy
    have sameCode := tree.models.2 s c d sc row
    have originalTag : KPair_d M d X W := sameCode ▸ tag
    have sameCarrier := (kpair_injective_l M originalTag target.1.1).1
    obtain_dep ⟨v, _, vy⟩ := collapse.onto y (sameCarrier ▸ hy)
    obtain_dep ⟨i, f, x, hi, fs, xy⟩ := (image y).mp ⟨v, vy⟩
    exact ⟨i, hi, tree.map_order i s f fs, f, fs, x, xy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
