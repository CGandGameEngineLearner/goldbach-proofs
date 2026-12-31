import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCrossTreePrefixAgreement
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitFromOriginalMaps.PhalanxLimitLabelledSystem

/-! # Claim 5.4：共同策略极限处的原模型码和原入腿

同一共尾尾段上的旧代码和旧过渡图确定同一个标签商。各侧原树的覆盖
把这个商的两个入腿因子分别提升为传递坍塌。坍塌图的唯一性再比较原入腿。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在已由树序比较的两个结点中，序数方向决定树边的方向。 -/
private theoremₛ js_cover_common_limit_edge_l (Z : M.Models ZF)
    {α T i j : M.Domain} (order : It_order_d α T) (hi : M.mem i α)
    (comparable : Rd_entry_d i j T ∨ Rd_entry_d j i T)
    (above : i = j ∨ M.mem i j) : Rd_entry_d i j T := by
  rcases above with equal | ij
  · simpa only [← equal] using order.refl i hi
  rcases comparable with edge | reverse
  · exact edge
  · rcases order.forward j i reverse with same | ji
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (same ▸ ij)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((order.ordinal.mem hi).transitive j ji i ij)).elim

private theoremₛ js_cover_common_limit_tail_order_l (Z : M.Models ZF)
    {α T δ b B : M.Domain}
    (tree : It_order_d α T) (hδ : M.mem δ α)
    (branch : It_branch_d δ T b) (tail : M.MemberSubset B b) :
    ∃ J, Di_order_d B J ∧
      ∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => T, fun _ => T⟩
  obtain_dep ⟨J, restricted⟩ := rw_rel_exists_l (ZF.modelsKP Z) φ ρ B
  have read i j : Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T :=
    (restricted.entry_l (ZF.modelsKP Z)).trans (and_congr_right fun _ => and_congr_right fun _ =>
      readₛ rd_entry0_sat_l Z.1 ..)
  have refl i (hi : M.mem i B) : Rd_entry_d i i J :=
    (read i i).mpr ⟨hi, hi, tree.refl i (tree.ordinal.transitive δ hδ i (branch.subset i (tail i hi)))⟩
  refine ⟨J, ⟨refl, ?_, ?_, ?_⟩, read⟩
  · intro i j k ij jk
    obtain ⟨hi, _, ij'⟩ := (read i j).mp ij
    obtain ⟨_, hk, jk'⟩ := (read j k).mp jk
    exact (read i k).mpr ⟨hi, hk, tree.trans i j k ij' jk'⟩
  · intro i j ij
    exact ⟨((read i j).mp ij).1, ((read i j).mp ij).2.1⟩
  · intro i j hi hj
    rcases branch.chain i j (tail i hi) (tail j hj) with ij | ji
    · exact ⟨j, hj, (read i j).mpr ⟨hi, hj, ij⟩, refl j hj⟩
    · exact ⟨i, hi, refl i hi, (read j i).mpr ⟨hj, hi, ji⟩⟩

/-- 旧代码和旧箭头把上方代表值解释为同一标签系统上的锥。 -/
private theoremₛ js_cover_common_limit_relabel_l (Z : M.Models ZF)
    {B J Q G Q' G' U p H R U' p' H' R' Y S r : M.Domain}
    (lower : It_system_d B J Q G U p H R)
    (upper : It_system_d B J Q' G' U' p' H' R')
    (models : ∀ i c, M.mem i B → (Rd_entry_d i c Q ↔ Rd_entry_d i c Q'))
    (maps : ∀ i j f, M.mem i B → M.mem j B → (It_map_d G i j f ↔ It_map_d G' i j f))
    (value : Fn0_d U' Y r)
    (compatible : ∀ u v y z, Rd_entry_d u v H' → Rd_entry_d u y r → Rd_entry_d v z r → y = z)
    (fiber : ∀ u v i y z, Rd_entry_d u i p' → Rd_entry_d v i p' →
      Rd_entry_d u y r → Rd_entry_d v z r →
      (u = v ↔ y = z) ∧ (Rd_entry_d u v R' ↔ Rd_entry_d y z S)) :
    Fn0_d U Y r ∧
      (∀ u v y z, Rd_entry_d u v H → Rd_entry_d u y r → Rd_entry_d v z r → y = z) ∧
      ∀ u v i y z, Rd_entry_d u i p → Rd_entry_d v i p →
        Rd_entry_d u y r → Rd_entry_d v z r →
        (u = v ↔ y = z) ∧ (Rd_entry_d u v R ↔ Rd_entry_d y z S) := by
  have stage i x (hi : M.mem i B) : Ep_at_d Q i x ↔ Ep_at_d Q' i x := by
    constructor
    · rintro ⟨c, X, V, ic, pair, hx⟩
      exact ⟨c, X, V, (models i c hi).mp ic, pair, hx⟩
    · rintro ⟨c, X, V, ic, pair, hx⟩
      exact ⟨c, X, V, (models i c hi).mpr ic, pair, hx⟩
  have nodes : U = U' := by
    apply Z.1.eq_of_same_members U U'
    intro u
    constructor
    · intro hu
      obtain_dep ⟨i, x, hi, pair, hx⟩ := (lower.tags.nodes u).mp hu
      exact (upper.tags.nodes u).mpr ⟨i, x, hi, pair, (stage i x hi).mp hx⟩
    · intro hu
      obtain_dep ⟨i, x, hi, pair, hx⟩ := (upper.tags.nodes u).mp hu
      exact (lower.tags.nodes u).mpr ⟨i, x, hi, pair, (stage i x hi).mpr hx⟩
  subst U'
  refine ⟨value, ?_, ?_⟩
  · intro u v y z edge uy vz
    obtain ⟨hu, hv⟩ := lower.system.bound u v edge
    obtain_dep ⟨i, x, hi, pair, _⟩ := (lower.tags.nodes u).mp hu
    obtain_dep ⟨j, t, hj, tag, _⟩ := (lower.tags.nodes v).mp hv
    obtain_dep ⟨f, hf, xt⟩ := ((lower.arrows u v i j x t pair tag).mp edge).2.2
    have upperEdge := (upper.arrows u v i j x t pair tag).mpr
      ⟨hu, hv, f, (maps i j f hi hj).mp hf, xt⟩
    exact compatible u v y z upperEdge uy vz
  · intro u v i y z ui vi uy vz
    obtain ⟨hu, hi⟩ := lower.tags.projection.bound_l ui
    have hv := (lower.tags.projection.bound_l vi).1
    obtain_dep ⟨x, pair, _⟩ := lower.tags.label_l ui
    obtain_dep ⟨t, tag, _⟩ := lower.tags.label_l vi
    have both := fiber u v i y z
      ((upper.tags.index u i x pair).mpr hu) ((upper.tags.index v i t tag).mpr hv) uy vz
    have relation : Ep_rel_d Q i x t ↔ Ep_rel_d Q' i x t := by
      constructor
      · rintro ⟨c, X, V, ic, code, xt⟩
        exact ⟨c, X, V, (models i c hi).mp ic, code, xt⟩
      · rintro ⟨c, X, V, ic, code, xt⟩
        exact ⟨c, X, V, (models i c hi).mpr ic, code, xt⟩
    have transfer : Rd_entry_d u v R ↔ Rd_entry_d u v R' := by
      refine ⟨fun edge => ?_, fun edge => ?_⟩
      · exact (upper.tags.relation_l pair tag).mpr
          ⟨hu, hv, relation.mp ((lower.tags.relation_l pair tag).mp edge).2.2⟩
      · exact (lower.tags.relation_l pair tag).mpr
          ⟨hu, hv, relation.mpr ((upper.tags.relation_l pair tag).mp edge).2.2⟩
    exact ⟨both.1, transfer.trans both.2⟩

/-- 每个原覆盖见证沿原过渡图提升到给定共尾尾段。 -/
private theoremₛ js_cover_common_limit_tail_covers_l
    {ω a s δ B d Y S : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a s v)
    (inside : M.MemberSubset B δ)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ (i = j ∨ M.mem i j))
    (incoming : ∀ i, M.mem i B → ∃ f, It_map_d (v 3) i δ f)
    (row : Rd_entry_d δ d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (coverage : It_limit_d (v 1) (v 2) (v 3) δ) :
    ∀ y, M.mem y Y → ∃ j f x, M.mem j B ∧ It_map_d (v 3) j δ f ∧ Rd_entry_d x y f := by
  intro y hy
  obtain_dep ⟨i, hi, iTop, f, hf, x, xy⟩ := coverage d Y S row target.1.1 y hy
  obtain_dep ⟨j, hj, above⟩ := cofinal i hi
  obtain_dep ⟨g, hg⟩ := incoming j hj
  have tree := side.tree
  have jTop := tree.map_order j δ g hg
  have ij := js_cover_common_limit_edge_l Z tree.order (tree.order.bound i δ iTop).1
    (tree.order.chain i j δ iTop jTop) above
  obtain_dep ⟨k, hk⟩ := side.maps.available i j ij (by
    intro t it tj different blocker
    have tTop := tree.order.trans t j δ tj jTop
    rcases blocker with root | root | drop
    · exact different (tree.map_root i δ f t hf (Or.inl root) it tTop).symm
    · exact different (tree.map_root i δ f t hf (Or.inr root) it tTop).symm
    · exact different (tree.map_drop i δ f t hf drop it tTop))
  have stage (l : M.Domain) (hl : M.mem l δ) :
      ∃ c X R, Rd_entry_d l c (v 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R := by
    have hδ := (tree.order.bound i δ iTop).2
    obtain_dep ⟨c, lc⟩ := (tree.model_domain l).mp (tree.order.ordinal.transitive δ hδ l hl)
    obtain_dep ⟨X, R, model, _⟩ := side.literal l c lc
    exact ⟨c, X, R, lc, model.1⟩
  obtain_dep ⟨c, X, R, ic, source⟩ := stage i hi
  obtain_dep ⟨b, W, P, jb, middle⟩ := stage j (inside j hj)
  have first := (side.maps.typed i δ f c X R d Y S hf ic row source target.1).1.1
  have step := (side.maps.typed i j k c X R b W P hk ic jb source middle).1.1
  have last := (side.maps.typed j δ g b W P d Y S hg jb row middle target.1).1.1
  obtain_dep ⟨z, hz, xz⟩ := step.2.2 x (first.input_mem_of_pairMember xy)
  obtain_dep ⟨y', _, zy⟩ := last.2.2 z hz
  have same := first.1.2 x y' y (side.maps.commute i j δ k g f hk hg hf x z y' xz zy) xy
  exact ⟨j, g, z, hj, hg, same ▸ zy⟩

/-- 原极限入腿的像覆盖目标时，共享商的因子就是实际传递坍塌。 -/
private theoremₛ js_cover_common_limit_collapse_l
    {B J U p H R q C V Y S d r : M.Domain}
    (system : Di_system_d B J U p H R)
    (quotient : Di_limit_d U p H R q C V)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (transitive : M.TransitiveSet Y)
    (value : Fn0_d U Y r)
    (compatible : ∀ u v y z, Rd_entry_d u v H → Rd_entry_d u y r → Rd_entry_d v z r → y = z)
    (fiber : ∀ u v i y z, Rd_entry_d u i p → Rd_entry_d v i p →
      Rd_entry_d u y r → Rd_entry_d v z r →
      (u = v ↔ y = z) ∧ (Rd_entry_d u v R ↔ Rd_entry_d y z S))
    (ontoValue : ∀ y, M.mem y Y → ∃ u, Rd_entry_d u y r) :
    ∃ e, Wc_iso_d C V Y e ∧
      ∀ u y, Rd_entry_d u y r ↔ ∃ k, Rd_entry_d u k q ∧ Rd_entry_d k y e := by
  obtain_dep ⟨e, embedding, factor, atom, _⟩ := di_factor_embedding_l Z
    (relation := fun x y => Rd_entry_d x y S) system quotient value compatible fiber
  refine ⟨e, ⟨transitive, fn0_of_function_l (ZF.modelsKP Z) embedding.1, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain_dep ⟨u, uy⟩ := ontoValue y hy
    obtain_dep ⟨k, hk, uk⟩ := quotient.projection.2.1 u (value.bound_l uy).1
    exact ⟨k, hk, factor u k y uk uy⟩
  · intro k _ l _ y _ ky ly
    exact embedding.2 k l y ky ly
  · intro k _ l _ y hy z hz ky lz
    exact (atom k l y z ky lz).trans ((target.2 y z).trans
      ⟨fun h => h.2.2, fun h => ⟨hy, hz, h⟩⟩)
  · intro u y
    constructor
    · intro uy
      obtain_dep ⟨k, _, uk⟩ := quotient.projection.2.1 u (value.bound_l uy).1
      exact ⟨k, uk, factor u k y uk uy⟩
    · rintro ⟨k, uk, ky⟩
      obtain_dep ⟨z, _, uz⟩ := value.2.1 u (quotient.projection.bound_l uk).1
      exact embedding.1.1.2 k z y (factor u k z uk uz) ky ▸ uz

/-- 从同一策略枝、旧表一致和两侧原覆盖得到共享标签商、原模型码一致，
    以及共同尾段上实际入腿的一致。 -/
theoremₛ js_least_witness_common_limit_collapse_production_l
    {ω a s t δ b B c X S d Y T : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a s v) (upper : Js_cover_tree_row_d Z ω a t w)
    (δv : M.mem δ (v 0)) (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (lowerBranch : It_branch_d δ (v 1) b) (upperBranch : It_branch_d δ (w 1) b)
    (tail : M.MemberSubset B b)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ (i = j ∨ M.mem i j))
    (oldModels : ∀ i e, M.mem i B → (Rd_entry_d i e (v 2) ↔ Rd_entry_d i e (w 2)))
    (oldMaps : ∀ i j f, M.mem i B → M.mem j B → (It_map_d (v 3) i j f ↔ It_map_d (w 3) i j f))
    (lowerLegs : ∀ i, M.mem i B → ∃ f, It_map_d (v 3) i δ f)
    (upperLegs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f)
    (lowerRow : Rd_entry_d δ c (v 2)) (upperRow : Rd_entry_d δ d (w 2))
    (lowerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X S) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y T)
    (lowerTrans : M.TransitiveSet X) (upperTrans : M.TransitiveSet Y)
    (lowerCoverage : It_limit_d (v 1) (v 2) (v 3) δ)
    (upperCoverage : It_limit_d (w 1) (w 2) (w 3) δ) :
    ∃ J U p H R q C V e r,
      It_system_d B J (v 2) (v 3) U p H R ∧
      Di_limit_d U p H R q C V ∧ Di_classes_d U H q ∧
      Wc_iso_d C V X e ∧ Wc_iso_d C V Y e ∧
      (∀ u y, Rd_entry_d u y r ↔ ∃ k, Rd_entry_d u k q ∧ Rd_entry_d k y e) ∧
      c = d ∧ (∀ z, Rd_entry_d δ z (v 2) ↔ Rd_entry_d δ z (w 2)) ∧
      (∀ i f, M.mem i B → (It_map_d (v 3) i δ f ↔ It_map_d (w 3) i δ f)) ∧
      ∃ i f, M.mem i B ∧ It_map_d (v 3) i δ f ∧ It_map_d (w 3) i δ f ∧ It_project_d r i f := by
  have inside : M.MemberSubset B δ := fun i hi => lowerBranch.subset i (tail i hi)
  obtain_dep ⟨J, order, readLower⟩ :=
    js_cover_common_limit_tail_order_l Z lower.tree.order δv lowerBranch tail
  have sameOrder i j (hi : M.mem i B) (hj : M.mem j B) :
      Rd_entry_d i j (v 1) ↔ Rd_entry_d i j (w 1) := by
    have hib := tail i hi
    have hjb := tail j hj
    refine ⟨fun edge => ?_, fun edge => ?_⟩
    · exact js_cover_common_limit_edge_l Z upper.tree.order
        (upper.tree.order.ordinal.transitive δ δw i (inside i hi))
        (upperBranch.chain i j hib hjb) (lower.tree.order.forward i j edge)
    · exact js_cover_common_limit_edge_l Z lower.tree.order
        (lower.tree.order.ordinal.transitive δ δv i (inside i hi))
        (lowerBranch.chain i j hib hjb) (upper.tree.order.forward i j edge)
  have readUpper i j : Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (w 1) :=
    (readLower i j).trans ⟨fun ⟨hi, hj, edge⟩ => ⟨hi, hj, (sameOrder i j hi hj).mp edge⟩,
      fun ⟨hi, hj, edge⟩ => ⟨hi, hj, (sameOrder i j hi hj).mpr edge⟩⟩
  obtain_dep ⟨U, p, H, R, r, system, lowerValue, lowerProjects, lowerCompatible, lowerFiber⟩ :=
    js_phalanx_labelled_system_l Z lower.tree lower.maps δv lower.literal lowerRow
      lowerModel.1 inside order readLower lowerLegs
  obtain_dep ⟨U', p', H', R', r', upperSystem, upperValue', upperProjects, upperCompatible', upperFiber'⟩ :=
    js_phalanx_labelled_system_l Z upper.tree upper.maps δw upper.literal upperRow
      upperModel.1 inside order readUpper upperLegs
  obtain ⟨upperValue, upperCompatible, upperFiber⟩ :=
    js_cover_common_limit_relabel_l Z system upperSystem oldModels oldMaps upperValue' upperCompatible' upperFiber'
  obtain_dep ⟨q, C, V, quotient, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) system.system
  have lowerOnto y (hy : M.mem y X) : ∃ u, Rd_entry_d u y r := by
    obtain_dep ⟨i, f, x, hi, hf, xy⟩ :=
      js_cover_common_limit_tail_covers_l Z lower inside cofinal lowerLegs lowerRow lowerModel lowerCoverage y hy
    obtain_dep ⟨u, _, uy⟩ := ((lowerProjects i f hi hf).2 x y).mp xy
    exact ⟨u, uy⟩
  have upperOnto y (hy : M.mem y Y) : ∃ u, Rd_entry_d u y r' := by
    obtain_dep ⟨i, f, x, hi, hf, xy⟩ :=
      js_cover_common_limit_tail_covers_l Z upper inside cofinal upperLegs upperRow upperModel upperCoverage y hy
    obtain_dep ⟨u, _, uy⟩ := ((upperProjects i f hi hf).2 x y).mp xy
    exact ⟨u, uy⟩
  obtain_dep ⟨e, lowerCollapse, lowerFactor⟩ :=
    js_cover_common_limit_collapse_l Z system.system quotient lowerModel lowerTrans
      lowerValue lowerCompatible lowerFiber lowerOnto
  obtain_dep ⟨e', upperCollapse, upperFactor⟩ :=
    js_cover_common_limit_collapse_l Z system.system quotient upperModel upperTrans
      upperValue upperCompatible upperFiber upperOnto
  have models := js_least_witness_common_limit_model_iff_l Z lower upper lowerRow upperRow
    lowerModel upperModel lowerCollapse upperCollapse
  have codes := upper.tree.models.2 δ c d ((models c).mp lowerRow) upperRow
  have collapseGraphs := lowerCollapse.graph_unique_l Z upperCollapse
  have valueGraphs : r = r' := by
    apply lowerValue.ext_l Z.1 upperValue
    intro u hu
    obtain_dep ⟨y, _, uy⟩ := lowerValue.2.1 u hu
    obtain_dep ⟨k, uk, ky⟩ := (lowerFactor u y).mp uy
    exact ⟨y, uy, (upperFactor u y).mpr ⟨k, uk, collapseGraphs ▸ ky⟩⟩
  have sameLeg i f g (hi : M.mem i B)
      (hf : It_map_d (v 3) i δ f) (hg : It_map_d (w 3) i δ g) : f = g :=
    (lowerProjects i f hi hf).unique_l Z.1 (valueGraphs.symm ▸ upperProjects i g hi hg)
  have legs i f (hi : M.mem i B) : It_map_d (v 3) i δ f ↔ It_map_d (w 3) i δ f := by
    constructor
    · intro hf
      obtain_dep ⟨g, hg⟩ := upperLegs i hi
      exact (sameLeg i f g hi hf hg).symm ▸ hg
    · intro hf
      obtain_dep ⟨g, hg⟩ := lowerLegs i hi
      exact sameLeg i g f hi hg hf ▸ hg
  obtain_dep ⟨k, hk⟩ := limit.2.1
  obtain_dep ⟨i, hi, _⟩ := cofinal k hk
  obtain_dep ⟨f, hf⟩ := lowerLegs i hi
  exact ⟨J, U, p, H, R, q, C, V, e, r, system, quotient, classes,
    lowerCollapse, collapseGraphs.symm ▸ upperCollapse, lowerFactor, codes, models, legs,
    i, f, hi, hf, (legs i f hi).mp hf, lowerProjects i f hi hf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
