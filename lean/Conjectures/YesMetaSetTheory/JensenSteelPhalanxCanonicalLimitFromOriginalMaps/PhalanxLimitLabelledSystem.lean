import Conjectures.YesMetaSetTheory.JensenSteelPhalanxOriginalLimitCoverage.PhalanxOriginalLimit
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism

/-! # 原树入腿决定的带标号系统

用 CMIP 6.6(4) 的同一极限结点作为共同目标。在无下降的原枝上，旧箭头
由标签的可比性与在极限入腿下同值刻画。关系也沿原入腿从同一最末模型读回。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从同一原入腿构造有界标签图。仅使用有定义的枝点，因此不要求原映射表
    在跨根或跨模型下降的树边上全定义。 -/
theoremₛ js_phalanx_labelled_system_l
    {ω a α T Q G E Applied Degree N L D s d Y S B J : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hs : M.mem s α)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d s d Q) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (inside : M.MemberSubset B s) (order : Di_order_d B J)
    (readJ : ∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T)
    (incoming : ∀ i, M.mem i B → ∃ f, It_map_d G i s f) :
    ∃ U p H R r, It_system_d B J Q G U p H R ∧ Fn0_d U Y r ∧
      (∀ i f, M.mem i B → It_map_d G i s f → It_project_d r i f) ∧
      (∀ u v y z, Rd_entry_d u v H → Rd_entry_d u y r → Rd_entry_d v z r → y = z) ∧
      ∀ u v i y z, Rd_entry_d u i p → Rd_entry_d v i p → Rd_entry_d u y r → Rd_entry_d v z r →
        (u = v ↔ y = z) ∧ (Rd_entry_d u v R ↔ Rd_entry_d y z S) := by
  have stage i (hi : M.mem i B) : ∃ c X V, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X V := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (tree.order.ordinal.transitive s hs i (inside i hi))
    obtain_dep ⟨X, V, source, _⟩ := literal i c ic
    exact ⟨c, X, V, ic, source.1⟩
  have uniqueMap {i j f g : M.Domain} (hf : It_map_d G i j f) (hg : It_map_d G i j g) : f = g := by
    obtain_dep ⟨u, tag, uf⟩ := hf
    obtain_dep ⟨v, pair, vg⟩ := hg
    exact tree.maps.2 u f g uf (kpair_unique_l M Z.1 pair tag ▸ vg)
  have transition {i j : M.Domain} (ij : Rd_entry_d i j J) : ∃ f, It_map_d G i j f := by
    obtain ⟨hi, hj, edge⟩ := (readJ i j).mp ij
    obtain_dep ⟨g, gs⟩ := incoming i hi
    obtain_dep ⟨h, hs'⟩ := incoming j hj
    apply maps.available i j edge
    intro t it tj different blocked
    have ts := tree.order.trans t j s tj (tree.map_order j s h hs')
    rcases blocked with root | root | drop
    · exact different (tree.map_root i s g t gs (Or.inl root) it ts).symm
    · exact different (tree.map_root i s g t gs (Or.inr root) it ts).symm
    · exact different (tree.map_drop i s g t gs drop it ts)
  obtain_dep ⟨V₀, family⟩ := it_model_family_l (ZF.modelsKP Z) tree.models tree.model_domain
  obtain_dep ⟨U, p, R, tags⟩ := it_tags_l Z B Q
  obtainₛ r, rFunction, readr := ⟪w ∈ U ↦ y ∈ Y |
    ∃ i x f, KPair_d(w, i, x) ∧ It_map_d(G, i, s, f) ∧ Rd_entry_d(x, y, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro w hw
    obtain_dep ⟨i, x, hi, pair, hx⟩ := (tags.nodes w).mp hw
    obtain_dep ⟨c, X, V, ic, source⟩ := stage i hi
    obtain_dep ⟨f, fs⟩ := incoming i hi
    have elem := maps.typed i s f c X V d Y S fs ic row source target
    obtain_dep ⟨y, _, xy⟩ := elem.1.1.2.2 x ((ep_at_read_l family ic source.1).mp hx)
    exact ⟨y, i, x, f, pair, fs, xy⟩
  case unique =>
    intro w hw y z wy wz
    obtain_dep ⟨i, x, f, pair, fs, xy⟩ := wy
    obtain_dep ⟨j, t, g, tag, gs, tz⟩ := wz
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair tag
    have hi := (tags.projection.bound_l ((tags.index w i x pair).mpr hw)).2
    obtain_dep ⟨c, X, V, ic, source⟩ := stage i hi
    have elem := maps.typed i s f c X V d Y S fs ic row source target
    exact elem.1.1.1.2 x y z xy (uniqueMap gs fs ▸ tz)
  case bound =>
    intro w y hw wy
    obtain_dep ⟨i, x, f, pair, fs, xy⟩ := wy
    have hi := (tags.projection.bound_l ((tags.index w i x pair).mpr hw)).2
    obtain_dep ⟨c, X, V, ic, source⟩ := stage i hi
    exact (maps.typed i s f c X V d Y S fs ic row source target).1.1.output_mem_of_pairMember xy
  have value := fn0_of_function_l (ZF.modelsKP Z) rFunction
  have fromValue {w i x f y : M.Domain} (pair : KPair_d M w i x)
      (fs : It_map_d G i s f) (wy : Rd_entry_d w y r) : Rd_entry_d x y f := by
    obtain_dep ⟨_, j, z, g, tag, gs, zy⟩ := (readr w y).mp wy
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair tag
    exact uniqueMap gs fs ▸ zy
  have tagOf {i x c X V : M.Domain} (hi : M.mem i B) (ic : Rd_entry_d i c Q)
      (source : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X V) (hx : M.mem x X) : ∃ w, M.mem w U ∧ KPair_d M w i x ∧ Rd_entry_d w i p := by
    obtain_dep ⟨w, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i x
    have hw := (tags.nodes w).mpr ⟨i, x, hi, pair, c, X, V, ic, source.1, hx⟩
    exact ⟨w, hw, pair, (tags.index w i x pair).mpr hw⟩
  have inject {u v i y : M.Domain} (ui : Rd_entry_d u i p) (vi : Rd_entry_d v i p)
      (uy : Rd_entry_d u y r) (vy : Rd_entry_d v y r) : u = v := by
    have hi := (tags.projection.bound_l ui).2
    obtain_dep ⟨x, pair, _⟩ := tags.label_l ui
    obtain_dep ⟨z, tag, _⟩ := tags.label_l vi
    obtain_dep ⟨c, X, V, ic, source⟩ := stage i hi
    obtain_dep ⟨f, fs⟩ := incoming i hi
    have elem := maps.typed i s f c X V d Y S fs ic row source target
    exact (kp_pair_l (ZF.modelsKP Z)).unique (elem.1.2 x z y (fromValue pair fs uy) (fromValue tag fs vy) ▸ pair) tag
  have move {u i j y : M.Domain} (ui : Rd_entry_d u i p) (ij : Rd_entry_d i j J)
      (uy : Rd_entry_d u y r) : ∃ v, Rd_entry_d v j p ∧ Rd_entry_d v y r := by
    obtain ⟨hi, hj⟩ := order.bound i j ij
    obtain_dep ⟨x, pair, hx⟩ := tags.label_l ui
    obtain_dep ⟨c, X, V, ic, source⟩ := stage i hi
    obtain_dep ⟨b, W, S', jb, middle⟩ := stage j hj
    obtain_dep ⟨f, fs⟩ := incoming i hi
    obtain_dep ⟨g, gs⟩ := incoming j hj
    obtain_dep ⟨k, ik⟩ := transition ij
    have first := (maps.typed i s f c X V d Y S fs ic row source target).1.1
    have last := (maps.typed j s g b W S' d Y S gs jb row middle target).1.1
    have step := (maps.typed i j k c X V b W S' ik ic jb source middle).1.1
    obtain_dep ⟨z, hz, xz⟩ := step.2.2 x ((ep_at_read_l family ic source.1).mp hx)
    obtain_dep ⟨y', _, zy⟩ := last.2.2 z hz
    have same := first.1.2 x y' y (maps.commute i j s k g f ik gs fs x z y' xz zy) (fromValue pair fs uy)
    obtain_dep ⟨v, hv, tag, vj⟩ := tagOf hj jb middle hz
    exact ⟨v, vj, (readr v y).mpr ⟨hv, j, z, g, tag, gs, same ▸ zy⟩⟩
  obtain_dep ⟨H, R', native, stepRead, _⟩ := di_cone_system_l Z (V := S) order tags.projection value
    (fun _ _ _ _ ui vi uy vy => inject ui vi uy vy)
    (fun _ _ _ _ ui ij uy => move ui ij uy)
  have fiberRel {u v i y z : M.Domain} (ui : Rd_entry_d u i p) (vi : Rd_entry_d v i p)
      (uy : Rd_entry_d u y r) (vz : Rd_entry_d v z r) : Rd_entry_d u v R ↔ Rd_entry_d y z S := by
    have hi := (tags.projection.bound_l ui).2
    obtain_dep ⟨x, pair, _⟩ := tags.label_l ui
    obtain_dep ⟨t, tag, _⟩ := tags.label_l vi
    obtain_dep ⟨c, X, V, ic, source⟩ := stage i hi
    obtain_dep ⟨f, fs⟩ := incoming i hi
    have elem := maps.typed i s f c X V d Y S fs ic row source target
    have first : Rd_entry_d u v R ↔ Ep_rel_d Q i x t := (tags.relation_l pair tag).trans
      ⟨And.right ∘ And.right, fun rel => ⟨(tags.projection.bound_l ui).1, (tags.projection.bound_l vi).1, rel⟩⟩
    exact first.trans ((ep_rel_read_l family ic source.1).trans
      (elem.relation_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega source target (fromValue pair fs uy) (fromValue tag fs vz)))
  have labelled : Di_system_d B J U p H R := by
    refine ⟨order, tags.projection, native.bound, native.forward, native.identity, native.comp,
      native.total, native.unique, native.injective, ?_, ?_⟩
    · intro u v uv
      obtain_dep ⟨hu, hv, i, x, z, pair, tag, _⟩ := (tags.relations u v).mp uv
      exact ⟨i, (tags.index u i x pair).mpr hu, (tags.index v i z tag).mpr hv⟩
    · intro u v i a' b' j ui vi aj bj ua vb
      obtain_dep ⟨x, _, ux⟩ := value.2.1 u (tags.projection.bound_l ui).1
      obtain_dep ⟨y, _, vy⟩ := value.2.1 v (tags.projection.bound_l vi).1
      obtain_dep ⟨x', _, ax⟩ := value.2.1 a' (tags.projection.bound_l aj).1
      obtain_dep ⟨y', _, by'⟩ := value.2.1 b' (tags.projection.bound_l bj).1
      have ex := ((stepRead u a' i j x x' ui aj ux ax).mp ua).2
      have ey := ((stepRead v b' i j y y' vi bj vy by').mp vb).2
      exact (fiberRel ui vi ux vy).trans (ex.symm ▸ ey.symm ▸ (fiberRel aj bj ax by').symm)
  have arrows u v i j x z (pair : KPair_d M u i x) (tag : KPair_d M v j z) :
      Rd_entry_d u v H ↔ M.mem u U ∧ M.mem v U ∧ It_arrow_d G i j x z := by
    have readArrow (hu : M.mem u U) (hv : M.mem v U) :
        Rd_entry_d u v H ↔ It_arrow_d G i j x z := by
      have ui := (tags.index u i x pair).mpr hu
      have vj := (tags.index v j z tag).mpr hv
      have hi := (tags.projection.bound_l ui).2
      have hj := (tags.projection.bound_l vj).2
      obtain_dep ⟨y, _, uy⟩ := value.2.1 u hu
      obtain_dep ⟨w, _, vw⟩ := value.2.1 v hv
      obtain_dep ⟨f, fs⟩ := incoming i hi
      obtain_dep ⟨g, gs⟩ := incoming j hj
      have xy := fromValue pair fs uy
      have zw := fromValue tag gs vw
      obtain_dep ⟨c, X, V, ic, source⟩ := stage i hi
      obtain_dep ⟨b, W, S', jb, middle⟩ := stage j hj
      have first := (maps.typed i s f c X V d Y S fs ic row source target).1.1
      have last := maps.typed j s g b W S' d Y S gs jb row middle target
      constructor
      · intro uv
        obtain ⟨ij, same⟩ := (stepRead u v i j y w ui vj uy vw).mp uv
        obtain_dep ⟨k, ik⟩ := transition ij
        have step := (maps.typed i j k c X V b W S' ik ic jb source middle).1.1
        obtain_dep ⟨t, ht, xt⟩ := step.2.2 x (first.input_mem_of_pairMember xy)
        obtain_dep ⟨w', _, tw⟩ := last.1.1.2.2 t ht
        have sameOutput := first.1.2 x w' y (maps.commute i j s k g f ik gs fs x t w' xt tw) xy
        have sameInput := last.1.2 t z w ((sameOutput.trans same) ▸ tw) zw
        exact ⟨k, ik, sameInput ▸ xt⟩
      · rintro ⟨k, ik, xz⟩
        have ij := (readJ i j).mpr ⟨hi, hj, tree.map_order i j k ik⟩
        have same := first.1.2 x y w xy (maps.commute i j s k g f ik gs fs x z w xz zw)
        exact (stepRead u v i j y w ui vj uy vw).mpr ⟨ij, same⟩
    exact ⟨fun uv => ⟨(native.bound u v uv).1, (native.bound u v uv).2,
      (readArrow (native.bound u v uv).1 (native.bound u v uv).2).1 uv⟩,
      fun ⟨hu, hv, arrow⟩ => (readArrow hu hv).2 arrow⟩
  have projects i f (hi : M.mem i B) (fs : It_map_d G i s f) : It_project_d r i f := by
    obtain_dep ⟨c, X, V, ic, source⟩ := stage i hi
    have fn := (maps.typed i s f c X V d Y S fs ic row source target).1.1
    refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
    · intro p hp
      obtain_dep ⟨x, y, pair⟩ := fn.1.1 p hp
      exact ⟨x, y, pair⟩
    · intro xy
      obtain_dep ⟨u, hu, pair, _⟩ := tagOf hi ic source (fn.input_mem_of_pairMember xy)
      exact ⟨u, pair, (readr u y).mpr ⟨hu, i, x, f, pair, fs, xy⟩⟩
    · rintro ⟨u, pair, uy⟩
      exact fromValue pair fs uy
  refine ⟨U, p, H, R, r, ⟨tags, labelled, arrows⟩, value, projects, ?_, ?_⟩
  · intro u v y z uv uy vz
    obtain_dep ⟨i, _, ui⟩ := tags.projection.2.1 u (native.bound u v uv).1
    obtain_dep ⟨j, _, vj⟩ := tags.projection.2.1 v (native.bound u v uv).2
    exact ((stepRead u v i j y z ui vj uy vz).mp uv).2
  · intro u v i y z ui vi uy vz
    exact ⟨⟨fun eq => rFunction.1.2 u y z uy (eq.symm ▸ vz),
      fun eq => inject ui vi (eq ▸ uy) vz⟩, fiberRel ui vi uy vz⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
