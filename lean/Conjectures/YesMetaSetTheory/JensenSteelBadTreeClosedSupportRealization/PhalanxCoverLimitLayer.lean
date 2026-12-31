import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.PhalanxLimitTableMerge
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace

/-! # Jensen–Steel 5.4 的极限低段

将原枝上已有的阶段谓词沿规范入腿送到同一传递极限。原过渡图在较早
反射层上的固定性，经极限代表覆盖和成员归纳传到实际入腿。由此识别
同一个反射 Jensen 层及其谓词迹，并把极限谓词追加到原阶段表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 阶段谓词表在原阶段 `i` 接受 `x`。 -/
set_predicate Js_cover_stage_mark_d / js_cover_stage_mark_m (F i x) in M :=
  ⟪∃ A, Rd_entry_d(i, A, F) ∧ x ∈ A⟫

private set_predicate Js_cover_limit_mark_d / js_cover_limit_mark_m (F P y) in M :=
  ⟪∃ i f x, Rd_entry_d(i, f, P) ∧ Rd_entry_d(x, y, f) ∧ Js_cover_stage_mark_d(F, i, x)⟫

private set_predicate Js_cover_leg_fixed_d / js_cover_leg_fixed_m (U f x) in M :=
  ⟪x ∈ U → Rd_entry_d(x, x, f)⟫

/-- 在同一规范锥中识别低段。阶段间运输直接读取原稀疏过渡图。 -/
private theoremₛ js_phalanx_cover_cone_cut_l
    {ω a T Q G D B J d Y S P F Ebar τ V : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (order : Di_order_d B J)
    (available : ∀ i j, Rd_entry_d i j J → ∃ f, It_map_d G i j f)
    (stage : ∀ i, M.mem i B → ∃ c X R, Rd_entry_d i c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (coherent : ∀ {i j f x y}, M.mem i B → M.mem j B → It_map_d G i j f →
      Rd_entry_d x y f → (Js_cover_stage_mark_d F i x ↔ Js_cover_stage_mark_d F j y))
    (oτ : M.IsOrdinal τ) (reflected : Ja_value_d Ebar τ V)
    (anchors : ∀ x, M.mem x V → ∃ i U, M.mem i B ∧ M.mem x U ∧ M.TransitiveSet U ∧
      (∀ y, M.mem y U → (Js_cover_stage_mark_d F i y ↔ M.mem y Ebar)) ∧
      (∀ j f, M.mem j B → It_map_d G i j f → ∀ y, M.mem y U → Rd_entry_d y y f)) :
    ∃ A C, (∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
        (Js_cover_stage_mark_d F i x ↔ M.mem y A)) ∧
      M.MemberSubset V Y ∧ Ja_value_d A τ V ∧ Ra_cut_d A V C ∧ Ra_cut_d Ebar V C := by
  have advance {i j f u v x y : M.Domain} (ij : It_map_d G i j f)
      (iu : Rd_entry_d i u P) (jv : Rd_entry_d j v P)
      (xy : Rd_entry_d x y u) : ∃ z, Rd_entry_d x z f ∧ Rd_entry_d z y v := by
    obtain_dep ⟨c, X, R, ic, mx⟩ := stage i ((cone.domain i).mpr ⟨u, iu⟩)
    obtain_dep ⟨b, W, H, jb, my⟩ := stage j ((cone.domain j).mpr ⟨v, jv⟩)
    have left := cone.elementary i u c X R iu ic mx.1
    have right := cone.elementary j v b W H jv jb my.1
    have step := maps.typed i j f c X R b W H ij ic jb mx.1 my.1
    obtain_dep ⟨z, hz, xz⟩ := step.1.1.2.2 x (left.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨w, _, zw⟩ := right.1.1.2.2 z hz
    have same := left.1.1.1.2 x w y (cone.commute i j f u v ij iu jv x z w xz zw) xy
    exact ⟨z, xz, same ▸ zw⟩
  obtainₛ A, read := ⟪y ∈ Y | Js_cover_limit_mark_d(F, P, y)⟫
  have stable i f x y (hf : Rd_entry_d i f P) (xy : Rd_entry_d x y f) :
      Js_cover_stage_mark_d F i x ↔ M.mem y A := by
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    constructor
    · intro hx
      obtain_dep ⟨c, X, R, ic, mx⟩ := stage i hi
      have leg := cone.elementary i f c X R hf ic mx.1
      exact (read y).mpr ⟨leg.1.1.output_mem_of_pairMember xy, i, f, x, hf, xy, hx⟩
    · intro hy
      obtain_dep ⟨_, j, g, w, hg, wy, hw⟩ := (read y).mp hy
      have hj := (cone.domain j).mpr ⟨g, hg⟩
      obtain_dep ⟨k, hk, ik, jk⟩ := order.directed i j hi hj
      obtain_dep ⟨v, kv⟩ := (cone.domain k).mp hk
      obtain_dep ⟨e, ie⟩ := available i k ik
      obtain_dep ⟨e', je⟩ := available j k jk
      obtain_dep ⟨v₀, xv₀, v₀y⟩ := advance ie hf kv xy
      obtain_dep ⟨v₁, wv₁, v₁y⟩ := advance je hg kv wy
      obtain_dep ⟨c, X, R, kc, mx⟩ := stage k hk
      have leg := cone.elementary k v c X R kv kc mx.1
      have same := leg.1.2 v₀ v₁ y v₀y v₁y
      have marked := (coherent hj hk je wv₁).mp hw
      exact (coherent hi hk ie xv₀).mpr (same.symm ▸ marked)
  have fixed {i u U : M.Domain} (iu : Rd_entry_d i u P) (trU : M.TransitiveSet U)
      (keep : ∀ j f, M.mem j B → It_map_d G i j f → ∀ x, M.mem x U → Rd_entry_d x x f) :
      ∀ x, M.mem x U → Rd_entry_d x x u := by
    have hi := (cone.domain i).mpr ⟨u, iu⟩
    obtain_dep ⟨c, X, R, ic, mx⟩ := stage i hi
    have first := cone.elementary i u c X R iu ic mx.1
    obtain_dep ⟨e, ie⟩ := available i i (order.refl i hi)
    have diag := maps.typed i i e c X R c X R ie ic ic mx.1 mx.1
    let φ : UnarySchema 2 := { code := closedₛ js_cover_leg_fixed_m (.bound 1) (.bound 2) .newest }
    let ρ : Env M 2 := ⟨Fin.cases U (fun _ => u), fun _ => U⟩
    have sat x : φ.denote ρ x ↔ Js_cover_leg_fixed_d U u x := by
      simp only [φ, schema_eval, js_cover_leg_fixed_sat_l Z.1]
      rfl
    suffices step : ∀ x, (∀ z, M.mem z x → φ.denote ρ z) → φ.denote ρ x by
      exact fun x => (sat x).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ step x)
    intro x ih
    apply (sat x).mpr
    intro hx
    obtain_dep ⟨y, hy, xy⟩ := first.1.1.2.2 x (diag.1.1.input_mem_of_pairMember (keep i e hi ie x hx))
    suffices same : y = x by exact same ▸ xy
    apply Z.1.eq_of_same_members y x
    intro z
    constructor
    · intro zy
      obtain_dep ⟨j, v, w, jv, wz⟩ := cone.cover z (ty y hy z zy)
      have hj := (cone.domain j).mpr ⟨v, jv⟩
      obtain_dep ⟨k, hk, ik, jk⟩ := order.directed i j hi hj
      obtain_dep ⟨t, kt⟩ := (cone.domain k).mp hk
      obtain_dep ⟨f, kf⟩ := available i k ik
      obtain_dep ⟨g, kg⟩ := available j k jk
      obtain_dep ⟨q, _, qz⟩ := advance kg jv kt wz
      obtain_dep ⟨b, W, H, kb, mk⟩ := stage k hk
      have kth := cone.elementary k t b W H kt kb mk.1
      have old := maps.typed i k f c X R b W H kf ic kb mx.1 mk.1
      have xx := keep k f hk kf x hx
      obtain_dep ⟨y', _, xy'⟩ := kth.1.1.2.2 x (old.1.1.output_mem_of_pairMember xx)
      have same := first.1.1.1.2 x y' y (cone.commute i k f u t kf iu kt x x y' xx xy') xy
      have xyK : Rd_entry_d x y t := same ▸ xy'
      have qx := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega mk target kth qz xyK).mpr zy
      have qq := keep k f hk kf q (trU x hx q qx)
      have qz' := cone.commute i k f u t kf iu kt q q z qq qz
      have qq' := (sat q).mp (ih q qx) (trU x hx q qx)
      exact (first.1.1.1.2 q z q qz' qq').symm ▸ qx
    · intro zx
      have zz := (sat z).mp (ih z zx) (trU x hx z zx)
      exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega mx target first zz xy).mp zx
  have observe x (hx : M.mem x V) : M.mem x Y ∧ (M.mem x A ↔ M.mem x Ebar) := by
    obtain_dep ⟨i, U, hi, xU, trU, agree, keep⟩ := anchors x hx
    obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
    obtain_dep ⟨c, X, R, ic, mx⟩ := stage i hi
    have leg := cone.elementary i f c X R hf ic mx.1
    have xx := fixed hf trU keep x xU
    exact ⟨leg.1.1.output_mem_of_pairMember xx, (stable i f x x hf xx).symm.trans (agree x xU)⟩
  obtain_dep ⟨C, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A V
  have sameCut : Ra_cut_d Ebar V C := ra_cut_iff_l.mpr fun x =>
    ((ra_cut_iff_l.mp cut) x).trans (and_congr_right fun hx => (observe x hx).2)
  exact ⟨A, C, stable, (fun x hx => (observe x hx).1),
    ja_value_congr_l (ZF.models_kpi_l Z) oτ reflected (fun x hx => (observe x hx).2.symm), cut, sameCut⟩

/-- 极限树延长时追加同一个谓词。所有旧谓词行保持原值，极限入腿把
    原阶段谓词送到新谓词，且新模型容纳与反射侧相同的 Jensen 低段。 -/
theoremₛ js_phalanx_cover_extend_limit_readback_l
    {ω a s T Q G E Applied Degree N L D b Δ F Ebar τ V : M.Domain}
    (k : M.Domain)
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (wellFounded : ∀ B J U p H R q C W,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) →
      It_system_d B J Q G U p H R → Di_limit_d U p H R q C W → Di_classes_d U H q → Wf_rel_d C W)
    (predicates : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F s)
    (coherent : ∀ {i j f x y}, Js_phalanx_limit_index_d a b T D i → Js_phalanx_limit_index_d a b T D j →
      It_map_d G i j f → Rd_entry_d x y f → (Js_cover_stage_mark_d F i x ↔ Js_cover_stage_mark_d F j y))
    (oτ : M.IsOrdinal τ) (reflected : Ja_value_d Ebar τ V)
    (anchors : ∀ x, M.mem x V → ∃ i U, Js_phalanx_limit_index_d a b T D i ∧ M.mem x U ∧ M.TransitiveSet U ∧
      (∀ y, M.mem y U → (Js_cover_stage_mark_d F i y ↔ M.mem y Ebar)) ∧
      (∀ j f, Js_phalanx_limit_index_d a b T D j → It_map_d G i j f →
        ∀ y, M.mem y U → Rd_entry_d y y f)) :
    ∃ β T' Q' G' Degree' F' d Y S A C,
      M.SuccessorOf β s ∧ Js_phalanx_tables_d Z a β T' Q' G' E Applied Degree' N L D ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' D ∧ It_limit_d T' Q' G' s ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F' β ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d) ∧
      (∀ i B, Rd_entry_d i B F' ↔ Rd_entry_d i B F ∨ i = s ∧ B = A) ∧
      (∀ i f x y, M.mem i s → It_map_d G' i s f → Rd_entry_d x y f →
        (Js_cover_stage_mark_d F i x ↔ M.mem y A)) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ M.MemberSubset V Y ∧
      Ja_value_d A τ V ∧ Ra_cut_d A V C ∧ Ra_cut_d Ebar V C ∧
      (∀ i j, Rd_entry_d i j T' ↔ Rd_entry_d i j T ∨ j = s ∧ (i = s ∨ M.mem i b)) ∧
      (∀ i j f, M.mem j s → (It_map_d G' i j f ↔ It_map_d G i j f)) ∧
      (∀ r f, Rd_entry_d r f G' → ∃ i j, KPair_d M r i j) ∧
      (∀ i n, Rd_entry_d i n Degree' ↔ Rd_entry_d i n Degree ∨ i = s ∧ n = k) := by
  obtain_dep ⟨B, J, U, p, H, R, _, _, _, d, Y, S, _, _, P, readB, readJ, system, _, _, collapse,
    target, cone, _, _, _⟩ :=
    js_phalanx_construct_limit_l Z tree maps limit branch finite readDrop literal wellFounded
  have available i j (ij : Rd_entry_d i j J) : ∃ f, It_map_d G i j f := by
    obtain ⟨hi, hj, ij⟩ := (readJ i j).mp ij
    apply maps.available i j ij
    intro r ir rj different
    exact ((readB i).mp hi).2 r (branch.down r j rj ((readB j).mp hj).1) ir different
  have stage i (hi : M.mem i B) : ∃ c X R, Rd_entry_d i c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (branch.subset i ((readB i).mp hi).1)
    obtain_dep ⟨X, R, mx, _⟩ := literal i c ic
    exact ⟨c, X, R, ic, mx⟩
  obtain_dep ⟨A, C, stable, sub, layer, cut, refCut⟩ :=
    js_phalanx_cover_cone_cut_l Z maps system.system.order available stage cone target collapse.transitive
      (fun {i j f x y} hi hj edge xy =>
        coherent (i := i) (j := j) (f := f) (x := x) (y := y) ((readB i).mp hi) ((readB j).mp hj) edge xy)
      oτ reflected (by
        intro x hx
        obtain_dep ⟨i, U, hi, xU, trU, agree, keep⟩ := anchors x hx
        exact ⟨i, U, (readB i).mpr hi, xU, trU, agree, fun j f hj => keep j f ((readB j).mp hj)⟩)
  obtain_dep ⟨β, T', Q', G', Degree', _, next, newTree, newMaps, cover, readT, readQ, readG, readDegree, _, keys⟩ :=
    js_phalanx_merge_limit_with_keys_l Z (k := k) tree maps limit branch readB cone
  obtain_dep ⟨F', newPredicates, readF⟩ :=
    Structure.IsSequenceOfLength.exists_append (value := A) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) predicates newTree.order.ordinal next
  refine ⟨β, T', Q', G', Degree', F', d, Y, S, A, C, next, newTree, newMaps, cover,
    newPredicates, readQ, readF, ?_, target, collapse.transitive, sub, layer, cut, refCut, readT, ?_, keys, readDegree⟩
  · intro i f x y hi edge xy
    rcases (readG i s f).mp edge with old | ⟨_, diagonal | leg⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (tree.order.bound i s (tree.map_order i s f old)).2).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (diagonal.1 ▸ hi)).elim
    · exact stable i f x y leg xy
  · intro i j f hj
    have different : j ≠ s := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ hj)
    exact (readG i j f).trans ⟨fun row => row.elim id (fun h => (different h.1).elim), Or.inl⟩

/-- 保留已有覆盖层构造的公开接口。 -/
theoremₛ js_phalanx_cover_extend_limit_l
    {ω a s T Q G E Applied Degree N L D b Δ F Ebar τ V : M.Domain}
    (k : M.Domain)
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (wellFounded : ∀ B J U p H R q C W,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) →
      It_system_d B J Q G U p H R → Di_limit_d U p H R q C W → Di_classes_d U H q → Wf_rel_d C W)
    (predicates : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F s)
    (coherent : ∀ {i j f x y}, Js_phalanx_limit_index_d a b T D i → Js_phalanx_limit_index_d a b T D j →
      It_map_d G i j f → Rd_entry_d x y f → (Js_cover_stage_mark_d F i x ↔ Js_cover_stage_mark_d F j y))
    (oτ : M.IsOrdinal τ) (reflected : Ja_value_d Ebar τ V)
    (anchors : ∀ x, M.mem x V → ∃ i U, Js_phalanx_limit_index_d a b T D i ∧ M.mem x U ∧ M.TransitiveSet U ∧
      (∀ y, M.mem y U → (Js_cover_stage_mark_d F i y ↔ M.mem y Ebar)) ∧
      (∀ j f, Js_phalanx_limit_index_d a b T D j → It_map_d G i j f →
        ∀ y, M.mem y U → Rd_entry_d y y f)) :
    ∃ β T' Q' G' Degree' F' d Y S A C,
      M.SuccessorOf β s ∧ Js_phalanx_tables_d Z a β T' Q' G' E Applied Degree' N L D ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' D ∧ It_limit_d T' Q' G' s ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F' β ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d) ∧
      (∀ i B, Rd_entry_d i B F' ↔ Rd_entry_d i B F ∨ i = s ∧ B = A) ∧
      (∀ i f x y, M.mem i s → It_map_d G' i s f → Rd_entry_d x y f →
        (Js_cover_stage_mark_d F i x ↔ M.mem y A)) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ M.MemberSubset V Y ∧
      Ja_value_d A τ V ∧ Ra_cut_d A V C ∧ Ra_cut_d Ebar V C := by
  obtain_dep ⟨β, T', Q', G', degree, F', d, Y, S, A, C, next, rows, maps', limit',
    predicates', readQ, readF, stable, target, transY, sub, layer, cut, refCut, _, _, _, _⟩ :=
    js_phalanx_cover_extend_limit_readback_l Z k tree maps limit branch finite readDrop literal
      wellFounded predicates coherent oτ reflected anchors
  exact ⟨β, T', Q', G', degree, F', d, Y, S, A, C, next, rows, maps', limit',
    predicates', readQ, readF, stable, target, transY, sub, layer, cut, refCut⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
