import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxConstructedLimit
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitMergedTables
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitMergedMaps
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone

/-! # 将构造出的极限并入同一 phalanx

新的树序以完整原枝作前驱，映射表只接收其中允许的入腿与新对角线。
各旧表行按原值保留。把该规范锥的覆盖逐点送入原 `It_limit_d`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在共尾枝上追加实际传递极限。度数行由上层精细结构归纳指定，
    其余数据直接来自同一原树和规范锥。 -/
private theoremₛ js_phalanx_finish_value_unique_l {s T G B P e i j f g : M.Domain}
    (order : It_order_d s T) (oldFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (oldOrder : ∀ i j f, It_map_d G i j f → Rd_entry_d i j T)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P) (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P) (inside : M.MemberSubset B s)
    (hf : It_finish_d s G P e i j f) (hg : It_finish_d s G P e i j g) : f = g := by
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have oldTip {v : M.Domain} (target : j = s) (old : It_map_d G i j v) : False := by
    have hj := (order.bound i j (oldOrder i j v old)).2
    exact no (target ▸ hj)
  have tipLeg {v : M.Domain} (source : i = s) (leg : Rd_entry_d i v P) : False := by
    have hi := inside i ((domain i).mpr ⟨v, leg⟩)
    exact no (source ▸ hi)
  rcases hf with oldF | ⟨targetF, diagF | legF⟩
  · rcases hg with oldG | ⟨targetG, _⟩
    · exact js_phalanx_sparse_map_unique_l Z oldFunction oldF oldG
    · exact (oldTip targetG oldF).elim
  · rcases hg with oldG | ⟨_, diagG | legG⟩
    · exact (oldTip targetF oldG).elim
    · exact diagF.2.trans diagG.2.symm
    · exact (tipLeg diagF.1 legG).elim
  · rcases hg with oldG | ⟨_, diagG | legG⟩
    · exact (oldTip targetF oldG).elim
    · exact (tipLeg diagG.1 legF).elim
    · exact function.2 i f g legF legG

/-- 追加合法入腿与新对角线。图的键来自原树序或给定的共尾枝。 -/
theoremₛ js_phalanx_finish_sparse_maps_with_keys_l {s T G b B P e U : M.Domain}
    (order : It_order_d s T) (oldFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (oldOrder : ∀ i j f, It_map_d G i j f → Rd_entry_d i j T)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P) (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P)
    (inside : M.MemberSubset B b) (branchInside : M.MemberSubset b s)
    (readU : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = s ∧ (i = s ∨ M.mem i b)) :
    ∃ G', M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G' ∧ (∀ i j f, It_map_d G' i j f ↔ It_finish_d s G P e i j f) ∧
      (∀ i j f, It_map_d G' i j f → Rd_entry_d i j U) ∧
      (∀ r f, Rd_entry_d r f G' → ∃ i j, KPair_d M r i j) := by
  have key i j f (hf : It_finish_d s G P e i j f) : Rd_entry_d i j U := by
    apply (readU i j).mpr
    rcases hf with old | ⟨target, diag | leg⟩
    · exact Or.inl (oldOrder i j f old)
    · exact Or.inr ⟨target, Or.inl diag.1⟩
    · exact Or.inr ⟨target, Or.inr (inside i ((domain i).mpr ⟨f, leg⟩))⟩
  obtainₛ W, readW := ⟪r ∈ U | ∃ i j f, KPair_d(r, i, j) ∧ It_finish_d(s, G, P, e, i, j, f)⟫
  obtainₛ _Ran, _range, G', gf, readG' := ⟪r ∈ W ↦ f |
    ∃ i j, KPair_d(r, i, j) ∧ It_finish_d(s, G, P, e, i, j, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro r hr
    obtain_dep ⟨_, i, j, f, pair, hf⟩ := (readW r).mp hr
    exact ⟨f, i, j, pair, hf⟩
  case unique =>
    intro r _ f g hf hg
    obtain_dep ⟨i, j, pair, hf⟩ := hf
    obtain_dep ⟨i', j', tag, hg⟩ := hg
    obtain ⟨source, target⟩ := kpair_injective_l M pair tag
    have hg' : It_finish_d s G P e i j g := by
      rw [source, target]
      exact hg
    exact js_phalanx_finish_value_unique_l Z order oldFunction oldOrder domain function
      (fun i hi => branchInside i (inside i hi)) hf hg'
  have read i j f : It_map_d G' i j f ↔ It_finish_d s G P e i j f := by
    constructor
    · rintro ⟨r, pair, rf⟩
      obtain_dep ⟨_, i', j', tag, hf⟩ := (readG' r f).mp rf
      obtain ⟨source, target⟩ := kpair_injective_l M pair tag
      rw [source, target]
      exact hf
    · intro hf
      obtain_dep ⟨r, pair, hr⟩ := key i j f hf
      have rW := (readW r).mpr ⟨hr, i, j, f, pair, hf⟩
      exact ⟨r, pair, (readG' r f).mpr ⟨rW, i, j, pair, hf⟩⟩
  refine ⟨G', gf.1, read, (fun i j f hf => key i j f ((read i j f).mp hf)), ?_⟩
  intro r f rf
  obtain_dep ⟨_, i, j, pair, _⟩ := (readG' r f).mp rf
  exact ⟨i, j, pair⟩

theoremₛ js_phalanx_merge_limit_with_keys_l
    {ω a s T Q G E Applied Degree N L D b B d Y S P k : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (readB : ∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P) :
    ∃ β U Q' G' Degree' e,
      M.SuccessorOf β s ∧ Js_phalanx_tables_d Z a β U Q' G' E Applied Degree' N L D ∧
      Js_phalanx_actual_maps_d Z ω a U Q' G' D ∧
      It_limit_d U Q' G' s ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = s ∧ (i = s ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d) ∧
      (∀ i j f, It_map_d G' i j f ↔ It_finish_d s G P e i j f) ∧
      (∀ i t, Rd_entry_d i t Degree' ↔ Rd_entry_d i t Degree ∨ i = s ∧ t = k) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x Y ∧ x = y) ∧
      (∀ r f, Rd_entry_d r f G' → ∃ i j, KPair_d M r i j) := by
  obtain_dep ⟨β, U, next, order, readU⟩ := it_limit_order_l (ZF.modelsKP Z) tree.order limit branch
  obtain_dep ⟨Q', qf, readQ⟩ := Structure.IsSequenceOfLength.exists_append (value := d) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z))
    ⟨tree.order.ordinal, tree.models, tree.model_domain⟩ order.ordinal next
  obtain_dep ⟨Degree', degree, readDegree⟩ := Structure.IsSequenceOfLength.exists_append (value := k) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z))
    ⟨tree.order.ordinal, tree.degrees, tree.degree_domain⟩ order.ordinal next
  obtain_dep ⟨e, ef, readE⟩ := fn0_identity_l (ZF.modelsKP Z) Y
  obtain_dep ⟨_, codes⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega
  have identityMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d Y Y e :=
    smap_identity_of_graph_l (kp_pair_l (ZF.modelsKP Z)) Z.1 codes (fn0_function_l (ZF.modelsKP Z) ef) readE
  obtain_dep ⟨G', gf, readG, mapOrder, keys⟩ := js_phalanx_finish_sparse_maps_with_keys_l Z (e := e)
    tree.order tree.maps tree.map_order cone.domain cone.function
    (fun i hi => ((readB i).mp hi).1) branch.subset readU
  have tables := js_phalanx_certify_merged_tables_l Z tree limit branch readB cone.domain
    next order qf degree gf mapOrder readU readG
  obtain ⟨actualMaps, cover⟩ := js_phalanx_certify_merged_maps_l Z tree maps branch readB cone
    gf identityMap readE readU readQ readG
  exact ⟨β, U, Q', G', Degree', e, next, tables, actualMaps, cover, readU, readQ, readG, readDegree, readE, keys⟩

theoremₛ js_phalanx_merge_limit_l
    {ω a s T Q G E Applied Degree N L D b B d Y S P k : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (readB : ∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P) :
    ∃ β U Q' G' Degree' e,
      M.SuccessorOf β s ∧ Js_phalanx_tables_d Z a β U Q' G' E Applied Degree' N L D ∧
      Js_phalanx_actual_maps_d Z ω a U Q' G' D ∧
      It_limit_d U Q' G' s ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = s ∧ (i = s ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d) ∧
      (∀ i j f, It_map_d G' i j f ↔ It_finish_d s G P e i j f) ∧
      (∀ i t, Rd_entry_d i t Degree' ↔ Rd_entry_d i t Degree ∨ i = s ∧ t = k) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x Y ∧ x = y) := by
  obtain_dep ⟨β, U, Q', G', Degree', e, next, tables, actualMaps, cover, readU, readQ,
    readG, readDegree, readE, _⟩ := js_phalanx_merge_limit_with_keys_l Z (k := k) tree maps limit branch readB cone
  exact ⟨β, U, Q', G', Degree', e, next, tables, actualMaps, cover, readU, readQ, readG, readDegree, readE⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 4.8 的非根极限步在构造的新表中取得序数高度界。
    原树的入腿满性由规范商的代表证明。 -/
theoremₛ js_phalanx_extend_limit_height_le_l
    {ω Ω a s T Q G E Applied Degree N L D b Δ : M.Domain}
    (k : M.Domain) (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l ZC) ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c)
    (wellFounded : ∀ B J U p H R q C V,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) →
      It_system_d B J Q G U p H R → Di_limit_d U p H R q C V → Di_classes_d U H q → Wf_rel_d C V)
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Ω) (short : M.mem s Ω)
    (dropSteps : ∀ i, M.mem i D → ∃ j, M.SuccessorOf i j)
    (earlier : ∀ i c X R, M.mem i s → Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X) :
    ∃ β U Q' G' Degree' d Y S,
      M.SuccessorOf β s ∧ Js_phalanx_tables_d (ZFC.models_zf_l ZC) a β U Q' G' E Applied Degree' N L D ∧
      Js_phalanx_actual_maps_d (ZFC.models_zf_l ZC) ω a U Q' G' D ∧ It_limit_d U Q' G' s ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = s ∧ (i = s ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d) ∧
      (∀ i t, Rd_entry_d i t Degree' ↔ Rd_entry_d i t Degree ∨ i = s ∧ t = k) ∧
      (∀ i j f, M.mem j s → (It_map_d G' i j f ↔ It_map_d G i j f)) ∧
      Rd_entry_d s d Q' ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S ∧ M.TransitiveSet Y ∧ (¬ M.mem Ω Y) ∧
      ∃ δ, M.IsOrdinal δ ∧ M.MemberSubset δ Ω ∧
        ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  obtain_dep ⟨B, _, _, _, _, _, _, _, _, d, Y, S, _, _, P, readB, _, _, _, _, collapse,
    target, cone, _, _, _⟩ :=
    js_phalanx_construct_limit_l (ZFC.models_zf_l ZC) tree maps limit branch finite readDrop literal wellFounded
  obtain_dep ⟨β, U, Q', G', Degree', _, next, newTree, newMaps, cover, readU, readQ, readG, readDegree, _⟩ :=
    js_phalanx_merge_limit_l (ZFC.models_zf_l ZC) (k := k) tree maps limit branch readB cone
  have oldQ i c (hi : M.mem i s) (ic : Rd_entry_d i c Q') : Rd_entry_d i c Q := by
    rcases (readQ i c).mp ic with old | ⟨eq, _⟩
    · exact old
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s (eq ▸ hi)).elim
  have oldG i j f (hj : M.mem j s) : It_map_d G' i j f ↔ It_map_d G i j f :=
    (readG i j f).trans
      ⟨fun h => h.elim id (fun h => (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s (h.1 ▸ hj)).elim), Or.inl⟩
  have row : Rd_entry_d s d Q' := (readQ s d).mpr (Or.inr ⟨rfl, rfl⟩)
  have literalNew i c (ic : Rd_entry_d i c Q') : It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c := by
    rcases (readQ i c).mp ic with old | ⟨_, code⟩
    · exact literal i c old
    · rw [code]
      exact ⟨Y, S, target, collapse.transitive⟩
  have drops i : M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s U ∧ M.mem i D := by
    constructor
    · intro hi
      obtain ⟨hb, hd⟩ := (readDrop i).mp hi
      exact ⟨branch.subset i hb, (readU i s).mpr (Or.inr ⟨rfl, Or.inr hb⟩), hd⟩
    · rintro ⟨hi, edge, hd⟩
      rcases (readU i s).mp edge with old | ⟨_, eq | hb⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s (tree.order.bound i s old).2).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s (eq ▸ hi)).elim
      · exact (readDrop i).mpr ⟨hb, hd⟩
  have height := js_phalanx_limit_tail_height_le_l ZC newTree newMaps wΩ regular short next.predecessor_mem
    tree.last_root limit dropSteps ⟨Δ, finite, drops⟩ cover literalNew
    (fun i c X R hi ic => earlier i c X R hi (oldQ i c hi ic)) row target.1.1
  exact ⟨β, U, Q', G', Degree', d, Y, S, next, newTree, newMaps, cover, readU, readQ, readDegree, oldG,
    row, target, collapse.transitive, height.1, height.2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
