import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.CoverLeastWitnessCanonicalCodeCarrier

/-! # Claim 5.4：按序数最小性选择同树最短见证前缀

本文件去掉第 56 轮源结构中外加的码载体规范良序。真实合法限制仍在共同
坐标载体 `D` 上编码，并在 rudimentary 封闭载体 `C` 中分离出实际可读限制码。
对每个阈值，在模型内分离同时具有真实末模型见证和阈值包含关系的高度，取
序数最小高度。第 56 轮的同高同码定理使该高度的限制码唯一，因此无需在码
载体上再取良序最小元，直接用该唯一码作替代值。

最终族保留对同一原树任一真实末模型见证的最短性，并可交给既有
`Js_least_witness_cut_family_d.limit_legs_l` 消费。旧的允许同高度并列候选的
接口保持原样；本文件只增加一条去掉外部良序后的选择路径。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同树序数最小选择所需的原始数据。与第 56 轮载体相同，但不再包含码
    载体上的规范良序；`B` 由真实可读限制谓词在模型内分离得到。 -/
structure Js_least_witness_ordinal_source_d
    (ω a s C D α W : M.Domain) (u : Fin 11 → M.Domain) : Prop where
  limit : M.IsLimitOrdinal s
  index_ordinal : M.IsOrdinal α
  root : M.mem a s
  ambient : Js_cover_tree_row_d Z ω a s u
  length : u 0 = s
  closed : Rd_closed_d C
  carrier_mem : M.mem D C
  carrier_subset : M.MemberSubset D C
  legal : ∀ κ, M.mem κ α → ∃ w : Fin 11 → M.Domain,
    Js_cover_tree_row_d Z ω a s w ∧ Js_cover_tree_restriction_d w u ∧
      Js_least_witness_terminal_d Z ω W κ w
  inside : ∀ κ w, M.mem κ α → Js_cover_tree_row_d Z ω a s w →
    Js_cover_tree_restriction_d w u → Js_least_witness_terminal_d Z ω W κ w →
      ∀ i, M.mem (w i) D
  threshold : ∀ κ w, M.mem κ α → Js_cover_tree_row_d Z ω a s w →
    Js_cover_tree_restriction_d w u → Js_least_witness_terminal_d Z ω W κ w →
      M.mem κ (w 0)
  cofinal : ∀ i, M.mem i s → ∃ κ, M.mem κ α ∧ M.mem i κ

/-- 真实末模型见证的高度严格小于原树极限高度。 -/
theoremₛ Js_least_witness_ordinal_source_d.height_mem_l
    {ω a s C D α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_ordinal_source_d Z ω a s C D α W u)
    {κ : M.Domain} {w : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s w)
    (terminal : Js_least_witness_terminal_d Z ω W κ w) : M.mem (w 0) s := by
  have os := source.limit.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) row.tree.order.ordinal os with same | below | above
  · obtain_dep ⟨i, _, _, _, successor, _⟩ := terminal
    have successorS : M.SuccessorOf s i := same ▸ successor
    obtain_dep ⟨j, js, ij⟩ := source.limit.2.2 i successorS.predecessor_mem
    rcases (successorS j).mp js with ji | equal
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
        ((os.mem successorS.predecessor_mem).transitive j ji i ij)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
        (Z.1.eq_of_same_members j i equal ▸ ij)).elim
  · exact below
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (row.bounded s above)).elim

/-- 在 `D` 的十一元组表上分离真实可读限制，再与 `C` 相交。所得 `B`
    精确读取真实限制行，不依赖任何外给读法或码载体良序。 -/
theoremₛ Js_least_witness_ordinal_source_d.readable_codes_l
    {ω a s C D α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_ordinal_source_d Z ω a s C D α W u) :
    ∃ B, (∀ r, M.mem r B ↔ ∃ v : Fin 11 → M.Domain,
      Rt_tuple_d v r ∧ (∀ i, M.mem (v i) D) ∧
        Js_cover_tree_readable_restriction_d Z a u v) ∧
      M.MemberSubset B C := by
  obtain_dep ⟨ur, codeU⟩ := rt_tuple_exists_l (ZF.modelsKP Z) u
  obtain_dep ⟨T, _, all⟩ := rt_power_l (ZF.modelsKP Z) source.closed source.carrier_mem 10
  obtainₛ B₀, readB₀ := ⟪r ∈ T |
    Js_cover_tree_readable_restriction_code_d(a, ur, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ B, readB := ⟪r ∈ B₀ | r ∈ C⟫ using (kp_pair_l (ZF.modelsKP Z))
  have codeRead (r : M.Domain) : M.mem r B ↔ ∃ v : Fin 11 → M.Domain,
      Rt_tuple_d v r ∧ (∀ i, M.mem (v i) D) ∧
        Js_cover_tree_readable_restriction_d Z a u v := by
    rw [readB r, readB₀ r, all r]
    constructor
    · rintro ⟨⟨⟨e, codeE, _⟩, codePred⟩, _⟩
      obtain_dep ⟨v, codeV, readable⟩ :=
        (js_cover_tree_readable_restriction_code_iff_l Z codeU).mp codePred
      have eq : (fun i => (e i).val) = v := rt_tuple_inj_l codeE codeV
      exact ⟨fun i => (e i).val, codeE, fun i => (e i).property, eq.symm ▸ readable⟩
    · rintro ⟨v, code, inside, readable⟩
      have insideC : ∀ i, M.mem (v i) C := fun i => source.carrier_subset (v i) (inside i)
      have rC : M.mem r C := rd_tuple_mem_l (ZF.modelsKP Z) source.closed code insideC
      let e : Rt_env D 10 := fun i => ⟨v i, inside i⟩
      refine ⟨⟨⟨e, ?_, True.intro⟩,
        (js_cover_tree_readable_restriction_code_iff_l Z codeU).mpr ⟨v, code, readable⟩⟩, rC⟩
      simpa [e] using code
  exact ⟨B, codeRead, fun r hr => ((readB r).mp hr).2⟩

/-- 每个真实末模型见证都在实际可读码集中有码，并保留高度真性和阈值包含。 -/
theoremₛ Js_least_witness_ordinal_source_d.code_witness_l
    {ω a s C D α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_ordinal_source_d Z ω a s C D α W u)
    {B : M.Domain}
    (readB : ∀ r, M.mem r B ↔ ∃ v : Fin 11 → M.Domain,
      Rt_tuple_d v r ∧ (∀ i, M.mem (v i) D) ∧
        Js_cover_tree_readable_restriction_d Z a u v)
    {κ : M.Domain} (hκ : M.mem κ α) {w : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s w)
    (cut : Js_cover_tree_restriction_d w u)
    (terminal : Js_least_witness_terminal_d Z ω W κ w) :
    ∃ r, M.mem r B ∧ Rt_tuple_d w r ∧ M.mem (w 0) s ∧ M.mem κ (w 0) := by
  obtain_dep ⟨r, code⟩ := rt_tuple_exists_l (ZF.modelsKP Z) w
  have inside := source.inside κ w hκ row cut terminal
  have proper : M.mem (w 0) s := source.height_mem_l Z row terminal
  have readable : Js_cover_tree_readable_restriction_d Z a u w :=
    ⟨source.length.symm ▸ proper, row.tree.last_root, row.tree.order.relation,
      row.tree.models, row.tree.maps, row.map_keys, row.tree.moves, row.tree.applied,
      row.tree.degrees, row.tree.nus, row.tree.lambdas, row.predicates.2.1, cut⟩
  have hr : M.mem r B := (readB r).mpr ⟨w, code, inside, readable⟩
  exact ⟨r, hr, code, proper, source.threshold κ w hκ row cut terminal⟩

section OrdinalSelectionSyntax
variable (pairInterpretation : kpair_convention_l.Interpretation M) (ext : Extensional M)

/-- 序数最小选择记录：高度在真实可用高度中最小，且该高度的限制码唯一。
    这里没有码载体良序，也没有同高度候选的并列选择。 -/
set_predicate Js_least_witness_ordinal_selected_candidate_d /
    js_least_witness_ordinal_selected_candidate_m (s B W κ h r) in M using
    pairInterpretation, ext satisfies js_least_witness_ordinal_selected_candidate_sat_l :=
  ⟪h ∈ s ∧ r ∈ B ∧ κ ∈ h ∧
      Js_least_witness_candidate_at_height_d(W, κ, h, r) ∧
      (∀ h' ∈ s, ∀ r' ∈ B, κ ∈ h' →
        Js_least_witness_candidate_at_height_d(W, κ, h', r') →
        (Formula.satisfies_extensionalEq_iff_eq(h, h') ∨ h ∈ h')) ∧
      (∀ r' ∈ B, Js_least_witness_candidate_at_height_d(W, κ, h, r') →
        Formula.satisfies_extensionalEq_iff_eq(r', r))⟫

end OrdinalSelectionSyntax

theoremₛ js_least_witness_ordinal_selected_candidate_iff_l
    {s B W κ h r : M.Domain} :
    Js_least_witness_ordinal_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s B W κ h r ↔
      M.mem h s ∧ M.mem r B ∧ M.mem κ h ∧
        Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h r ∧
        (∀ h' r', M.mem h' s → M.mem r' B → M.mem κ h' →
          Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h' r' →
          (h = h' ∨ M.mem h h')) ∧
        (∀ r', M.mem r' B → Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h r' → r' = r) := by
  constructor
  · rintro ⟨hs, hr, hk, cand, first, unique⟩
    exact ⟨hs, hr, hk, cand, fun h' r' h's hr' => first h' h's r' hr', unique⟩
  · rintro ⟨hs, hr, hk, cand, first, unique⟩
    exact ⟨hs, hr, hk, cand, fun h' h's r' hr' => first h' r' h's hr', unique⟩

/-- 同一最小高度上的两个实际可读限制码相等。 -/
theoremₛ Js_least_witness_ordinal_source_d.candidate_code_unique_l
    {ω a s C D α W : M.Domain} {u : Fin 11 → M.Domain}
    {B κ h r t : M.Domain}
    (source : Js_least_witness_ordinal_source_d Z ω a s C D α W u)
    (readB : ∀ x, M.mem x B ↔ ∃ v : Fin 11 → M.Domain,
      Rt_tuple_d v x ∧ (∀ i, M.mem (v i) D) ∧
        Js_cover_tree_readable_restriction_d Z a u v)
    (hr : M.mem r B) (ht : M.mem t B)
    (candR : Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h r)
    (candT : Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h t) : r = t := by
  obtain_dep ⟨v, codeV, heightV, _⟩ :=
    (js_least_witness_candidate_at_height_iff_l Z (ω := ω)).mp candR
  obtain_dep ⟨w, codeW, heightW, _⟩ :=
    (js_least_witness_candidate_at_height_iff_l Z (ω := ω)).mp candT
  obtain_dep ⟨v', codeV', _, readV⟩ := (readB r).mp hr
  obtain_dep ⟨w', codeW', _, readW⟩ := (readB t).mp ht
  have eqV : v' = v := rt_tuple_inj_l codeV' codeV
  have eqW : w' = w := rt_tuple_inj_l codeW' codeW
  subst v'
  subst w'
  exact Js_cover_tree_readable_restriction_d.code_unique_l Z source.ambient readV readW
    codeV codeW (heightV.trans heightW.symm)

/-- 在真实可用高度中取序数最小元；同高同码定理随后给出唯一替代码。 -/
theoremₛ Js_least_witness_ordinal_source_d.selected_candidate_exists_l
    {ω a s C D α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_ordinal_source_d Z ω a s C D α W u)
    {B : M.Domain}
    (readB : ∀ r, M.mem r B ↔ ∃ v : Fin 11 → M.Domain,
      Rt_tuple_d v r ∧ (∀ i, M.mem (v i) D) ∧
        Js_cover_tree_readable_restriction_d Z a u v)
    {κ : M.Domain} (hκ : M.mem κ α) :
    ∃ h r, Js_least_witness_ordinal_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s B W κ h r := by
  have ext : Extensional M := Z.1
  obtainₛ H, readH := ⟪h ∈ s | κ ∈ h ∧ ∃ r ∈ B,
    Js_least_witness_candidate_at_height_d(W, κ, h, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨w, row, cut, terminal⟩ := source.legal κ hκ
  obtain_dep ⟨r₀, hr₀B, code₀, proper₀, threshold₀⟩ :=
    source.code_witness_l Z readB hκ row cut terminal
  have cand₀ : Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ (w 0) r₀ :=
    (js_least_witness_candidate_at_height_iff_l Z (ω := ω)).mpr
      ⟨w, code₀, rfl, terminal⟩
  have h₀H : M.mem (w 0) H :=
    (readH (w 0)).mpr ⟨proper₀, threshold₀, r₀, hr₀B, cand₀⟩
  obtain_dep ⟨h, hH, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨w 0, h₀H⟩
  obtain_dep ⟨hs, hκh, r, hrB, cand⟩ := (readH h).mp hH
  have first : ∀ h' r', M.mem h' s → M.mem r' B → M.mem κ h' →
      Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h' r' →
      (h = h' ∨ M.mem h h') := by
    intro h' r' h's hr'B hκh' cand'
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (source.limit.1.mem hs)
        (source.limit.1.mem h's) with same | before | after
    · exact Or.inl same
    · exact Or.inr before
    · exact (least h' ((readH h').mpr ⟨h's, hκh', ⟨r', hr'B, cand'⟩⟩) after).elim
  have unique : ∀ r', M.mem r' B →
      Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ h r' → r' = r := by
    intro r' hr'B cand'
    exact source.candidate_code_unique_l Z readB hr'B hrB cand' cand
  refine ⟨h, r, (js_least_witness_ordinal_selected_candidate_iff_l Z).mpr ?_⟩
  exact ⟨hs, hrB, hκh, cand, first, unique⟩

/-- 序数最小高度唯一；固定高度同高同码使替代码也唯一。 -/
theoremₛ Js_least_witness_ordinal_source_d.selected_candidate_unique_l
    {ω a s C D α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_ordinal_source_d Z ω a s C D α W u)
    {B κ h h' r r' : M.Domain}
    (selected : Js_least_witness_ordinal_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s B W κ h r)
    (selected' : Js_least_witness_ordinal_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s B W κ h' r') :
    h = h' ∧ r = r' := by
  obtain_dep ⟨hs, hrB, hκh, cand, first, unique⟩ :=
    (js_least_witness_ordinal_selected_candidate_iff_l Z).mp selected
  obtain_dep ⟨h's, hr'B, hκh', cand', first', unique'⟩ :=
    (js_least_witness_ordinal_selected_candidate_iff_l Z).mp selected'
  have hh : h = h' ∨ M.mem h h' := first h' r' h's hr'B hκh' cand'
  have h'h : h' = h ∨ M.mem h' h := first' h r hs hrB hκh cand
  have heightEq : h = h' := by
    rcases hh with eq | hh'
    · exact eq
    · rcases h'h with eq | h'h
      · exact eq.symm
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h
          ((source.limit.1.mem hs).transitive h' h'h h hh')).elim
  subst h'
  exact ⟨rfl, (unique r' hr'B cand').symm⟩

/-- 以序数最小高度和唯一限制码收集最短截点族。`minimal` 对同一原树的
    任一真实末模型见证成立，不只在构造时使用的那个见证上成立。 -/
theoremₛ Js_least_witness_ordinal_source_d.select_family_l
    {ω a s C D α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_ordinal_source_d Z ω a s C D α W u) :
    ∃ F, Js_least_witness_cut_family_d Z ω a s F W u := by
  have ext : Extensional M := Z.1
  obtain_dep ⟨B, readB, _⟩ := source.readable_codes_l Z
  have selectedCut {κ h r : M.Domain} (hκ : M.mem κ α)
      (selected : Js_least_witness_ordinal_selected_candidate_d (kp_pair_l (ZF.modelsKP Z)) s B W κ h r) :
      ∃ v, Rt_tuple_d v r ∧ M.mem κ (v 0) ∧
        Js_least_witness_cut_d Z ω a s W κ u v := by
    obtain_dep ⟨hs, hrB, hκh, cand, first, _⟩ :=
      (js_least_witness_ordinal_selected_candidate_iff_l Z).mp selected
    obtain_dep ⟨v, code, heightEq, terminal⟩ :=
      (js_least_witness_candidate_at_height_iff_l Z (ω := ω)).mp cand
    obtain_dep ⟨w, codeAmbient, _, readable⟩ := (readB r).mp hrB
    have eq : w = v := rt_tuple_inj_l codeAmbient code
    subst w
    refine ⟨v, code, ?_, ?_⟩
    · rw [heightEq]
      exact hκh
    · refine ⟨readable.row_l Z source.ambient, readable.restriction, terminal, ?_⟩
      intro w rowW cutW witnessW shorter
      have properW : M.mem (w 0) s := source.height_mem_l Z rowW witnessW
      obtain_dep ⟨r', hr'B, codeWitness, _, thresholdW⟩ :=
        source.code_witness_l Z readB hκ rowW cutW witnessW
      have candW : Js_least_witness_candidate_at_height_d (kp_pair_l (ZF.modelsKP Z)) W κ (w 0) r' :=
        (js_least_witness_candidate_at_height_iff_l Z (ω := ω)).mpr
          ⟨w, codeWitness, rfl, witnessW⟩
      have le := first (w 0) r' properW hr'B thresholdW candW
      have shorter' : M.mem (w 0) h := heightEq ▸ shorter
      rcases le with eq | hh
      · have loop : M.mem (w 0) (w 0) := eq ▸ shorter'
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) (w 0) loop).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h
          ((source.limit.1.mem hs).transitive (w 0) shorter' h hh)).elim
  obtainₛ F, fn, graph := ⟪κ ∈ α ↦ r ∈ B |
    ∃ h, Js_least_witness_ordinal_selected_candidate_d(s, B, W, κ, h, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro κ hκ
    obtain_dep ⟨h, r, selected⟩ := source.selected_candidate_exists_l Z readB hκ
    exact ⟨r, h, selected⟩
  case unique =>
    intro κ _ r r' hr hr'
    obtain_dep ⟨h, selected⟩ := hr
    obtain_dep ⟨h', selected'⟩ := hr'
    exact (source.selected_candidate_unique_l Z selected selected').2
  case bound =>
    intro κ r _ hr
    obtain_dep ⟨h, selected⟩ := hr
    exact ((js_least_witness_ordinal_selected_candidate_iff_l Z).mp selected).2.1
  refine ⟨F, source.limit.1, source.root, source.ambient, ?_, ?_⟩
  · intro κ r hκr
    obtain_dep ⟨p, pair, hp⟩ := hκr
    obtain_dep ⟨hκ, h, selected⟩ := (graph κ r).mp ⟨p, pair, hp⟩
    obtain_dep ⟨v, code, _, cut⟩ := selectedCut hκ selected
    exact ⟨v, code, cut⟩
  · intro i hi
    obtain_dep ⟨κ, hκα, iκ⟩ := source.cofinal i hi
    obtain_dep ⟨r, hrB, hκr⟩ := fn.2.2 κ hκα
    obtain_dep ⟨hκ, h, selected⟩ := (graph κ r).mp hκr
    obtain_dep ⟨v, code, κv, cut⟩ := selectedCut hκ selected
    exact ⟨κ, r, v, hκr, code,
      cut.row.tree.order.ordinal.transitive κ κv i iκ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
