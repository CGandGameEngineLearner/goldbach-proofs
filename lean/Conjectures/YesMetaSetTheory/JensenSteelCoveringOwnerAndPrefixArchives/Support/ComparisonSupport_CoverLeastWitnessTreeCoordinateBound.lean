import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.ComparisonSupport_CoverLeastWitnessOrdinalSelection

/-! # Claim 5.4：从同一原树构造真实前缀的统一坐标界

本文件不假定真实前缀的十一列已经落在一个外给载体中。先把原树十列图或下降集
逐列读回为原图的子集；映射图先由真实函数表读出键，再沿真实限制读回同一原映射。
高度列由原限制行的序数界控制。取原十一列的有限并 `E`，则每个真实前缀
坐标都是 `E` 的子集，故全部坐标属于 `𝒫(E)`。最后用现有 rudimentary 闭包构造
包含该幂集的闭层 `C`，直接装配 `Js_least_witness_ordinal_source_d`。

所得源可由既有 `Js_least_witness_ordinal_source_d.select_family_l` 消费；本文件
不改变原声明的行为，也不引入新的公理或提高心跳。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_fin11_cases_l {P : Fin 11 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) :
    ∀ i, P i := by
  intro i
  refine Fin.cases h0 (fun i => ?_) i
  refine Fin.cases h1 (fun i => ?_) i
  refine Fin.cases h2 (fun i => ?_) i
  refine Fin.cases h3 (fun i => ?_) i
  refine Fin.cases h4 (fun i => ?_) i
  refine Fin.cases h5 (fun i => ?_) i
  refine Fin.cases h6 (fun i => ?_) i
  refine Fin.cases h7 (fun i => ?_) i
  refine Fin.cases h8 (fun i => ?_) i
  refine Fin.cases h9 (fun i => ?_) i
  exact Fin.cases h10 (fun i => i.elim0) i

/-- 同一原树的真实限制在十列数据上逐列读回原图。映射列的键由真实映射表
    读出，不能把映射条目误当作普通二元关系成员。 -/
theoremₛ Js_cover_tree_restriction_d.column_subset_l
    {ω a s : M.Domain} {u w : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s w)
    (cut : Js_cover_tree_restriction_d w u) :
    ∀ i, i = 0 ∨ M.MemberSubset (w i) (u i) := by
  have edge_mem {H entry i j : M.Domain} (tag : KPair_d M entry i j)
      (edge : Rd_entry_d i j H) : M.mem entry H := by
    obtain_dep ⟨q, hq, hqH⟩ := edge
    exact kpair_unique_l M Z.1 hq tag ▸ hqH
  have orderSubset : M.MemberSubset (w 1) (u 1) := by
    intro entry hEntry
    obtain_dep ⟨i, j, pair⟩ := row.tree.order.relation entry hEntry
    exact edge_mem pair (((cut.tables.order i j).mp ⟨entry, pair, hEntry⟩).1)
  have modelSubset : M.MemberSubset (w 2) (u 2) := by
    intro entry hEntry
    obtain_dep ⟨i, model, pair⟩ := row.tree.models.1 entry hEntry
    exact edge_mem pair (((cut.tables.model i model).mp ⟨entry, pair, hEntry⟩).2)
  have mapRd {H r i j f : M.Domain} (key : KPair_d M r i j) :
      Rd_entry_d r f H ↔ It_map_d H i j f := by
    constructor
    · intro entry
      exact ⟨r, key, entry⟩
    · rintro ⟨q, hq, entry⟩
      exact kpair_unique_l M Z.1 hq key ▸ entry
  have mapSubset : M.MemberSubset (w 3) (u 3) := by
    intro entry hEntry
    obtain_dep ⟨key, image, pair⟩ := row.tree.maps.1 entry hEntry
    obtain_dep ⟨i, j, keyPair⟩ := row.map_keys key image ⟨entry, pair, hEntry⟩
    have old := ((cut.tables.map i j image).mp
      ((mapRd keyPair).mp ⟨entry, pair, hEntry⟩)).2
    obtain_dep ⟨q, hq, hqU⟩ := (mapRd keyPair).mpr old
    exact kpair_unique_l M Z.1 hq pair ▸ hqU
  have moveSubset : M.MemberSubset (w 4) (u 4) := by
    intro entry hEntry
    obtain_dep ⟨i, payload, pair⟩ := row.tree.moves.1 entry hEntry
    exact edge_mem pair (((cut.tables.move i payload).mp ⟨entry, pair, hEntry⟩).2)
  have appliedSubset : M.MemberSubset (w 5) (u 5) := by
    intro entry hEntry
    obtain_dep ⟨j, payload, pair⟩ := row.tree.applied.1 entry hEntry
    exact edge_mem pair (((cut.tables.applied j payload).mp ⟨entry, pair, hEntry⟩).2)
  have degreeSubset : M.MemberSubset (w 6) (u 6) := by
    intro entry hEntry
    obtain_dep ⟨j, degree, pair⟩ := row.tree.degrees.1 entry hEntry
    exact edge_mem pair (((cut.tables.degree j degree).mp ⟨entry, pair, hEntry⟩).2)
  have nuSubset : M.MemberSubset (w 7) (u 7) := by
    intro entry hEntry
    obtain_dep ⟨i, nu, pair⟩ := row.tree.nus.1 entry hEntry
    exact edge_mem pair (((cut.tables.nu i nu).mp ⟨entry, pair, hEntry⟩).2)
  have lambdaSubset : M.MemberSubset (w 8) (u 8) := by
    intro entry hEntry
    obtain_dep ⟨i, lambdaValue, pair⟩ := row.tree.lambdas.1 entry hEntry
    exact edge_mem pair (((cut.tables.lambda i lambdaValue).mp ⟨entry, pair, hEntry⟩).2)
  have dropSubset : M.MemberSubset (w 9) (u 9) := by
    intro i hi
    exact ((cut.tables.drop i).mp hi).1
  have predicateSubset : M.MemberSubset (w 10) (u 10) := by
    intro entry hEntry
    obtain_dep ⟨i, predicate, pair⟩ := row.predicates.2.1.1 entry hEntry
    exact edge_mem pair (((cut.predicates i predicate).mp ⟨entry, pair, hEntry⟩).2)
  intro i
  refine js_fin11_cases_l (P := fun j => j = 0 ∨ M.MemberSubset (w j) (u j))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  · exact Or.inl rfl
  · exact Or.inr orderSubset
  · exact Or.inr modelSubset
  · exact Or.inr mapSubset
  · exact Or.inr moveSubset
  · exact Or.inr appliedSubset
  · exact Or.inr degreeSubset
  · exact Or.inr nuSubset
  · exact Or.inr lambdaSubset
  · exact Or.inr dropSubset
  · exact Or.inr predicateSubset

/-- 原十一列的有限并的幂集统一承载每个真实前缀的十一列。 -/
theoremₛ js_least_witness_tree_coordinate_carrier_l
    {ω a s : M.Domain} {u : Fin 11 → M.Domain}
    (length : u 0 = s) :
    ∃ D, ∀ w : Fin 11 → M.Domain,
      Js_cover_tree_row_d Z ω a s w → Js_cover_tree_restriction_d w u →
      ∀ i, M.mem (w i) D := by
  obtainₛ E₁, union₁ := ⟪(u 0) ∪ (u 1)⟫
  obtainₛ E₂, union₂ := ⟪E₁ ∪ (u 2)⟫
  obtainₛ E₃, union₃ := ⟪E₂ ∪ (u 3)⟫
  obtainₛ E₄, union₄ := ⟪E₃ ∪ (u 4)⟫
  obtainₛ E₅, union₅ := ⟪E₄ ∪ (u 5)⟫
  obtainₛ E₆, union₆ := ⟪E₅ ∪ (u 6)⟫
  obtainₛ E₇, union₇ := ⟪E₆ ∪ (u 7)⟫
  obtainₛ E₈, union₈ := ⟪E₇ ∪ (u 8)⟫
  obtainₛ E₉, union₉ := ⟪E₈ ∪ (u 9)⟫
  obtainₛ E₁₀, union₁₀ := ⟪E₉ ∪ (u 10)⟫
  obtainₛ D, power := ⟪𝒫(E₁₀)⟫
  have element_mem : ∀ i x, M.mem x (u i) → M.mem x E₁₀ := by
    intro i
    refine js_fin11_cases_l (P := fun j => ∀ x, M.mem x (u j) → M.mem x E₁₀)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
    all_goals
      intro x hx
      rw [union₁₀ x, union₉ x, union₈ x, union₇ x, union₆ x, union₅ x,
        union₄ x, union₃ x, union₂ x, union₁ x]
      simp [hx]
  refine ⟨D, ?_⟩
  intro w row cut i
  have heightSubset : M.MemberSubset (w 0) (u 0) := length.symm ▸ row.bounded
  rcases Js_cover_tree_restriction_d.column_subset_l Z row cut i with rfl | sub
  · exact (power (w 0)).mpr (fun x hx => element_mem 0 x (heightSubset x hx))
  · exact (power (w i)).mpr (fun x hx => element_mem i x (sub x hx))

/-- 从实际原树数据装配序数最小选择源；`C` 与 `D` 都由模型内构造产生，
    不再要求调用方提供共同坐标载体。 -/
theoremₛ js_least_witness_ordinal_source_of_tree_l
    {ω a s α W : M.Domain} {u : Fin 11 → M.Domain}
    (limit : M.IsLimitOrdinal s)
    (index_ordinal : M.IsOrdinal α)
    (root : M.mem a s)
    (ambient : Js_cover_tree_row_d Z ω a s u)
    (length : u 0 = s)
    (legal : ∀ κ, M.mem κ α → ∃ w : Fin 11 → M.Domain,
      Js_cover_tree_row_d Z ω a s w ∧ Js_cover_tree_restriction_d w u ∧
        Js_least_witness_terminal_d Z ω W κ w)
    (threshold : ∀ κ w, M.mem κ α → Js_cover_tree_row_d Z ω a s w →
      Js_cover_tree_restriction_d w u → Js_least_witness_terminal_d Z ω W κ w →
      M.mem κ (w 0))
    (cofinal : ∀ i, M.mem i s → ∃ κ, M.mem κ α ∧ M.mem i κ) :
    ∃ C D, Js_least_witness_ordinal_source_d Z ω a s C D α W u := by
  obtain_dep ⟨D, inside⟩ := js_least_witness_tree_coordinate_carrier_l Z (ω := ω) (a := a) length
  obtainₛ U, seed := ⟪succₛ(D)⟫
  obtain_dep ⟨C, closure⟩ := rd_closure_exists_l (ZF.models_kpi_l Z) U
  have spec := rd_closure_spec_l (ZF.models_kpi_l Z) closure
  exact ⟨C, D, limit, index_ordinal, root, ambient, length, spec.1,
    spec.2.1 D seed.predecessor_mem,
    fun x hx => spec.2.1 x ((seed x).mpr (Or.inl hx)), legal,
    fun _ w _ row cut _ => inside w row cut, threshold, cofinal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
