import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.PhalanxCoverPrefixCertify

/-! # Claim 5.4 的同树共尾分支并

内部记录列首先为每个已相容的最短前缀给出一棵实际共尾分支，并记录截取
相容性。对记录关系作内部分离，实际取得这些分支的并；共尾性来自前缀覆盖，
线性来自截取相容性，向下闭合来自原分支与原表限制。这里不假定最终
分支集存在，也不比较不同策略选出的不同原树。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一原树的最短前缀族，连同内部的分支记录和截取相容性。`B` 的每个
    条目把一条原记录码读回为该前缀的实际共尾分支。 -/
structure Js_cover_branch_source_d
    (Z : M.Models ZF) (ω a s F B W : M.Domain)
    (u : Fin 11 → M.Domain) : Prop where
  family : Js_least_witness_cut_family_d Z ω a s F W u
  total : ∀ n r, Rd_entry_d n r F → ∃ β, Rd_entry_d r β B
  records : ∀ r β, Rd_entry_d r β B → ∃ n, ∃ v : Fin 11 → M.Domain,
    Rd_entry_d n r F ∧ Rt_tuple_d v r
  branch : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {β : M.Domain},
    Rd_entry_d n r F → Rt_tuple_d v r → Rd_entry_d r β B →
    It_branch_d (v 0) (v 1) β
  coherent : ∀ {n r m t : M.Domain} {v w : Fin 11 → M.Domain} {β γ : M.Domain},
    Rd_entry_d n r F → Rd_entry_d m t F →
    Rt_tuple_d v r → Rt_tuple_d w t →
    Rd_entry_d r β B → Rd_entry_d t γ B →
    M.MemberSubset (v 0) (w 0) → M.MemberSubset β γ

/-- 从内部分支记录实际分离出并集，并在认证并表的原树序中证明它是共尾分支。 -/
theoremₛ Js_cover_branch_source_d.union_l
    {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_branch_source_d Z ω a s F B W u)
    {U : Fin 11 → M.Domain} (un : Js_cover_prefix_union_d F s U) :
    ∃ b, It_branch_d s (U 1) b := by
  obtainₛ b, hb := ⟪x ∈ s | ∃ r β, rd_entry0_sat_l(r, β, B) ∧ x ∈ β⟫ using (kp_pair_l (ZF.modelsKP Z))
  have bounded_of {r β : M.Domain} (rβ : Rd_entry_d r β B) {x : M.Domain}
      (hx : M.mem x β) : M.mem x s := by
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    have row := source.family.row_cut_l Z nr code
    exact row.row.bounded x ((source.branch nr code rβ).subset x hx)
  have mem_of {r β : M.Domain} (rβ : Rd_entry_d r β B) {x : M.Domain}
      (hx : M.mem x β) : M.mem x b :=
    (hb x).mpr ⟨bounded_of rβ hx, r, β, rβ, hx⟩
  refine ⟨b, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact ((hb x).mp hx).1
  · intro i j hi hj
    obtain_dep ⟨r, β, rβ, hiβ⟩ := ((hb i).mp hi).2
    obtain_dep ⟨t, γ, tγ, hjγ⟩ := ((hb j).mp hj).2
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    obtain_dep ⟨m, w, mt, cw⟩ := source.records t γ tγ
    have bw := source.branch mt cw tγ
    have cutw := un.restriction mt cw
    have ov := (source.family.row_cut_l Z nr code).row.tree.order.ordinal
    have ow := (source.family.row_cut_l Z mt cw).row.tree.order.ordinal
    have comparable : M.MemberSubset (v 0) (w 0) ∨ M.MemberSubset (w 0) (v 0) := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ov ow with eq | lt | gt
      · exact Or.inl (fun x hx => eq ▸ hx)
      · exact Or.inl (ow.transitive (v 0) lt)
      · exact Or.inr (ov.transitive (w 0) gt)
    rcases comparable with vw | wv
    · have hiγ := source.coherent nr mt code cw rβ tγ vw i hiβ
      rcases bw.chain i j hiγ hjγ with ij | ji
      · exact Or.inl ((cutw.tables.order i j).mp ij).1
      · exact Or.inr ((cutw.tables.order j i).mp ji).1
    · have bv := source.branch nr code rβ
      have hjβ := source.coherent mt nr cw code tγ rβ wv j hjγ
      have cutv := un.restriction nr code
      rcases bv.chain i j hiβ hjβ with ij | ji
      · exact Or.inl ((cutv.tables.order i j).mp ij).1
      · exact Or.inr ((cutv.tables.order j i).mp ji).1
  · intro i j ij hj
    obtain_dep ⟨r, β, rβ, hjβ⟩ := ((hb j).mp hj).2
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    have branch := source.branch nr code rβ
    have cut := un.restriction nr code
    have ijOld := (cut.tables.order i j).mpr ⟨ij, branch.subset j hjβ⟩
    exact mem_of rβ (branch.down i j ijOld hjβ)
  · intro ξ hξ
    obtain_dep ⟨n, r, v, nr, code, ξv⟩ := source.family.covers ξ hξ
    obtain_dep ⟨β, rβ⟩ := source.total n r nr
    obtain_dep ⟨j, hjβ, ξj⟩ := (source.branch nr code rβ).cofinal ξ ξv
    exact ⟨j, mem_of rβ hjβ, ξj⟩

/-- 认证并表与实际分支同时交付；`branch` 可直接填入
    `Js_cover_prefix_union_d.extend_limit_l` 的分支参数。 -/
theoremₛ Js_cover_branch_source_d.certified_branch_l
    {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_branch_source_d Z ω a s F B W u) :
    ∃ U b, Js_cover_prefix_union_d F s U ∧
      Js_cover_tree_row_d Z ω a s U ∧ It_branch_d s (U 1) b := by
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨U, un, row⟩ := family.certified_union_l Z
  obtain_dep ⟨b, branch⟩ := source.union_l Z un
  exact ⟨U, b, un, row, branch⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
