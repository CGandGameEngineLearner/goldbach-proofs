import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.ComparisonSupport_CoverLeastWitnessTreeCoordinateBound
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxCoverPrefixCertify

/-! # Claim 5.4：实际最短见证前缀的嵌套与认证并

本叶从同一原树的真实合法限制出发，在模型内构造统一坐标界和 rudimentary
闭层，再以序数首次达界选出最短截点族。较高阈值的末模型见证沿阈值包含
限制为较低目标的见证；同树最小性于是把较低最短截点放到较高最短截点
之下。最后把逐对限制以及两行到实际并表的限制一并交给既有 union 消费者。

这里不比较不同迭代策略产生的不同原树，也不假定活动临界行可删。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 较高阈值的最短截点末模型仍是较低阈值的前缀端见证。 -/
theoremₛ Js_least_witness_cut_d.witness_mono_l
    {ω a s W κ upper : M.Domain} {u v : Fin 11 → M.Domain}
    (cut : Js_least_witness_cut_d Z ω a s W upper u v)
    (bound : M.MemberSubset κ upper) :
    Js_least_witness_terminal_d Z ω W κ v := by
  obtain ⟨i, d, Y, R, last, row, model, agreement⟩ := cut.witness
  exact ⟨i, d, Y, R, last, row, model, fun x hx => agreement x (bound x hx)⟩

/-- 同一实际原树上的两个最短截点按阈值顺序给出完整的逐列前缀限制。 -/
theoremₛ js_least_witness_minimal_prefix_nesting_of_cuts_l
    {ω a s W κ upper : M.Domain} {u v w : Fin 11 → M.Domain}
    (lower : Js_least_witness_cut_d Z ω a s W κ u v)
    (higher : Js_least_witness_cut_d Z ω a s W upper u w)
    (bound : M.MemberSubset κ upper) :
    Js_cover_tree_restriction_d v w := by
  exact js_least_witness_lower_prefix_of_higher_witness_l Z lower higher.row
    higher.restriction bound higher.witness

/-- 序数最小选择源直接生产最短截点族、认证并以及所有阈值有序记录对的嵌套。
    最后一项同时给出两行到并表的真实限制，可由 union 消费者直接使用。 -/
theoremₛ js_least_witness_ordinal_source_minimal_prefix_nesting_union_l
    {ω a s C D α W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_ordinal_source_d Z ω a s C D α W u) :
    ∃ (F : M.Domain) (U : Fin 11 → M.Domain),
      Js_least_witness_cut_family_d Z ω a s F W u ∧
      Js_cover_prefix_family_d Z ω a s F ∧
      Js_cover_prefix_union_d F s U ∧
      Js_cover_tree_row_d Z ω a s U ∧
      ∀ {n r m t : M.Domain} {v w : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rd_entry_d m t F →
        Rt_tuple_d v r → Rt_tuple_d w t →
        M.MemberSubset n m →
        Js_cover_tree_restriction_d v w ∧
        Js_cover_tree_restriction_d v U ∧
        Js_cover_tree_restriction_d w U := by
  obtain_dep ⟨F, cuts⟩ := source.select_family_l Z
  have family : Js_cover_prefix_family_d Z ω a s F :=
    cuts.to_cover_prefix_family_l Z
  obtain_dep ⟨U, un, rowU⟩ := family.certified_union_l Z
  refine ⟨F, U, cuts, family, un, rowU, ?_⟩
  intro n r m t v w nr mt cv cw bound
  have lower := cuts.row_cut_l Z nr cv
  have higher := cuts.row_cut_l Z mt cw
  exact ⟨js_least_witness_minimal_prefix_nesting_of_cuts_l Z lower higher bound,
    un.restriction nr cv, un.restriction mt cw⟩

/-- 生产入口：只给同一实际原树、每个阈值的真实合法限制、阈值包含和共尾性，
    即得到 Claim 5.4 同树极限步所需的最短族、认证并和逐对嵌套。 -/
theoremₛ js_least_witness_tree_minimal_prefix_nesting_union_l
    {ω a s α W : M.Domain} {u : Fin 11 → M.Domain}
    (limit : M.IsLimitOrdinal s)
    (indexOrdinal : M.IsOrdinal α)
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
    ∃ (F : M.Domain) (U : Fin 11 → M.Domain),
      Js_least_witness_cut_family_d Z ω a s F W u ∧
      Js_cover_prefix_family_d Z ω a s F ∧
      Js_cover_prefix_union_d F s U ∧
      Js_cover_tree_row_d Z ω a s U ∧
      ∀ {n r m t : M.Domain} {v w : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rd_entry_d m t F →
        Rt_tuple_d v r → Rt_tuple_d w t →
        M.MemberSubset n m →
        Js_cover_tree_restriction_d v w ∧
        Js_cover_tree_restriction_d v U ∧
        Js_cover_tree_restriction_d w U := by
  obtain_dep ⟨_, _, source⟩ := js_least_witness_ordinal_source_of_tree_l Z
    limit indexOrdinal root ambient length legal threshold cofinal
  exact js_least_witness_ordinal_source_minimal_prefix_nesting_union_l Z source

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
