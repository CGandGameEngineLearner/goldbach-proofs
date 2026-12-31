import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyHighLabelSchedule

/-! # 从规范限制行构造内部调度分支

第 n 行是由高初段嵌入在源枚举 n-前缀上的唯一限制。先在源的有界幂集中
分离这一行关系，得到实际函数图；其每个 n-前缀都是同一调度树的结点。
最后把该实际分支交给既有的序数标号并集消费者。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 规范限制行的有界原公式；唯一性由 `js_long_high_row_unique_l` 给出。 -/
set_predicate Js_long_high_row_at_d / js_long_high_row_at_m
    (PA α O enumeration f n row) in M using Z.1 :=
  ⟪∃ D ∈ PA, D ⊆ α ∧ fn0_sat_l(D, O, row) ∧
    (∀ x ∈ α, ∀ a ∈ O, rd_entry0_sat_l(x, a, row) ↔
      x ∈ D ∧ rd_entry0_sat_l(x, a, f)) ∧
    (∀ x ∈ α, x ∈ D ↔ ∃ i ∈ n, rd_entry0_sat_l(i, x, enumeration))⟫

section
include Z

theoremₛ js_long_high_row_at_delta_l {d}
    (PA α O enumeration f n row : Term d) :
    (js_long_high_row_at_m PA α O enumeration f n row).IsDelta0 := by
  unfold js_long_high_row_at_m
  repeat first
    | exact fn0_delta_l ..
    | exact rd_entry0_delta_l ..
    | exact Formula.IsDelta0.mem ..
    | exact Formula.IsDelta0.atom _ (by trivial) _
    | apply Formula.IsDelta0.conj
    | apply Formula.IsDelta0.existsMem
    | apply Formula.IsDelta0.forallMem
    | apply Formula.IsDelta0.iff

theoremₛ js_long_high_row_at_iff_l
    {ω PA α O V enumeration f n row : M.Domain}
    (high : Js_long_initial_height_d α O V f)
    (hPA : M.IsPowerSetOf PA α)
    (enumerationFn : Fn0_d ω α enumeration) :
    Js_long_high_row_at_d PA α O enumeration f n row ↔
      Nonempty (Js_long_high_row_d α O V enumeration f n row) := by
  constructor
  · rintro ⟨D, _, hsub, hfn, hentry, hsource⟩
    have hfnF := fn0_function_l (ZF.modelsKP Z) hfn
    refine ⟨⟨D, hfn, ?_, ?_⟩⟩
    · intro x a
      constructor
      · intro hxa
        have hxD := hfnF.input_mem_of_pairMember hxa
        have hxα := hsub x hxD
        have haO := hfnF.output_mem_of_pairMember hxa
        exact (hentry x hxα a haO).mp hxa
      · rintro ⟨hxD, hxa⟩
        have hxα := hsub x hxD
        have haO := (fn0_function_l (ZF.modelsKP Z) high.graph).output_mem_of_pairMember hxa
        exact (hentry x hxα a haO).mpr ⟨hxD, hxa⟩
    · intro x
      constructor
      · intro hx
        exact (hsource x (hsub x hx)).mp hx
      · rintro ⟨i, hi, hix⟩
        exact (hsource x (enumerationFn.bound_l hix).2).mpr ⟨i, hi, hix⟩
  · rintro ⟨hrow⟩
    have hsub : M.MemberSubset hrow.carrier α := by
      intro x hx
      obtain_dep ⟨i, _, hix⟩ := (hrow.source x).mp hx
      exact (enumerationFn.bound_l hix).2
    exact ⟨hrow.carrier, (hPA hrow.carrier).mpr hsub, hsub, hrow.function,
      fun x _ a _ => hrow.entry x a, fun x _ => hrow.source x⟩

/-- 有界行关系全定义且单值，故在源内实际选出一个 `ω → Pool` 函数图。 -/
theoremₛ js_long_high_row_graph_l
    {ω PA α O V enumeration targetEnumeration f Pool pairs : M.Domain}
    (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (hPA : M.IsPowerSetOf PA α)
    (pairRead : ∀ p, M.mem p pairs ↔
      ∃ x, M.mem x α ∧ ∃ a, M.mem a O ∧ KPair_d M p x a)
    (poolRead : ∀ row, M.mem row Pool ↔ M.MemberSubset row pairs) :
    ∃ rows, Fn0_d ω Pool rows ∧
      ∀ n row, Rd_entry_d n row rows ↔
        M.mem n ω ∧ Js_long_high_row_at_d PA α O enumeration f n row := by
  have rowType n row :=
    js_long_high_row_at_iff_l Z high hPA henum.source (V := V) (n := n) (row := row)
  obtainₛ rows, hrows, hread :=
    ⟪n ∈ ω ↦ row ∈ Pool |
      js_long_high_row_at_sat_l(PA, α, O, enumeration, f, n, row)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro n _
    obtain_dep ⟨row, hrow⟩ := js_long_high_row_exists_l Z high henum.source
    exact ⟨row, (rowType n row).mpr hrow⟩
  case unique =>
    intro n _ row next hrow hnext
    obtain ⟨current⟩ := (rowType n row).mp hrow
    obtain ⟨other⟩ := (rowType n next).mp hnext
    exact js_long_high_row_unique_l Z current other
  case bound =>
    intro n row _ hrow
    obtain ⟨current⟩ := (rowType n row).mp hrow
    exact Js_long_high_row_d.mem_pool_l Z henum.source current pairRead poolRead
  refine ⟨rows, fn0_of_function_l (ZF.modelsKP Z) hrows, ?_⟩
  intro n row
  exact hread n row

/-- 行函数在任意内部自然数长度上的规范限制，都是同一实际调度树的结点。 -/
theoremₛ js_long_high_row_graph_prefix_tree_l
    {ω PA α O V enumeration targetEnumeration f tests Pool Seq T n s : M.Domain}
    (hω : M.IsOmega ω) (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (hPA : M.IsPowerSetOf PA α)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq)
    (treeSpec : ∀ seq, M.mem seq T ↔ M.mem seq Seq ∧
      Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq)
    (test : ∀ i row, Rd_entry_d i row tests ↔
      M.mem i ω ∧ Js_long_ordinal_label_row_d α O V enumeration i row)
    (rows : M.Domain) (hrows : Fn0_d ω Pool rows)
    (hread : ∀ n row, Rd_entry_d n row rows ↔
      M.mem n ω ∧ Js_long_high_row_at_d PA α O enumeration f n row)
    (hn : M.mem n ω) (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n Pool)
    (hsr : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s rows n) :
    M.mem s T := by
  have hrecord : Js_long_high_record_d ω α O V enumeration f n Pool s := by
    refine ⟨hn, fn0_of_function_l (ZF.modelsKP Z) hs, ?_⟩
    intro k row hkr
    have hsub := (ds_restrict_iff_l (kp_pair_l (ZF.modelsKP Z)) hs (fn0_function_l (ZF.modelsKP Z) hrows).1).mp hsr
    have hkrRows : Rd_entry_d k row rows := by
      obtain_dep ⟨p, tag, hp⟩ := hkr
      exact ⟨p, tag, hsub p hp⟩
    exact (js_long_high_row_at_iff_l Z high hPA henum.source (V := V)).mp
      ((hread k row).mp hkrRows).2
  exact js_long_high_record_tree_node_l Z hω high henum space treeSpec hrecord test

/-- 规范行函数本身就是有限调度树的实际内部 `ω` 分支。 -/
theoremₛ js_long_high_row_graph_branch_l
    {ω PA α O V enumeration targetEnumeration f tests Pool Seq T : M.Domain}
    (hω : M.IsOmega ω) (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (hPA : M.IsPowerSetOf PA α)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq)
    (treeSpec : ∀ seq, M.mem seq T ↔ M.mem seq Seq ∧
      Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq)
    (test : ∀ i row, Rd_entry_d i row tests ↔
      M.mem i ω ∧ Js_long_ordinal_label_row_d α O V enumeration i row)
    (rows : M.Domain) (hrows : Fn0_d ω Pool rows)
    (hread : ∀ n row, Rd_entry_d n row rows ↔
      M.mem n ω ∧ Js_long_high_row_at_d PA α O enumeration f n row) :
    Branch_d Seq T rows := by
  intro s hs hsub
  obtain_dep ⟨n, hn, hs⟩ := (space s).mp hs
  apply js_long_high_row_graph_prefix_tree_l Z hω high henum hPA space treeSpec test
    rows hrows hread hn hs
  exact (ds_restrict_iff_l (kp_pair_l (ZF.modelsKP Z)) hs (fn0_function_l (ZF.modelsKP Z) hrows).1).mpr hsub

/-- 构造实际调度树和分支，并调用真正的序数标号分支消费者。 -/
theoremₛ js_long_high_schedule_label_l
    {ω α O V enumeration targetEnumeration f tests B Q q C : M.Domain}
    (hω : M.IsOmega ω) (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (quotient : Js_long_branch_ordinals_d B Q q C V O)
    (test : ∀ n row, Rd_entry_d n row tests ↔
      M.mem n ω ∧ Js_long_ordinal_label_row_d α O V enumeration n row) :
    ∃ Pool Seq T rows label,
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq ∧ Tree_d Seq T ∧
      (∀ seq, M.mem seq T ↔ M.mem seq Seq ∧
        Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq) ∧
      Fn0_d ω Pool rows ∧ Branch_d Seq T rows ∧
      Js_long_initial_height_d α O V label ∧
      ∀ x a, Rd_entry_d x a label ↔
        ∃ n row, Rd_entry_d n row rows ∧ Rd_entry_d x a row := by
  obtain_dep ⟨pairs, Pool, Seq, T, pairRead, poolRead, space, tree, treeSpec⟩ :=
    js_long_high_schedule_tree_power_pool_l Z (hω := hω) (α := α) (O := O)
      (V := V) (targetEnumeration := targetEnumeration) (tests := tests)
  obtainₛ PA, hPA := ⟪𝒫(α)⟫ via Z
  obtain_dep ⟨rows, hrows, hread⟩ :=
    js_long_high_row_graph_l Z high henum hPA pairRead poolRead
  have hbranch : Branch_d Seq T rows :=
    js_long_high_row_graph_branch_l Z hω high henum hPA space treeSpec test
      rows hrows hread
  obtain_dep ⟨label, hlabel, hentry⟩ :=
    js_long_ordinal_label_schedule_branch_l Z hω high.ordinal quotient
      henum.source_cover henum.target_cover space tree treeSpec test rows
      (fn0_function_l (ZF.modelsKP Z) hrows) hbranch
  exact ⟨Pool, Seq, T, rows, label, space, tree, treeSpec, hrows, hbranch,
    hlabel, hentry⟩

end
end YesMetaZFC.SetTheory.InnerModel.NoWoodin
