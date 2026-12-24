import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion.StackSequenceComparison
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import YesMetaZFC.SetTheory.TransitiveClosure

/-! # Jensen–Steel 4.10 的原候选并序列

从原候选码的传递闭包中分离各个候选序列中的实际行。严格更高的候选
包含原候选顶点处的行，故并序列同时恢复每一层的被动部分和主动顶项。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Stacking
universe u
variable {M : Structure.{u}}

/-- 给定一个没有最高层的已比较候选集，构造其原被动序列的并。每个
    原候选的被动截取和主动顶行均从这一个集合精确回读。 -/
theoremₛ js_stack_sequence_union_l (Z : M.Models ZF) {C : M.Domain}
    (ordinal : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A → M.IsOrdinal η)
    (higher : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s C ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r C → M.mem s C →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B → Js_stack_sequence_comparison_d X η P A Y ζ Q B) :
    ∃ E, (∀ p, M.mem p E ↔ ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem p P) ∧
      Je_seq_indexed_d E ∧ ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
        Je_seq_passive_cut_d E η P ∧ Js_stack_top_rows_d E η A := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨T, tr, cT, _⟩ := ZF.tc_exists_l I Z C
  obtainₛ E, read := ⟪p ∈ T | ∃ r ∈ C, ∃ X η P A q,
    kpair0_sat_l(q, P, A) ∧ rd_triple0_sat_l(r, X, η, q) ∧ p ∈ P⟫
  have members (p : M.Domain) :
      M.mem p E ↔ ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem p P := by
    constructor
    · intro hp
      obtain_dep ⟨_, r, hr, X, η, P, A, q, pair, triple, member⟩ := (read p).mp hp
      exact ⟨r, X, η, P, A, hr, ⟨q, pair, triple⟩, member⟩
    · rintro ⟨r, X, η, P, A, hr, code, member⟩
      have inT := code.mem_l tr (tr C cT r hr)
      obtain_dep ⟨q, pair, triple⟩ := code
      exact (read p).mpr ⟨tr P inT.2.2.1 p member, r, hr, X, η, P, A, q, pair, triple, member⟩
  have strict {r s X η P A Y ζ Q B : M.Domain} (hr : M.mem r C) (hs : M.mem s C)
      (cr : Rd_quad_d r X η P A) (cs : Rd_quad_d s Y ζ Q B) (lt : M.mem η ζ) :
      Je_seq_passive_cut_d Q η P ∧ Js_stack_top_rows_d Q η A := by
    rcases comparable hr hs cr cs with eq | ⟨_, _, passive, top⟩ | ⟨_, gt, _, _⟩
    · exact (KP.mem_irrefl_d k η (eq.2.1.symm ▸ lt)).elim
    · exact ⟨passive, top⟩
    · exact (KP.mem_irrefl_d k ζ ((ordinal hs cs).transitive η lt ζ gt)).elim
  have index {r X η P A p : M.Domain} (hr : M.mem r C) (cr : Rd_quad_d r X η P A)
      (hp : M.mem p P) : Je_seq_index_below_d p η := by
    obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, lt⟩ := higher hr cr
    exact (((strict hr hs cr cs lt).1 p).mp hp).2
  refine ⟨E, members, ?_, ?_⟩
  · intro p hp
    obtain_dep ⟨r, X, η, P, A, hr, cr, pP⟩ := (members p).mp hp
    obtain_dep ⟨i, iη, κ, F, tag⟩ := index hr cr pP
    exact ⟨i, κ, F, (ordinal hr cr).mem iη, tag⟩
  · intro r X η P A hr cr
    constructor
    · intro p
      constructor
      · intro hp
        exact ⟨(members p).mpr ⟨r, X, η, P, A, hr, cr, hp⟩, index hr cr hp⟩
      · rintro ⟨hp, below⟩
        obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, pQ⟩ := (members p).mp hp
        rcases comparable hr hs cr cs with eq | ⟨_, _, low, _⟩ | ⟨_, _, high, _⟩
        · exact eq.2.2.1.symm ▸ pQ
        · exact (low p).mpr ⟨pQ, below⟩
        · exact ((high p).mp pQ).1
    · intro p
      constructor
      · intro hp
        obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, lt⟩ := higher hr cr
        obtain_dep ⟨pQ, tag⟩ := ((strict hr hs cr cs lt).2 p).mp hp
        exact ⟨(members p).mpr ⟨s, Y, ζ, Q, B, hs, cs, pQ⟩, tag⟩
      · rintro ⟨hp, κ, F, tag⟩
        obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, pQ⟩ := (members p).mp hp
        obtain_dep ⟨i, iζ, κ', F', tag'⟩ := index hs cs pQ
        have lt : M.mem η ζ := (tag'.unique_l tag).1 ▸ iζ
        exact ((strict hr hs cr cs lt).2 p).mpr ⟨pQ, κ, F, tag⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
