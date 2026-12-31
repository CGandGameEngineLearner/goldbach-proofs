import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 联合尝试树的实际内部 `ω` 枝：逐点读取真实结点集 `A`，并在真实关系 `R`
    上下降。这里不是有限前缀树上的 `Branch_d`。 -/
structure Ja_attempt_branch_d (ω A R rows : M.Domain) : Prop where
  function : Fn0_d ω A rows
  descent : Wf_desc_d R rows

/-- 源尝试树的真实下降链沿初等图逐点搬到目标。`hR` 是关系图本身的实际像；
    输出还记录每个源结点确实送到一个目标 `Ja_cell_d` 结点。 -/
theoremₛ ja_bounded_attempt_branch_image_l
    {ω κ K X R₀ μ K' V S₀ c d j
     T Q G E Y W z π A R T' Q' G' E' Y' W' z' π' A' R' rows : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R)
    (targetSpace : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T' Q' G' E' Y' W' z' π' A' R')
    (hA : Rd_entry_d A A' j) (hR : Rd_entry_d R R' j)
    (branch : Ja_attempt_branch_d ω A R rows) :
    ∃ rows',
      Ja_attempt_branch_d ω A' R' rows' ∧
      ∀ i x y, Rd_entry_d i x rows → Rd_entry_d i y rows' →
        Rd_entry_d x y j ∧
        Ja_cell_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π x ∧
        Ja_cell_d (kp_pair_l (ZF.modelsKP Z)) ω T' Q' G' E' Y' W' z' π' y := by
  have mapFn := fn0_of_function_l (ZF.modelsKP Z) map.1.1
  have rowsFn : Fn0_d ω X rows :=
    branch.function.mono_target_l (source.transitive A (map.1.1.input_mem_of_pairMember hA))
  obtain_dep ⟨rows', composed⟩ := cp0_exists_l (ZF.modelsKP Z) rowsFn mapFn
  have rows'Entry (i y : M.Domain) :=
    composed.entry_l (x := i) (z := y) rowsFn mapFn
  have bound (i y : M.Domain) (hiy : Rd_entry_d i y rows') : M.mem y A' := by
    obtain_dep ⟨x, hix, hxy⟩ := (rows'Entry i y).mp hiy
    exact (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mh mv hxy hA).mp
      (branch.function.bound_l hix).2
  have rows'Fn : Fn0_d ω A' rows' := composed.1.retarget_l bound
  refine ⟨rows', ⟨rows'Fn, ?_⟩, ?_⟩
  · intro i j x y hsuccessor hix hiy
    obtain_dep ⟨x₀, hix₀, hx⟩ := (rows'Entry i x).mp hix
    obtain_dep ⟨y₀, hjy₀, hy⟩ := (rows'Entry j y).mp hiy
    exact (Smap_d.entry_l Z source.omega source.transitive target.transitive
      mh mv map hy hx hR).mp (branch.descent i j x₀ y₀ hsuccessor hix₀ hjy₀)
  · intro i x y hix hiy
    obtain_dep ⟨x₀, hix₀, hx₀y⟩ := (rows'Entry i y).mp hiy
    have hxx : x₀ = x :=
      (fn0_function_l (ZF.modelsKP Z) branch.function).1.2 i x₀ x hix₀ hix
    subst x₀
    exact ⟨hx₀y,
      (space.nodes x).mp (branch.function.bound_l hix).2,
      (targetSpace.nodes y).mp (rows'Fn.bound_l hiy).2⟩

/-- 目标尝试树无真实下降枝时，源尝试树也无真实下降枝。证明实际消费上一
    theorem 生产的像链，不比较共尾枝。 -/
theoremₛ ja_bounded_attempt_no_branch_reflection_l
    {ω κ K X R₀ μ K' V S₀ c d j
     T Q G E Y W z π A R T' Q' G' E' Y' W' z' π' A' R' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R)
    (targetSpace : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T' Q' G' E' Y' W' z' π' A' R')
    (hA : Rd_entry_d A A' j) (hR : Rd_entry_d R R' j)
    (bad : ¬ ∃ rows', Ja_attempt_branch_d ω A' R' rows') :
    ¬ ∃ rows, Ja_attempt_branch_d ω A R rows := by
  rintro ⟨rows, branch⟩
  obtain_dep ⟨rows', branch', _⟩ := ja_bounded_attempt_branch_image_l Z
    source target mh mv map space targetSpace hA hR branch
  exact bad ⟨rows', branch'⟩

/-- 目标尝试树良基时，源尝试树在对象模型 DC 下也良基。 -/
theoremₛ ja_bounded_attempt_bad_tree_reflection_l
    {ω κ K X R₀ μ K' V S₀ c d j
     T Q G E Y W z π A R T' Q' G' E' Y' W' z' π' A' R' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R)
    (targetSpace : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T' Q' G' E' Y' W' z' π' A' R')
    (hA : Rd_entry_d A A' j) (hR : Rd_entry_d R R' j)
    (hDC : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (wf : Wf_rel_d A' R') :
    Wf_rel_d A R := by
  apply wf_of_no_desc_l Z hDC
  intro rows rowsFn descent
  exact ja_bounded_attempt_no_branch_reflection_l Z source target mh mv map space targetSpace hA hR
    (fun ⟨r, b⟩ => wf_no_desc_l Z target.omega wf b.function b.descent)
    ⟨rows, rowsFn, descent⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
