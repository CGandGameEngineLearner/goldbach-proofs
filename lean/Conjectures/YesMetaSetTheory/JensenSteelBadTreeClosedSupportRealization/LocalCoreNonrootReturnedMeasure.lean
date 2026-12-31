import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreCollapsingWeaselCofinality

/-! # 非根前驱的实际操作与序列行

交换点行先给出同一前驱的真实后继结构和原操作。局部比较再恢复该操作的
原载荷，序列登记遂在实际前驱行上给出明确的 Jensen 索引行。这里的临界点、
支撑和扩张子均来自原操作，不选择正规测度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 非根交换点行必来自一个真实后继，并保留该后继相对于末根的位置。 -/
theoremₛ js_local_core_nonroot_cut_move_l
    {a α T Q G E Applied Degrees N L D k cut : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T Q G E Applied Degrees N L D)
    (ak : M.mem a k) (cutRow : Rd_entry_d k cut L) :
    ∃ h p, M.mem h α ∧ M.SuccessorOf h k ∧
      (h = a ∨ M.mem h a ∨ M.mem a h) ∧ Rd_entry_d k p E := by
  obtain_dep ⟨h, hα, succ⟩ := (tree.lambda_domain k).mp ⟨cut, cutRow⟩
  have rootSide : k = a ∨ M.mem a k := Or.inr ak
  obtain_dep ⟨p, move⟩ := (tree.move_domain k).mpr ⟨rootSide, h, hα, succ⟩
  have oa := tree.order.ordinal.mem tree.last_root
  have oh := tree.order.ordinal.mem hα
  refine ⟨h, p, hα, succ, ?_, move⟩
  exact KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) oh oa

/-- 在同一非根前驱上恢复原操作载荷、实际序列行和测度比较数据。 -/
theoremₛ js_local_core_nonroot_sequence_row_l
    {ω a α T Q G E Applied Degrees N L D H Seq s k c X R d Y S κ δ cut : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T Q G E Applied Degrees N L D)
    (comparison : Js_phalanx_comparison_geometry_d (ZFC.models_zf_l ZC) ω a Q E L H)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (ak : M.mem a k) (ks : M.mem k s)
    (row : Rd_entry_d k c Q) (lateRow : Rd_entry_d s d Q)
    (code : KPair_d M c X R) (lateCode : KPair_d M d Y S)
    (next : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) X κ δ)
    (bound : δ = cut ∨ M.mem δ cut) (cutRow : Rd_entry_d k cut L) :
    ∃ h p κ₀ ℓ F A ν entry ρ,
      M.mem h α ∧ M.SuccessorOf h k ∧
      (h = a ∨ M.mem h a ∨ M.mem a h) ∧
      Rd_entry_d k p E ∧ It_payload_d p κ₀ ℓ F ∧
      Rd_entry_d k A Seq ∧ M.mem entry A ∧ Rd_triple_d entry ν κ₀ F ∧
      Rd_entry_d k ρ H ∧
      Js_phalanx_measure_comparison_d (ZFC.models_zf_l ZC) ω κ δ ρ X R Y S := by
  obtain_dep ⟨h, p, hα, succ, hcase, move⟩ :=
    js_local_core_nonroot_cut_move_l ZC tree ak cutRow
  obtain_dep ⟨κ₀, ℓ, F, ρ, payload, lengthRow, comp⟩ :=
    comparison.local_section ks row lateRow code lateCode next bound (Or.inr ak) move cutRow
  obtain_dep ⟨A, ν, entry, seqRow, entryMem, triple⟩ := sequenceMoves row code move payload
  exact ⟨h, p, κ₀, ℓ, F, A, ν, entry, ρ, hα, succ, hcase, move, payload,
    seqRow, entryMem, triple, lengthRow, comp⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
