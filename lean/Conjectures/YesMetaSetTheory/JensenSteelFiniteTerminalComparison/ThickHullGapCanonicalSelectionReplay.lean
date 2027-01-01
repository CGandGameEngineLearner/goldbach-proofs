import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalSelectionProgram
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.ThickHullGapInternalReassignmentFormula


/-! # 4.31 规范选择守卫读回原重赋值表 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 此根在变化后的实参数组上仍读同一个原标签。 -/
theoremₛ js_gap_jensen_ordered_label_code_l
    {ω source X R point A α γ L C S T D K label a a' n F G r
      coordinate i j output pointSlot cap : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X A R)
    (levelOrdinal : M.IsOrdinal α) (level : Ja_value_d A α X)
    (orderOrdinal : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (labelT : M.mem label T) (labelCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes label a i)
    (original : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a n F r) (renamed : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a' n G r)
    (rows : ∀ k d, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) k d G ↔ M.mem k n ∧ Js_gap_rename_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω coordinate F k d)
    (move : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate ω ω) (ij : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i j coordinate)
    (capω : M.mem cap ω) (jCap : M.mem j cap) (outCap : M.mem output cap)
    (pointω : M.mem pointSlot ω) (different : output ≠ j) :
    ∃ code m H k, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code m H k ∧ Sbuild_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n G m H k ∧
      ∀ arity actual f g key y, M.mem arity ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) actual arity X →
        Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point arity actual f → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X →
        Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) output y g →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point g → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes key label actual →
        (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code g ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key y K) := by
  obtain_dep ⟨code, m, H, k, compiled, extension, read⟩ :=
    js_gap_jensen_ordered_choice_code_l (ZFC.models_zf_l V) hω model levelOrdinal level orderOrdinal order
      renamed capω jCap outCap pointω different
  have wellOrder := (ra_order_coherence_l (ZF.models_kpi_l (ZFC.models_zf_l V)) orderOrdinal order).2.1
  refine ⟨code, m, H, k, compiled, extension, ?_⟩
  intro arity actual f g key y arityω argsFn fill fn agree outRow pointRow keyCode
  exact (read g y point fn outRow pointRow).trans
    (js_gap_rename_ordered_key_iff_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) model.1 table wellOrder original renamed rows
      move ij arityω argsFn fill fn agree (fn.output_mem_of_pairMember outRow)
      labelT labelCode keyCode).symm

/-- 公共程序中的一条规范择小真值，连同实际填充和变量图。 -/
def Js_gap_internal_ordered_row_truth_d
    (ω source X point L g label actual y : M.Domain) : Prop :=
  ∃ arity a a' n F G r coordinate i j f,
    M.mem arity ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) actual arity X ∧ (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes label a i ∧
    Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a n F r ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a' n G r ∧
    (∀ k d, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) k d G ↔ M.mem k n ∧ Js_gap_rename_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω coordinate F k d) ∧
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate ω ω ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i j coordinate ∧
    Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point arity actual f ∧ Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g ∧
    Js_gap_renamed_ordered_witness_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L a' j g y

/-- 共同程序给出的择小真值交给原选择键的解码。 -/
theoremₛ js_gap_internal_reassignment_key_of_ordered_row_truth_l
    {ω source X R point L C S T D K g label actual y : M.Domain}
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) L X) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X)
    (labelT : M.mem label T) (hy : M.mem y X)
    (truth : Js_gap_internal_ordered_row_truth_d V ω source X point L g label actual y) :
    Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K label actual y := by
  obtain_dep ⟨arity, a, a', n, F, G, r, coordinate, i, j, f, arityω, argsFn,
    labelCode, original, renamed, rows, move, ij, fill, agree, minimum⟩ := truth
  obtain_dep ⟨key, keyCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total label actual
  exact ⟨key, keyCode, (js_gap_rename_ordered_key_iff_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) model table order
    original renamed rows move ij arityω argsFn fill fn agree hy labelT labelCode keyCode).mpr minimum⟩

/-- 逐应用读回规范守卫，再让原依赖证书核对秩下降和重赋值表。 -/
theoremₛ js_gap_internal_reassignment_of_ordered_row_truth_l
    {ω source X R point L C S T D K seed hull trace value nodes active ranks rows
      argumentSpace assignment arguments root g : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) L X) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X)
    (assignmentFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes X)
    (argumentsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) arguments active argumentSpace)
    (rootRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) value root assignment)
    (read : ∀ x oldKey actual y original label,
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x oldKey rows → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x actual arguments →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes oldKey label original →
      Js_gap_internal_reassignment_arguments_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment original actual ∧
        Js_gap_internal_ordered_row_truth_d V ω source X point L g label actual y) :
    Js_gap_internal_reassignment_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active trace ranks rows
      argumentSpace assignment arguments value root := by
  refine js_gap_internal_reassignment_of_graphs_l V certificate table.skolem
    assignmentFn argumentsFn rootRow ?_
  intro x oldKey actual y original label entry actualRow yRow keyCode
  obtain ⟨coordinates, truth⟩ := read x oldKey actual y original label entry actualRow yRow keyCode
  obtain_dep ⟨_, _, _, _, _, oldLabel, _, _, _, _, _, labelT, oldCode, _, _⟩ :=
    (certificate.row x oldKey entry).1
  have same := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective oldCode keyCode).1
  exact ⟨coordinates, js_gap_internal_reassignment_key_of_ordered_row_truth_l V model table order fn
    (same ▸ labelT) (assignmentFn.output_mem_of_pairMember yRow) truth⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
