import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapInternalFiniteDependency
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem


/-! # 4.31 原标签的内部读法

内部有限依赖证书给出实际的选择行和参数图。下面读取原公式标签，
并用同一行和阶段秩完成厚壳闭包的一步。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 原标签及原选择的见证分支或回基点分支。 -/
def Js_gap_internal_label_source_d
    (Jp : kpair_convention_l.Interpretation M)
    (ω source X point C x args label : M.Domain) : Prop :=
  ∃ a i, M.mem a C ∧ M.mem i ω ∧ Jp.Codes label a i ∧
    (Ssk_wit_d Jp ω source X point a i args x ∨
      (¬ ∃ y, M.mem y X ∧ Ssk_wit_d Jp ω source X point a i args y) ∧
        x = point)

/-- 一条内部排序行的证书。原行和选择图使用同一个键。 -/
structure Js_gap_internal_label_certificate_d
    (Jp : kpair_convention_l.Interpretation M)
    (ω source X point C T K trace ranks rows x rowKey
      stage previous previousSet arity args label : M.Domain) : Prop where
  rowEntry : M.PairMember Jp x rowKey rows
  stageRank : M.PairMember Jp x stage ranks
  successor : M.SuccessorOf stage previous
  previousRow : M.PairMember Jp previous previousSet trace
  arityMem : M.mem arity ω
  argsFunction : M.IsSetFunctionFromTo Jp args arity previousSet
  labelMem : M.mem label T
  labelCode : Jp.Codes rowKey label args
  output : M.PairMember Jp rowKey x K
  descent : ∀ i y, M.PairMember Jp i y args →
    ∃ j, M.mem j stage ∧ M.PairMember Jp y j ranks
  sourceLabel : Js_gap_internal_label_source_d Jp ω source X point C x args label

/-- 从实际原行读取阶段、实参和标签，并验证同一个选择键。 -/
theoremₛ js_gap_internal_label_certificate_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    {x rowKey : M.Domain} (entry : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x rowKey rows) :
    ∃ stage previous previousSet arity args label,
      Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K trace ranks rows x rowKey
        stage previous previousSet arity args label := by
  obtain_dep ⟨stage, previous, previousSet, arity, args, label, stageRank, successor,
    previousRow, arityMem, argsFunction, labelMem, labelCode, output, descent⟩ :=
    (certificate.row x rowKey entry).1
  obtain_dep ⟨a, aC, i, iω, sourceCode⟩ := (skolem.labels label).mp labelMem
  refine ⟨stage, previous, previousSet, arity, args, label,
    ⟨entry, stageRank, successor, previousRow, arityMem, argsFunction, labelMem,
      labelCode, output, descent, ?_⟩⟩
  exact ⟨a, i, aC, iω, sourceCode, skolem.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode labelCode output⟩

/-- 在同一原参数图及其元数上读取填充图、更新图和内部满足关系。 -/
theoremₛ js_gap_internal_label_formula_read_l
    {ω source X point C T K trace ranks rows x rowKey
      stage previous previousSet arity args label : M.Domain}
    (certificate : Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point C T K trace ranks rows x rowKey stage previous previousSet arity args label) :
    ∃ a i, M.mem a C ∧ M.mem i ω ∧ (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes label a i ∧
      ((∃ f g, M.mem arity ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X ∧
          Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point arity args f ∧ Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f i x g ∧
          Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source a g) ∨
        (¬ ∃ y, M.mem y X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point a i args y) ∧ x = point) := by
  obtain_dep ⟨a, i, aC, iω, code, selected⟩ := certificate.sourceLabel
  refine ⟨a, i, aC, iω, code, ?_⟩
  rcases selected with witness | fallback
  · obtain_dep ⟨n, f, g, hn, hs, hf, hg, hSat⟩ := witness
    have same := hs.2.1.eq (ZFC.models_zf_l V).1 certificate.argsFunction.2.1
    subst n
    exact Or.inl ⟨f, g, hn, hs, hf, hg, hSat⟩
  · exact Or.inr fallback

/-- 参数已落入厚壳时，用原选择行取得输出，并保留原选择分支。 -/
theoremₛ js_gap_internal_label_closed_step_l
    {ω source X point C T K J trace ranks rows x rowKey
      stage previous previousSet arity args label : M.Domain}
    (certificate : Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point C T K trace ranks rows x rowKey stage previous previousSet arity args label)
    (argsClosed : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity J)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J) :
    Js_gap_internal_label_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C x args label ∧ M.mem x J := by
  refine ⟨certificate.sourceLabel, ?_⟩
  exact closed x ⟨arity, args, label, rowKey, certificate.arityMem, argsClosed,
    certificate.labelMem, certificate.labelCode, certificate.output⟩

/-- 原参数图的每个坐标都指向更早内部阶段的值。 -/
theoremₛ js_gap_internal_label_descent_l
    {ω source X point C T K trace ranks rows x rowKey
      stage previous previousSet arity args label : M.Domain}
    (certificate : Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point C T K trace ranks rows x rowKey stage previous previousSet arity args label) :
    ∀ i y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y args → ∃ j, M.mem j stage ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y j ranks :=
  certificate.descent

/-- 在内部阶段归纳的一步中，将原参数图的值送入厚壳并回放原选择行。 -/
theoremₛ js_gap_internal_label_stage_step_l
    {ω source X point C T K J trace ranks rows x rowKey
      stage previous previousSet arity args label : M.Domain}
    (certificate : Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point C T K trace ranks rows x rowKey stage previous previousSet arity args label)
    (earlier : ∀ j, M.mem j stage → ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y j ranks → M.mem y J)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J) :
    Js_gap_internal_label_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C x args label ∧ M.mem x J := by
  have argsFn := certificate.argsFunction
  have argsClosed : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity J := by
    refine ⟨argsFn.1, argsFn.2.1, ?_⟩
    intro i hi
    obtain_dep ⟨y, _, iy⟩ := argsFn.2.2 i hi
    obtain_dep ⟨j, earlierStage, yRank⟩ := js_gap_internal_label_descent_l V certificate i y iy
    exact ⟨y, earlier j earlierStage y yRank, iy⟩
  exact js_gap_internal_label_closed_step_l V certificate argsClosed closed

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
