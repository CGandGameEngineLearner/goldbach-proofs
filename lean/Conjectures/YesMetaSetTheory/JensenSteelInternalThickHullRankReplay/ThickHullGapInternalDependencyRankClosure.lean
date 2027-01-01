import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapInternalDependencyLabelReplay


/-! # 4.31 原内部依赖图的秩归纳

在原秩图上分离有遗漏节点的内部阶段。最小遗漏阶段以下的原实参值
已在目标壳中，可以用原标签和原选择键回放。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_gap_internal_minimal_missing_stage_l
    {ω nodes ranks J omitted : M.Domain}
    (rankFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ranks nodes ω)
    (omittedNode : M.mem omitted nodes) (omittedOutside : ¬ M.mem omitted J) :
    ∃ stage x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x stage ranks ∧ ¬ M.mem x J ∧
      ∀ j, M.mem j stage → ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y j ranks → M.mem y J := by
  obtain_dep ⟨i, iω, omittedRank⟩ := rankFunction.2.2 omitted omittedNode
  obtainₛ bad, readBad := ⟪j ∈ ω | ∃ y,
    Formula.satisfies_orderedPairMem_iff(y, j, ranks) ∧ y ∉ J⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have iBad : M.mem i bad := (readBad i).mpr ⟨iω, omitted, omittedRank, omittedOutside⟩
  obtain_dep ⟨stage, stageBad, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) ⟨i, iBad⟩
  obtain_dep ⟨_, x, xRank, xOutside⟩ := (readBad stage).mp stageBad
  refine ⟨stage, x, xRank, xOutside, ?_⟩
  intro j before y yRank
  apply Classical.byContradiction
  intro yOutside
  have jBad : M.mem j bad := (readBad j).mpr
    ⟨rankFunction.output_mem_of_pairMember yRank, y, yRank, yOutside⟩
  exact least j jBad before

private theoremₛ js_gap_internal_label_args_into_l
    {ω source X point C T K J trace ranks rows x key
      stage previous previousSet arity args label : M.Domain}
    (row : Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point C T K trace ranks rows x key stage previous previousSet arity args label)
    (earlier : ∀ j, M.mem j stage → ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y j ranks → M.mem y J) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity J := by
  refine ⟨row.argsFunction.1, row.argsFunction.2.1, ?_⟩
  intro i hi
  obtain_dep ⟨y, _, iy⟩ := row.argsFunction.2.2 i hi
  obtain_dep ⟨j, before, yRank⟩ := row.descent i y iy
  exact ⟨y, earlier j before y yRank, iy⟩

/-- 给定一个遗漏节点，取原图上秩最小的遗漏。若它是应用结点，
返回同一选择键、原标签和已经取值于目标壳的整条原实参图。 -/
theoremₛ Js_gap_internal_finite_dependency_d.first_missing_rank_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows J omitted : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (omittedNode : M.mem omitted nodes) (omittedOutside : ¬ M.mem omitted J) :
    ∃ stage x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x stage ranks ∧ ¬ M.mem x J ∧
      (∀ j, M.mem j stage → ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y j ranks → M.mem y J) ∧
      (M.mem x seed ∨ ∃ key previous previousSet arity args label,
        Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
          ω source X point C T K trace ranks rows x key stage previous previousSet arity args label ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity J) := by
  obtain_dep ⟨stage, x, xRank, xOutside, earlier⟩ :=
    js_gap_internal_minimal_missing_stage_l V certificate.rankFunction omittedNode omittedOutside
  refine ⟨stage, x, xRank, xOutside, earlier, ?_⟩
  rcases Classical.em (M.mem x seed) with xSeed | xNotSeed
  · exact Or.inl xSeed
  · have xNodes := certificate.rankFunction.input_mem_of_pairMember xRank
    obtain_dep ⟨key, _, entry⟩ := certificate.rowFunction.2.2 x
      ((certificate.activeSpec x).mpr ⟨xNodes, xNotSeed⟩)
    obtain_dep ⟨rowStage, previous, previousSet, arity, args, label, row⟩ :=
      js_gap_internal_label_certificate_l V certificate skolem entry
    have same : rowStage = stage := certificate.rankFunction.1.2 x rowStage stage row.stageRank xRank
    subst rowStage
    exact Or.inr ⟨key, previous, previousSet, arity, args, label, row,
      js_gap_internal_label_args_into_l V row earlier⟩

/-- 在原 `K` 闭壳中，首个遗漏只能发生在种子节点。 -/
theoremₛ Js_gap_internal_finite_dependency_d.first_missing_seed_rank_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows J omitted : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J)
    (omittedNode : M.mem omitted nodes) (omittedOutside : ¬ M.mem omitted J) :
    ∃ stage x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x stage ranks ∧ M.mem x seed ∧ ¬ M.mem x J ∧
      ∀ j, M.mem j stage → ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y j ranks → M.mem y J := by
  obtain_dep ⟨stage, x, xRank, xOutside, earlier, origin⟩ :=
    Js_gap_internal_finite_dependency_d.first_missing_rank_l V
      certificate skolem omittedNode omittedOutside
  rcases origin with xSeed | ⟨key, previous, previousSet, arity, args, label, row, argsJ⟩
  · exact ⟨stage, x, xRank, xSeed, xOutside, earlier⟩
  · exact (xOutside (js_gap_internal_label_closed_step_l V row argsJ closed).2).elim

/-- 种子节点进入目标闭壳后，原秩归纳给出全部节点及每条原实参图。 -/
theoremₛ Js_gap_internal_finite_dependency_d.replay_all_ranks_l
    {ω source X point C S T D K seed hull trace value nodes active ranks rows J : M.Domain}
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace value nodes active ranks rows)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J)
    (seedNodes : ∀ x, M.mem x nodes → M.mem x seed → M.mem x J) :
    M.MemberSubset nodes J ∧
      ∀ x key, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x key rows →
        ∃ stage previous previousSet arity args label,
          Js_gap_internal_label_certificate_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
            ω source X point C T K trace ranks rows
              x key stage previous previousSet arity args label ∧
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity J := by
  have allNodes : M.MemberSubset nodes J := by
    intro omitted omittedNode
    apply Classical.byContradiction
    intro omittedOutside
    obtain_dep ⟨stage, x, xRank, xOutside, earlier, origin⟩ :=
      Js_gap_internal_finite_dependency_d.first_missing_rank_l V
        certificate skolem omittedNode omittedOutside
    rcases origin with xSeed | ⟨key, previous, previousSet, arity, args, label, row, _⟩
    · exact xOutside (seedNodes x (certificate.rankFunction.input_mem_of_pairMember xRank) xSeed)
    · exact xOutside (js_gap_internal_label_stage_step_l V row earlier closed).2
  refine ⟨allNodes, ?_⟩
  intro x key entry
  obtain_dep ⟨stage, previous, previousSet, arity, args, label, row⟩ :=
    js_gap_internal_label_certificate_l V certificate skolem entry
  exact ⟨stage, previous, previousSet, arity, args, label, row,
    js_gap_internal_label_args_into_l V row
      (fun _ _ y yRank => allNodes y (certificate.rankFunction.input_mem_of_pairMember yRank))⟩

/-- 在原历史下一厚壳上定位首个遗漏的 `ν` 种子，并保留其原秩行。 -/
theoremₛ js_thick_gap_closure_point_first_missing_seed_rank_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B source point C S ν ν₁ b₀ A J seed hull trace nodes active ranks rows : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hΩ : M.IsOrdinal Ω) (hν : M.IsOrdinal ν) (νΩ : M.mem ν Ω)
    (hν₁ : M.SuccessorOf ν₁ ν) (b₀ν : M.mem b₀ ν)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (hA : Rd_entry_d ν₁ A G) (hJ : Rd_entry_d ν₁ J H)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace ν nodes active ranks rows) :
    ∃ stage c, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c stage ranks ∧ M.mem c seed ∧ M.mem c ν ∧ ¬ M.mem c J ∧
      ∀ j, M.mem j stage → ∀ y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y j ranks → M.mem y J := by
  have ν₁Length : M.mem ν₁ length := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.hulls).input_mem_of_pairMember hJ
  have νLength := history.lengthOrdinal.transitive ν₁ ν₁Length ν hν₁.predecessor_mem
  obtain_dep ⟨upper, _, upperRow⟩ := history.gaps.2.1 ν₁ ν₁Length
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νLength
  have bνUpper := history.increasing ν ν₁ bν upper hν₁.predecessor_mem hbν upperRow
  have νUpper : M.mem ν upper := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν hbν with same | less
    · exact same.symm ▸ bνUpper
    · have upperΩ := (history.firstGaps ν₁ J upper hJ upperRow).1
      exact (hΩ.mem upperΩ).transitive bν bνUpper ν less
  have νOutside : ¬ M.mem ν J := by
    intro νJ
    have νQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ upperRow νJ νUpper
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν (hν.transitive b₀ b₀ν ν (defBelowZeroGap ν νΩ νQ))
  have nextHull := history.oldHulls ν₁ A J hA hJ
  obtain_dep ⟨stage, c, cRank, cSeed, cOutside, earlier⟩ :=
    Js_gap_internal_finite_dependency_d.first_missing_seed_rank_l V certificate
      skolem nextHull.2.2.1 certificate.root νOutside
  have cν := ((seedUnion c).mp cSeed).resolve_right (fun cA => cOutside (nextHull.1 c cA))
  exact ⟨stage, c, cRank, cSeed, cν, cOutside, earlier⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
