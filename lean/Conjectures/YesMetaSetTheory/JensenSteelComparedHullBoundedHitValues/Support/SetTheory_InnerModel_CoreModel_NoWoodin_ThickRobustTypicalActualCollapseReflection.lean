import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageGapReadback


/-!
# Lemma 4.31: source-bound readback for the actual-collapse pair

The separated-pair producer keeps the concrete canonical descriptions coming
from the actual collapse data.  The source tables below identify their target
and low-enumeration readbacks by functionality.  The downstream typical-data
fields are then transported to those concrete descriptions; no equality
between a source row and a canonical description is assumed.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Raw source rows for the target and low-enumeration readbacks of a canonical
pair.  The readback rows and the named source rows are both retained so that
functionality proves their equality. -/
structure Js_robust_typical_source_bound_pair_rows_d
    (ω source X R u C S T₀ D₀ K T term J Γ S₄ ν
      targetPool targets lowEnumPool lowEnums : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel) : Type u where
  targetsFn : Fn0_d S₄ targetPool targets
  lowEnumsFn : Fn0_d S₄ lowEnumPool lowEnums
  earlierTarget : M.Domain
  laterTarget : M.Domain
  earlierLowEnum : M.Domain
  laterLowEnum : M.Domain
  earlierTargetRow : Rd_entry_d pair.earlier.stage earlierTarget targets
  laterTargetRow : Rd_entry_d pair.later.stage laterTarget targets
  earlierLowEnumRow : Rd_entry_d pair.earlier.stage earlierLowEnum lowEnums
  laterLowEnumRow : Rd_entry_d pair.later.stage laterLowEnum lowEnums
  earlierTargetReadback : Rd_entry_d pair.earlier.stage pair.earlier.sigmaImage targets
  laterTargetReadback : Rd_entry_d pair.later.stage pair.later.sigmaImage targets
  earlierLowEnumReadback : Rd_entry_d pair.earlier.stage pair.earlier.lowEnum lowEnums
  laterLowEnumReadback : Rd_entry_d pair.later.stage pair.later.lowEnum lowEnums

/-- Source functionality identifies each named source row with the concrete
canonical readback at the same stage. -/
theoremₛ js_robust_typical_source_bound_pair_readback_l
    {ω source X R u C S T₀ D₀ K T term J Γ S₄ ν
      targetPool targets lowEnumPool lowEnums : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    {pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel}
    (rows : Js_robust_typical_source_bound_pair_rows_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν
      targetPool targets lowEnumPool lowEnums sourceModel pair) :
    rows.earlierTarget = pair.earlier.sigmaImage ∧
    rows.laterTarget = pair.later.sigmaImage ∧
    rows.earlierLowEnum = pair.earlier.lowEnum ∧
    rows.laterLowEnum = pair.later.lowEnum := by
  have htargets := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) rows.targetsFn
  have hlows := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) rows.lowEnumsFn
  exact ⟨htargets.1.2 _ _ _ rows.earlierTargetRow rows.earlierTargetReadback,
    htargets.1.2 _ _ _ rows.laterTargetRow rows.laterTargetReadback,
    hlows.1.2 _ _ _ rows.earlierLowEnumRow rows.earlierLowEnumReadback,
    hlows.1.2 _ _ _ rows.laterLowEnumRow rows.laterLowEnumReadback⟩

/-- The remaining paper data for the downstream typical-object consumer,
stated on the named source rows rather than on the canonical descriptions. -/
structure Js_robust_typical_source_bound_typical_source_d
    (ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ
      targetPool targets lowEnumPool lowEnums : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel) : Type u where
  rows : Js_robust_typical_source_bound_pair_rows_d V
    ω source X R u C S T₀ D₀ K T term J Γ S₄ ν
    targetPool targets lowEnumPool lowEnums sourceModel pair
  hbJ : M.mem b J
  hinputB : M.mem pair.earlier.input b
  hlowB : M.MemberSubset pair.earlier.low b
  lowIndex : M.Domain
  hlowIndexω : M.mem lowIndex ω
  hlowν : Rd_entry_d lowIndex θν rows.laterLowEnum
  hlowξ : Rd_entry_d lowIndex θξ rows.earlierLowEnum
  hposν : M.mem θν rows.laterTarget
  hpattern : M.mem θν rows.laterTarget ↔ M.mem θξ rows.earlierTarget
  hfail : ¬ M.mem θξ rows.laterTarget

/-- Transport the source-bound typical data to the exact structure consumed by
the reflected-disagreement theorem. -/
noncomputable def js_robust_typical_typical_data_of_source_bound_l
    {ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ
      targetPool targets lowEnumPool lowEnums : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    {pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel}
    (data : Js_robust_typical_source_bound_typical_source_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ
      targetPool targets lowEnumPool lowEnums sourceModel pair) :
    Js_robust_typical_separated_pair_typical_data_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ data.lowIndex
      sourceModel pair := by
  obtain_dep ⟨heTarget, hlTarget, heLow, hlLow⟩ :=
    js_robust_typical_source_bound_pair_readback_l V data.rows
  have heMap : data.rows.earlierTarget =
      pair.earlier.sigmaMap pair.earlier.sigmaArgument :=
    heTarget.trans pair.earlier.sigmaImageEq
  have hlMap : data.rows.laterTarget =
      pair.later.sigmaMap pair.later.sigmaArgument :=
    hlTarget.trans pair.later.sigmaImageEq
  refine
    { hbJ := data.hbJ
      hinputB := data.hinputB
      hlowB := data.hlowB
      hlowIndexω := data.hlowIndexω
      hlowν := ?_
      hlowξ := ?_
      hposν := ?_
      hpattern := ?_
      hfail := ?_ }
  · rw [← hlLow]
    exact data.hlowν
  · rw [← heLow]
    exact data.hlowξ
  · rw [← hlMap]
    exact data.hposν
  · rw [← hlMap, ← heMap]
    exact data.hpattern
  · rw [← hlMap]
    exact data.hfail

/-- The actual-collapse stationary selector, strengthened by the exact
description readbacks at the two selected stages. -/
theoremₛ js_robust_typical_actual_collapse_readback_pair_l
    {ω Ω S₄ Γ source X R u C S T₀ D₀ K T term J alpha : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hS₄ : Oc_stationary_d Ω S₄)
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel)
    (stageAlpha : ∀ stage hstage,
      (collapseData stage hstage).description.alpha = alpha)
    (gammaTransitive : M.TransitiveSet Γ)
    (carrierMem : ∀ stage hstage,
      M.mem (collapseData stage hstage).description.parameterCarrier Γ)
    (carrierNested : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (hξν : M.mem ξ ν),
      M.MemberSubset (collapseData ν hν).description.parameterCarrier
        (collapseData ξ hξ).description.parameterCarrier) :
    ∃ (ξ ν : M.Domain) (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel),
      pair.earlier = (collapseData ξ hξ).description ∧
      pair.later = (collapseData ν hν).description ∧
      M.mem pair.earlier.d Γ ∧ M.mem pair.later.d Γ := by
  let stageData := js_robust_typical_stationary_stage_data_of_actual_collapses V
    successor bound collapseData
  obtain_dep ⟨ξ, hξ, _⟩ := hS₄.2 Ω (oc_self_club_l hΩ.isLimitOrdinal)
  let ξdata := stageData ξ hξ
  have hξΩ : M.mem ξ Ω := hS₄.1 ξ hξ
  have hσξΩ : M.mem (ξdata.description.sigmaMap ξ) Ω := by
    rcases ξdata.sigmaStageGap with heq | hmem
    · rw [heq]
      exact ξdata.gapΩ
    · exact hΩ.isCardinal.1.transitive ξdata.gap ξdata.gapΩ _ hmem
  obtain_dep ⟨ν, hν, hξν, hσξν⟩ :=
    js_robust_stationary_above_pair_l V hΩ hS₄ hξΩ hσξΩ
  let νdata := stageData ν hν
  have hretreat : Js_robust_typical_canonical_output_retreat_d Γ
      ξdata.description.parameterCarrier νdata.description.parameterCarrier
      ξdata.description.d νdata.description.d :=
    ⟨gammaTransitive, carrierMem ξ hξ, carrierNested ξ ν hξ hν hξν,
      ξdata.description.parameterCarrierMem, νdata.description.parameterCarrierMem⟩
  let pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel := {
    earlier := ξdata.description
    later := νdata.description
    earlierS₄ := ξdata.stageEq.symm ▸ hξ
    laterS₄ := νdata.stageEq.symm ▸ hν
    earlierBelow := ξdata.stageEq.symm ▸ hξν
    laterStage := νdata.stageEq
    sigmaStageBelow := by
      change M.mem (ξdata.description.sigmaMap ξdata.description.stage) ν
      rw [ξdata.stageEq]
      exact hσξν
    sameAlpha := (stageAlpha ξ hξ).trans (stageAlpha ν hν).symm
    retreat := hretreat }
  have hdΓ := js_robust_typical_canonical_output_retreat_l pair.retreat
  refine ⟨ξ, ν, hξ, hν, pair, ?_, ?_, hdΓ.1, hdΓ.2⟩
  · rfl
  · change νdata.description = (collapseData ν hν).description
    rfl

/-- End-to-end local consumer: the actual collapse bound selects the separated
stationary pair, source functionality identifies the stage-specific readbacks,
and the existing matrix reflection returns the disagreement in one hull. -/
theoremₛ js_robust_typical_actual_collapse_source_bound_reflected_disagreement_l
    {ω Ω S₄ Γ source X R u C S T₀ D₀ K T term J alpha b θν θξ
      targetPool targets lowEnumPool lowEnums : M.Domain}
    (hω : M.IsOmega ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hS₄ : Oc_stationary_d Ω S₄)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel.1)
    (stageAlpha : ∀ stage hstage,
      (collapseData stage hstage).description.alpha = alpha)
    (gammaTransitive : M.TransitiveSet Γ)
    (carrierMem : ∀ stage hstage,
      M.mem (collapseData stage hstage).description.parameterCarrier Γ)
    (carrierNested : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (hξν : M.mem ξ ν),
      M.MemberSubset (collapseData ν hν).description.parameterCarrier
        (collapseData ξ hξ).description.parameterCarrier)
    (typicalSource : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1),
      pair.earlier = (collapseData ξ hξ).description →
      pair.later = (collapseData ν hν).description →
      Js_robust_typical_source_bound_typical_source_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ
        targetPool targets lowEnumPool lowEnums sourceModel.1 pair) :
    ∃ (ν : M.Domain) (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1)
      (descξ descν : Js_robust_typical_actual_description_d V
        ω source X R u C S T₀ D₀ K T term J sourceModel.1)
      (θ μ : M.Domain),
      descξ.stage = pair.earlier.stage ∧
      descν.stage = pair.later.stage ∧
      descξ.target = pair.earlier.sigmaMap pair.earlier.sigmaArgument ∧
      descν.target = pair.later.sigmaMap pair.later.sigmaArgument ∧
      descξ.input = pair.earlier.alpha ∧
      descν.input = pair.later.alpha ∧
      (∀ ξ, M.mem ξ X →
        (M.mem ξ descξ.target ↔
          Js_gap_term_value_d V ω T K term pair.earlier.alpha descξ.d ξ)) ∧
      (∀ ξ, M.mem ξ X →
        (M.mem ξ descν.target ↔
          Js_gap_term_value_d V ω T K term pair.later.alpha descν.d ξ)) ∧
      pair.earlier.alpha = pair.later.alpha ∧
      descξ.d ≠ descν.d ∧
      M.mem descξ.n ω ∧ M.mem descν.n ω ∧
      M.mem descξ.d Γ ∧ M.mem descν.d Γ ∧
      M.mem pair.earlier.stage S₄ ∧ M.mem pair.later.stage S₄ ∧
      M.mem pair.earlier.stage ν ∧
      M.mem (pair.earlier.sigmaMap pair.earlier.stage) ν ∧
      M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term descξ.d descν.d b θ μ := by
  obtain_dep ⟨ξ, ν, hξ, hν, pair, hearlier, hlater, _, _⟩ :=
    js_robust_typical_actual_collapse_readback_pair_l V hΩ hS₄
      successor bound collapseData stageAlpha gammaTransitive carrierMem carrierNested
  let typical := js_robust_typical_typical_data_of_source_bound_l V
    (typicalSource ξ ν hξ hν pair hearlier hlater)
  obtain_dep ⟨descξ, descν, θ, μ, hstageξ, hstageν, htargetξ, htargetν,
    hinputξ, hinputν, hevalξ, hevalν, halpha, hdDistinct, hnξ, hnν,
    hdξΓ, hdνΓ, hξS₄, hνS₄, hξν, hσξν, hθJ, hμJ, hdis⟩ :=
    js_robust_typical_canonical_output_reflected_disagreement_l V hω sourceModel
      skolem pair tv hullSubset hbX typical.hbJ typical.hinputB typical.hlowB
      typical.hlowIndexω typical.hlowν typical.hlowξ typical.hposν typical.hpattern
      typical.hfail
  exact ⟨ν, pair, descξ, descν, θ, μ, hstageξ, hstageν, htargetξ, htargetν,
    hinputξ, hinputν, hevalξ, hevalν, halpha, hdDistinct, hnξ, hnν,
    hdξΓ, hdνΓ, hξS₄, hνS₄, hξν, hσξν, hθJ, hμJ, hdis⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
