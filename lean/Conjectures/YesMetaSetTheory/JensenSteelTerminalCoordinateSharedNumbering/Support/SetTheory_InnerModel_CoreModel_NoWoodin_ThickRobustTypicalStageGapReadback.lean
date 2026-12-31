import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalSeparatedStationaryPair


/-!
# Lemma 4.31: the actual successor collapse bound

The target is the paper's non-strict inequality
`σ_stage(stage) ≤ b_(stage+1)`.  It is proved from the actual collapse range,
rigidity below `stage`, and reflection of membership.  No containment of the
whole hull in `b_(stage+1)` is used; indeed `b_(stage+1)` itself belongs to
the defining hull.

The field `stageBelowB` is the exact upstream paper premise that
`b_(stage+1)` is above `stage`.  The successor index is recorded, but no
membership of `stage+1` in `S4` is asserted.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Actual collapse data needed at one stage.  `b` is the paper's
`b_(stage+1)`.  The premise `stageBelowB` is retained from the upstream
construction of the increasing `b` sequence; it is not inferred from hull
containment. -/
structure Js_robust_typical_actual_collapse_successor_bound_d
    (Ω ω source X R u C S T₀ D₀ K T term J stage successor b : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  description : Js_robust_typical_canonical_description_data_d V
    ω source X R u C S T₀ D₀ K T term J sourceModel
  stageEq : description.stage = stage
  successorSpec : M.SuccessorOf successor stage
  stageOrdinal : M.IsOrdinal stage
  sigmaStageOrdinal : M.IsOrdinal (description.sigmaMap stage)
  bOrdinal : M.IsOrdinal b
  stageBelowB : M.mem stage b
  bΩ : M.mem b Ω
  bInRange : ∃ preimage, description.sigmaMap preimage = b
  fixesBelow : ∀ ordinal, M.mem ordinal stage →
    description.sigmaMap ordinal = ordinal
  reflectsMem : ∀ x y,
    M.mem (description.sigmaMap x) (description.sigmaMap y) ↔ M.mem x y

/-- If `b < σ_stage(stage)`, reflection gives a preimage `t` of `b` in
`stage`.  Rigidity below `stage` then gives `b = t`, so `stage ∈ t` and
`t ∈ stage`, contradicting ordinal asymmetry. -/
theoremₛ js_robust_typical_actual_collapse_successor_bound_l
    {Ω ω source X R u C S T₀ D₀ K T term J stage successor b : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (collapse : Js_robust_typical_actual_collapse_successor_bound_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage successor b sourceModel) :
    collapse.description.sigmaMap stage = b ∨
      M.mem (collapse.description.sigmaMap stage) b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) collapse.bOrdinal collapse.sigmaStageOrdinal with
    hbEq | hbLt | hsigmaLt
  · exact Or.inl hbEq.symm
  · exfalso
    obtain_dep ⟨t, ht⟩ := collapse.bInRange
    have hrangeMem : M.mem (collapse.description.sigmaMap t)
        (collapse.description.sigmaMap stage) := by
      rw [ht]
      exact hbLt
    have htStage : M.mem t stage :=
      (collapse.reflectsMem t stage).mp hrangeMem
    have htFix : collapse.description.sigmaMap t = t :=
      collapse.fixesBelow t htStage
    have hbEqT : b = t := ht.symm.trans htFix
    have hstageT : M.mem stage t := hbEqT ▸ collapse.stageBelowB
    have hstageStage : M.mem stage stage :=
      collapse.stageOrdinal.transitive t htStage stage hstageT
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) stage hstageStage
  · exact Or.inr hsigmaLt

/-- Direct conversion to the exact structure consumed by the existing
stationary-pair theorem.  `description` is copied without transport, so it
is definitionally equal to the description in the actual collapse data. -/
noncomputable def js_robust_typical_stationary_stage_data_of_actual_collapse
    {Ω ω source X R u C S T₀ D₀ K T term J stage successor b : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (collapse : Js_robust_typical_actual_collapse_successor_bound_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage successor b sourceModel) :
    Js_robust_typical_stationary_stage_data_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage sourceModel where
  description := collapse.description
  stageEq := collapse.stageEq
  gap := b
  stageBelowGap := collapse.stageBelowB
  sigmaStageGap := js_robust_typical_actual_collapse_successor_bound_l V collapse
  gapΩ := collapse.bΩ

theoremₛ js_robust_typical_stationary_stage_data_of_actual_collapse_description_l
    {Ω ω source X R u C S T₀ D₀ K T term J stage successor b : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (collapse : Js_robust_typical_actual_collapse_successor_bound_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage successor b sourceModel) :
    (js_robust_typical_stationary_stage_data_of_actual_collapse V collapse).description =
      collapse.description := rfl

theoremₛ js_robust_typical_stationary_stage_data_of_actual_collapse_gap_l
    {Ω ω source X R u C S T₀ D₀ K T term J stage successor b : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (collapse : Js_robust_typical_actual_collapse_successor_bound_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage successor b sourceModel) :
    (js_robust_typical_stationary_stage_data_of_actual_collapse V collapse).gap = b := rfl

/-- Build the stage-data family used by the consumer.  Only the bound at the
successor index is read; `successor stage` is never required to belong to
`S4`. -/
noncomputable def js_robust_typical_stationary_stage_data_of_actual_collapses
    {Ω ω S₄ source X R u C S T₀ D₀ K T term J : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel) :
    ∀ stage, M.mem stage S₄ →
      Js_robust_typical_stationary_stage_data_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage sourceModel :=
  fun stage hstage =>
    js_robust_typical_stationary_stage_data_of_actual_collapse V
      (collapseData stage hstage)

theoremₛ js_robust_typical_stationary_stage_data_of_actual_collapses_description_l
    {Ω ω S₄ source X R u C S T₀ D₀ K T term J : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel)
    (stage : M.Domain) (hstage : M.mem stage S₄) :
    (js_robust_typical_stationary_stage_data_of_actual_collapses V
      successor bound collapseData stage hstage).description =
      (collapseData stage hstage).description := rfl

theoremₛ js_robust_typical_stationary_stage_data_of_actual_collapses_sigma_l
    {Ω ω S₄ source X R u C S T₀ D₀ K T term J : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel)
    (stage : M.Domain) (hstage : M.mem stage S₄) :
    let data := js_robust_typical_stationary_stage_data_of_actual_collapses V
      successor bound collapseData stage hstage
    data.description.sigmaMap stage = data.gap ∨
      M.mem (data.description.sigmaMap stage) data.gap := by
  dsimp only [js_robust_typical_stationary_stage_data_of_actual_collapses,
    js_robust_typical_stationary_stage_data_of_actual_collapse]
  exact js_robust_typical_actual_collapse_successor_bound_l V (collapseData stage hstage)

theoremₛ js_robust_typical_stationary_stage_data_of_actual_collapses_gapΩ_l
    {Ω ω S₄ source X R u C S T₀ D₀ K T term J : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel)
    (stage : M.Domain) (hstage : M.mem stage S₄) :
    M.mem (js_robust_typical_stationary_stage_data_of_actual_collapses V
      successor bound collapseData stage hstage).gap Ω := by
  dsimp only [js_robust_typical_stationary_stage_data_of_actual_collapses,
    js_robust_typical_stationary_stage_data_of_actual_collapse]
  exact (collapseData stage hstage).bΩ

/-- Actual consumer of the direct data producer.  The existing stationary
pair theorem receives the definitionally preserved descriptions and the
proved non-strict successor bounds. -/
theoremₛ js_robust_typical_actual_collapse_separated_stationary_pair_l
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
    ∃ (ν : M.Domain) (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel),
      M.mem pair.earlier.d Γ ∧ M.mem pair.later.d Γ := by
  let stageData := js_robust_typical_stationary_stage_data_of_actual_collapses V
    successor bound collapseData
  exact js_robust_typical_separated_stationary_pair_l V hΩ hS₄
    stageData stageAlpha gammaTransitive carrierMem carrierNested

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
