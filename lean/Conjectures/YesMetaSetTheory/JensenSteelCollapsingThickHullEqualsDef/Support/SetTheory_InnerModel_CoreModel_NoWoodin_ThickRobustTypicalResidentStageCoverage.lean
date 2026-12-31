import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalCanonicalDescriptionOutput
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageGapReadback
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageCodeRealization


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

theoremₛ js_robust_typical_actual_low_enumeration_row_source_l
    {ω source X R u C S T₀ D₀ K T term J index value : M.Domain}
    (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (omegaMem : M.mem ω X)
    (description : Js_robust_typical_canonical_description_data_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1)
    (hrow : Rd_entry_d index value description.lowEnum) :
    ∃ point, M.mem point X ∧ KPair_d M point index value := by
  have hindexω : M.mem index ω := (description.lowEnumFn.bound_l hrow).1
  have hvalueLow : M.mem value description.low :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) description.lowEnumFn).output_mem_of_pairMember hrow
  have hvalueX : M.mem value X := description.lowX value hvalueLow
  exact (theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel).kpair_l (hX ω omegaMem index hindexω) hvalueX

theoremₛ js_robust_typical_actual_low_enumeration_record_row_l
    {Ω ω S₄ source X R u C S T₀ D₀ K T term J stage successor b index value : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X) (omegaMem : M.mem ω X)
    (collapse : Js_robust_typical_actual_collapse_successor_bound_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage successor b sourceModel.1)
    (hstageS₄ : M.mem stage S₄)
    (hrow : Rd_entry_d index value collapse.description.lowEnum) :
    ∃ (stagePool rowPool recordPool decoder code rowPoint : M.Domain),
      M.mem stagePool X ∧ M.mem stage stagePool ∧
      M.mem rowPool X ∧ M.mem rowPoint rowPool ∧
      M.mem rowPoint X ∧ KPair_d M rowPoint index value ∧
      M.mem recordPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) recordPool stagePool rowPool ∧
      M.mem code recordPool ∧ KPair_d M code stage rowPoint ∧
      M.mem decoder X ∧ Fn0_d recordPool rowPool decoder ∧
      Rd_entry_d code rowPoint decoder := by
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨rowPoint, hrowPointX, hrowPoint⟩ :=
    js_robust_typical_actual_low_enumeration_row_source_l V
      hX sourceModel theory omegaMem collapse.description hrow
  have hstageX : M.mem stage X := hX S₄ hS₄X stage hstageS₄
  obtain_dep ⟨stagePool, hstagePoolX, hstagePoolSpec⟩ :=
    algebra.pair stage stage hstageX hstageX
  have hstageMem : M.mem stage stagePool :=
    (hstagePoolSpec stage).mpr (Or.inl rfl)
  obtain_dep ⟨rowPool, hrowPoolX, hrowPoolSpec⟩ :=
    algebra.pair rowPoint rowPoint hrowPointX hrowPointX
  have hrowPointMem : M.mem rowPoint rowPool :=
    (hrowPoolSpec rowPoint).mpr (Or.inl rfl)
  obtain_dep ⟨recordPool, hrecordPoolX, hrecordPool⟩ :=
    algebra.product stagePool rowPool hstagePoolX hrowPoolX
  obtain_dep ⟨code, hcode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total stage rowPoint
  have hcodePool : M.mem code recordPool :=
    (hrecordPool code).mpr ⟨stage, hstageMem, rowPoint, hrowPointMem, hcode⟩
  obtain_dep ⟨decoder, hdecoderX, hdecoderFn, hdecodeRead⟩ :=
    js_robust_typical_stage_record_decoder_l V hω hX sourceModel theory
      hstagePoolX hrowPoolX hrecordPoolX hrecordPool
  have hdecoded : Rd_entry_d code rowPoint decoder :=
    (hdecodeRead code rowPoint).mpr ⟨stage, hstageMem, hrowPointMem, hcode⟩
  exact ⟨stagePool, rowPool, recordPool, decoder, code, rowPoint,
    hstagePoolX, hstageMem, hrowPoolX, hrowPointMem, hrowPointX, hrowPoint,
    hrecordPoolX, hrecordPool, hcodePool, hcode, hdecoderX, hdecoderFn, hdecoded⟩

theoremₛ js_robust_typical_record_pool_first_coordinate_l
    {bound sequences recordPool stage code sequence : M.Domain}
    (hrecordPool : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) recordPool bound sequences)
    (hcode : M.mem code recordPool)
    (hpair : KPair_d M code stage sequence) :
    M.mem stage bound ∧ M.mem sequence sequences := by
  obtain_dep ⟨stage', hstage', sequence', hsequence', hpair'⟩ :=
    (hrecordPool code).mp hcode
  obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hpair' hpair
  exact ⟨hstage', hsequence'⟩

theoremₛ js_robust_typical_actual_high_stage_not_in_fixed_pool_l
    {Ω ω source X R u C S T₀ D₀ K T term J stage successor b
      bound sequences recordPool code sequence : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (collapse : Js_robust_typical_actual_collapse_successor_bound_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage successor b sourceModel)
    (hboundStage : M.mem bound stage)
    (hrecordPool : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) recordPool bound sequences)
    (hcode : M.mem code recordPool)
    (hpair : KPair_d M code stage sequence) :
    False := by
  have hstageBound :=
    (js_robust_typical_record_pool_first_coordinate_l V hrecordPool hcode hpair).1
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) stage
    (collapse.stageOrdinal.transitive bound hboundStage stage hstageBound)

theoremₛ js_robust_typical_actual_high_stage_bounded_decoder_obstruction_l
    {Ω ω source X R u C S T₀ D₀ K T term J stage successor b
      bound sequences recordPool code sequence : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hboundX : M.mem bound X) (hsequencesX : M.mem sequences X)
    (hrecordPoolX : M.mem recordPool X)
    (hrecordPool : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) recordPool bound sequences)
    (collapse : Js_robust_typical_actual_collapse_successor_bound_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage successor b sourceModel.1)
    (hboundStage : M.mem bound stage)
    (hpair : KPair_d M code stage sequence) :
    ∃ decoder, M.mem decoder X ∧ Fn0_d recordPool sequences decoder ∧
      ¬ Rd_entry_d code sequence decoder := by
  obtain_dep ⟨decoder, hdecoderX, hdecoderFn, _⟩ :=
    js_robust_typical_stage_record_decoder_l V hω hX sourceModel theory
      hboundX hsequencesX hrecordPoolX hrecordPool
  refine ⟨decoder, hdecoderX, hdecoderFn, ?_⟩
  intro hdecode
  have hcode : M.mem code recordPool := (hdecoderFn.bound_l hdecode).1
  exact js_robust_typical_actual_high_stage_not_in_fixed_pool_l V collapse
    hboundStage hrecordPool hcode hpair

include V in
theoremₛ js_robust_typical_bounded_full_coverage_excludes_high_stage_l
    {S₄ covered bound stage : M.Domain}
    (hcoveredSubset : M.MemberSubset covered bound)
    (hfull : covered = S₄)
    (hstageS₄ : M.mem stage S₄)
    (hstageOrd : M.IsOrdinal stage) (hboundStage : M.mem bound stage) :
    False := by
  have hstageCovered : M.mem stage covered := hfull.symm ▸ hstageS₄
  have hstageBound := hcoveredSubset stage hstageCovered
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) stage
    (hstageOrd.transitive bound hboundStage stage hstageBound)

theoremₛ js_robust_typical_actual_bounded_full_coverage_excludes_high_stage_l
    {Ω ω S₄ source X R u C S T₀ D₀ K T term J stage successor b covered bound : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (collapse : Js_robust_typical_actual_collapse_successor_bound_d V
      Ω ω source X R u C S T₀ D₀ K T term J stage successor b sourceModel)
    (hcoveredSubset : M.MemberSubset covered bound)
    (hfull : covered = S₄)
    (hstageS₄ : M.mem stage S₄)
    (hboundStage : M.mem bound stage) :
    False := by
  exact js_robust_typical_bounded_full_coverage_excludes_high_stage_l V
    hcoveredSubset hfull hstageS₄ collapse.stageOrdinal hboundStage

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
