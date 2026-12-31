import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseCofinalStageSchedule
import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.OrdinalImage


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The exact range of a countable enumeration of a nonempty limit ordinal is a
countable cofinal subset of that ordinal. -/
theoremₛ lcrt_countable_enumeration_cofinal_subset_l
    {ω U E : M.Domain}
    (hw : M.IsOmega ω) (hU : M.IsLimitOrdinal U)
    (e : Fn0_d ω U E)
    (onto : ∀ x, M.mem x U → ∃ i, Rd_entry_d i x E) :
    ∃ A, M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A E ∧ M.IsCofinalSubset A U ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A ω := by
  let K := ZF.modelsKP Z
  have eFn := fn0_function_l K e
  obtain_dep ⟨A, rangeA⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) eFn.1 eFn.2.1
  have subA : M.MemberSubset A U := by
    intro x hx
    obtain_dep ⟨i, hi⟩ := (rangeA x).mp hx
    exact eFn.output_mem_of_pairMember hi
  have unionA : M.IsUnionOf U A := by
    intro x
    constructor
    · intro hx
      obtain_dep ⟨y, hy, hxy⟩ := hU.2.2 x hx
      obtain_dep ⟨i, hi⟩ := onto y hy
      exact ⟨y, (rangeA y).mpr ⟨i, hi⟩, hxy⟩
    · rintro ⟨y, hy, hxy⟩
      exact hU.1.transitive y (subA y hy) x hxy
  have eRangeFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E ω A :=
    ⟨eFn.1, eFn.2.1, fun i hi => (eFn.2.2 i hi).imp fun x hx =>
      ⟨(rangeA x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  have eRangeOnto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) E ω A := fun x hx =>
    ((rangeA x).mp hx).imp fun i hix => ⟨eFn.input_mem_of_pairMember hix, hix⟩
  have countA : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A ω :=
    ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.isOrdinal K)
      (ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (source := ω) (target := ω) (fun _ h => h))
      eRangeFn eRangeOnto
  exact ⟨A, rangeA, ⟨hU, subA, unionA⟩, countA⟩

/-- A collapse enumeration of a nonempty limit ordinal yields the strict
cofinal stage enumeration consumed by `lcrt_cofinal_stage_schedule_l`.  The
range witness is exact, and every value is bounded both in the stage carrier
and in the enumerated limit ordinal. -/
theoremₛ lcrt_cofinal_stage_enum_of_tree_real_l
    {ω U H T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (hw : M.IsOmega ω) (hU : M.IsLimitOrdinal U)
    (stagesCofinal : M.IsCofinalSubset H U)
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag) :
    ∃ S R, Fn0_d ω H S ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) R S ∧ M.IsUnionOf U R ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) S ω U ∧
      ∀ a x, Rd_entry_d a x S → M.mem x H ∧ M.mem x U := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨A, _, countableCofinal, countA⟩ :=
    lcrt_countable_enumeration_cofinal_subset_l Z hw hU real.enumeration real.onto
  have cofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ω U :=
    (ZF.cf_omega_countable_l (kp_pair_l (ZF.modelsKP Z)) Z hw).mpr ⟨A, countableCofinal, countA⟩
  obtain_dep ⟨S, cofinal, hits⟩ :=
    ZF.cofinal_subset_sequence_l (kp_pair_l (ZF.modelsKP Z)) Z cofinality stagesCofinal
  have cofinalFn := cofinal.isSetFunctionFromTo
  have stageFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S ω H :=
    ⟨cofinalFn.1, cofinalFn.2.1, fun i hi => by
      obtain_dep ⟨x, _, hix⟩ := cofinalFn.2.2 i hi
      exact ⟨x, hits i x hix, hix⟩⟩
  have stageEnum : Fn0_d ω H S := fn0_of_function_l K stageFn
  obtain_dep ⟨R, rangeS, unionS⟩ := cofinal.isLimit.2.2
  refine ⟨S, R, stageEnum, rangeS, unionS, cofinal, ?_⟩
  intro a x hax
  have hxH : M.mem x H := (stageEnum.bound_l hax).2
  exact ⟨hxH, stagesCofinal.2.1 x hxH⟩


/-- The internal ordinal sequence provides the stage numbering for the
schedule. The tree supplies the edges along the stage chain and an eventual
tree extension for each enumerated node. -/
theoremₛ lcrt_cofinal_stage_schedule_of_tree_real_l
    {ω U H T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (hw : M.IsOmega ω) (hU : M.IsLimitOrdinal U)
    (stagesCofinal : M.IsCofinalSubset H U)
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (order : It_order_d H T)
    (stageEdges : ∀ x y, M.mem x H → M.mem y H → M.mem x y → Rd_entry_d x y T)
    (eventualEdge : ∀ x, M.mem x U → ∃ cutoff, M.mem cutoff U ∧
      ∀ y, M.mem y H → M.mem cutoff y → Rd_entry_d x y T) :
    ∃ S Index Schedule, Fn0_d ω H S ∧ Fn0_d ω ω Index ∧
      Lcrt_stage_schedule_d ω H E T Schedule ∧
      (∀ a y, Rd_entry_d a y Schedule ↔
        M.mem a ω ∧ ∃ m, Rd_entry_d a m Index ∧ Rd_entry_d m y S) ∧
      ∀ x, M.mem x U → ∃ a y, M.mem a ω ∧ Rd_entry_d a y Schedule ∧ M.mem x y := by
  obtain_dep ⟨S, R, stageEnum, rangeS, unionS, cofinal, _⟩ :=
    lcrt_cofinal_stage_enum_of_tree_real_l Z hw hU stagesCofinal real
  have orderedStages a b x y (ab : M.mem a b)
      (ax : Rd_entry_d a x S) (by' : Rd_entry_d b y S) : Rd_entry_d x y T := by
    obtain ⟨aω, xH⟩ := stageEnum.bound_l ax
    obtain ⟨bω, yH⟩ := stageEnum.bound_l by'
    exact stageEdges x y xH yH (cofinal.isIncreasing.2 a aω b bω ab x y ax by')
  have covered a x (_aω : M.mem a ω) (ax : Rd_entry_d a x E) :
      ∃ b y, M.mem b ω ∧ Rd_entry_d b y S ∧ Rd_entry_d x y T := by
    obtain_dep ⟨cutoff, cutoffU, edges⟩ := eventualEdge x (real.enumeration.bound_l ax).2
    obtain_dep ⟨y, yR, cutoffY⟩ := (unionS cutoff).mp cutoffU
    obtain_dep ⟨b, by'⟩ := (rangeS y).mp yR
    have bounds := stageEnum.bound_l by'
    exact ⟨b, y, bounds.1, by', edges y bounds.2 cutoffY⟩
  obtain_dep ⟨Index, Schedule, hIndex, schedule, readback, cofinalSchedule⟩ :=
    lcrt_cofinal_stage_schedule_l Z hw real order stageEnum orderedStages covered cofinal
  exact ⟨S, Index, Schedule, stageEnum, hIndex, schedule, readback, cofinalSchedule⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
