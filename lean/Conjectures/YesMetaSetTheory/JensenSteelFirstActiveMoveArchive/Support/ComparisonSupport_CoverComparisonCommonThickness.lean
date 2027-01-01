import Conjectures.YesMetaSetTheory.JensenSteelMovingCriticalPowerInclusion.CoverComparisonCompatibility
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationRange

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_two_strong_thick_intersection_l
    {ω δ κ τ leftSeed rightSeed allowed : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωsmall : M.mem ω κ) (τsmall : M.mem τ κ)
    (leftStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed leftSeed)
    (rightStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed rightSeed) :
    ∃ commonSeed, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed commonSeed ∧
      ∀ η, M.mem η commonSeed ↔ M.mem η leftSeed ∧ M.mem η rightSeed := by
  obtainₛ powerSet, powerSetRead := ⟪𝒫(δ)⟫
  obtain ⟨zero, empty, zeroMem⟩ := hω.1.1
  obtain ⟨one, successor, oneMem⟩ := hω.1.2 zero zeroMem
  have oneNeZero : one ≠ zero := fun equal => empty zero (equal ▸ successor.predecessor_mem)
  obtainₛ familyGraph, familyFunction, familyEdge :=
    ⟪index ∈ ω ↦ value ∈ powerSet |
      (index = zero ∧ value = leftSeed) ∨ (index ≠ zero ∧ value = rightSeed)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro index _
    by_cases equal : index = zero
    · exact ⟨leftSeed, Or.inl ⟨equal, rfl⟩⟩
    · exact ⟨rightSeed, Or.inr ⟨equal, rfl⟩⟩
  case unique =>
    intro index _ firstValue secondValue firstRow secondRow
    rcases firstRow with ⟨indexZero, rfl⟩ | ⟨indexNonzero, rfl⟩
    · exact secondRow.elim (fun equal => equal.2.symm) (fun equal => (equal.1 indexZero).elim)
    · exact secondRow.elim (fun equal => (indexNonzero equal.1).elim) (fun equal => equal.2.symm)
  case bound =>
    intro index value _ row
    exact row.elim
      (fun equal => equal.2.symm ▸ (powerSetRead leftSeed).mpr leftStrong.1.1)
      (fun equal => equal.2.symm ▸ (powerSetRead rightSeed).mpr rightStrong.1.1)
  obtain_dep ⟨commonSeed, commonStrong, commonRead⟩ :=
    js_strong_thick_intersection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hcf regular ωsmall τsmall ωsmall
      (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) familyFunction) ⟨zero, zeroMem⟩ (fun index value row => by
        rcases ((familyEdge index value).mp row).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact leftStrong
        · exact rightStrong)
  have leftRow := (familyEdge zero leftSeed).mpr ⟨zeroMem, Or.inl ⟨rfl, rfl⟩⟩
  have rightRow := (familyEdge one rightSeed).mpr
    ⟨oneMem, Or.inr ⟨oneNeZero, rfl⟩⟩
  refine ⟨commonSeed, commonStrong, fun η => ?_⟩
  constructor
  · intro member
    have allRows := (commonRead η).mp member
    exact ⟨allRows.2 zero leftSeed leftRow, allRows.2 one rightSeed rightRow⟩
  · rintro ⟨leftMember, rightMember⟩
    refine (commonRead η).mpr ⟨leftStrong.1.1 η leftMember, fun index value row => ?_⟩
    rcases ((familyEdge index value).mp row).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact leftMember
    · exact rightMember

theoremₛ js_cover_comparison_range_intersection_thick_l
    {ω sourceCode targetCode X Y f g leftOrdinalGraph rightOrdinalGraph
      δL δR θ κ τ sourceAllowedL sourceAllowedR targetAllowed leftSeed rightSeed : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ θ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωsmall : M.mem ω κ) (τsmall : M.mem τ κ)
    (leftArrow : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω sourceCode targetCode X Y f)
    (rightArrow : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω sourceCode targetCode X Y g)
    (leftOrdinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) leftOrdinalGraph δL θ)
    (rightOrdinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rightOrdinalGraph δR θ)
    (leftAgrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftOrdinalGraph → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b f)
    (rightAgrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightOrdinalGraph → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b g)
    (leftStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δL τ sourceAllowedL leftSeed)
    (rightStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δR τ sourceAllowedR rightSeed)
    (leftContinuous : ∀ a b, M.mem a leftSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftOrdinalGraph →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x z leftOrdinalGraph ∧ M.mem y z)
    (rightContinuous : ∀ a b, M.mem a rightSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightOrdinalGraph →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x z rightOrdinalGraph ∧ M.mem y z)
    (leftAllowed : ∀ a b, M.mem a leftSeed → M.mem a sourceAllowedL →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftOrdinalGraph → M.mem b targetAllowed)
    (rightAllowed : ∀ a b, M.mem a rightSeed → M.mem a sourceAllowedR →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightOrdinalGraph → M.mem b targetAllowed) :
    ∃ commonRange,
      (∀ y, M.mem y commonRange ↔
        (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y g)) ∧
      Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y θ τ targetAllowed commonRange := by
  obtain_dep ⟨leftRange, leftRangeRead, leftThick⟩ :=
    js_iteration_range_thick_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) leftOrdinal leftArrow.1.1 leftAgrees leftStrong
      leftContinuous leftAllowed
  obtain_dep ⟨rightRange, rightRangeRead, rightThick⟩ :=
    js_iteration_range_thick_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) rightOrdinal rightArrow.1.1 rightAgrees rightStrong
      rightContinuous rightAllowed
  obtain_dep ⟨_, leftImageSeed, leftImageStrong, leftImageSubset⟩ := leftThick
  obtain_dep ⟨_, rightImageSeed, rightImageStrong, rightImageSubset⟩ := rightThick
  obtain_dep ⟨commonSeed, commonStrong, commonSeedRead⟩ :=
    js_two_strong_thick_intersection_l V hω hcf regular ωsmall τsmall
      leftImageStrong rightImageStrong
  obtainₛ commonRange, commonRangeRead := ⟪y ∈ Y |
    (∃ x, Formula.satisfies_orderedPairMem_iff(x, y, f)) ∧
    (∃ x, Formula.satisfies_orderedPairMem_iff(x, y, g))⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have commonRead y : M.mem y commonRange ↔
      (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y g) := by
    constructor
    · intro member
      exact ((commonRangeRead y).mp member).2
    · rintro ⟨⟨leftSource, leftEdge⟩, ⟨rightSource, rightEdge⟩⟩
      exact (commonRangeRead y).mpr
        ⟨leftArrow.1.1.output_mem_of_pairMember leftEdge,
          ⟨leftSource, leftEdge⟩, ⟨rightSource, rightEdge⟩⟩
  have commonSeedSubset : M.MemberSubset commonSeed commonRange := by
    intro y member
    obtain ⟨leftMember, rightMember⟩ := (commonSeedRead y).mp member
    obtain_dep ⟨leftSource, leftEdge⟩ := (leftRangeRead y).mp (leftImageSubset y leftMember)
    obtain_dep ⟨rightSource, rightEdge⟩ := (rightRangeRead y).mp (rightImageSubset y rightMember)
    exact (commonRangeRead y).mpr
      ⟨leftArrow.1.1.output_mem_of_pairMember leftEdge,
        ⟨leftSource, leftEdge⟩, ⟨rightSource, rightEdge⟩⟩
  exact ⟨commonRange, commonRead,
    ⟨fun y member => ((commonRangeRead y).mp member).1,
      commonSeed, commonStrong, commonSeedSubset⟩⟩

theoremₛ js_cover_comparison_original_extenders_of_ranges_l
    {ω κ K X R sourceCode Y S targetCode f g L L' E E' t t' θ O O' C
      leftOrdinalGraph rightOrdinalGraph δL δR height κHeight τ
      sourceAllowedL sourceAllowedR targetAllowed leftSeed rightSeed
      labels keys eval tuples targetKeys targetEval : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (ty : M.TransitiveSet Y)
    (leftLeg : Js_cover_measure_leg_d V ω κ X sourceCode Y targetCode f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κ X sourceCode Y targetCode g L' E' t')
    (leftOwner : M.TransitiveSet O) (leftOwned : M.mem E O)
    (leftAgree : Ea_agree_d ω κ O X)
    (rightOwner : M.TransitiveSet O') (rightOwned : M.mem E' O')
    (rightAgree : Ea_agree_d ω κ O' X)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval g)
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x C → Rd_entry_d x x g)
    (below : M.MemberSubset θ L) (below' : M.MemberSubset θ L')
    (tailFixed : ∀ x, M.mem x θ → Rd_entry_d x x t)
    (tailFixed' : ∀ x, M.mem x θ → Rd_entry_d x x t')
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κHeight height)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωsmall : M.mem ω κHeight) (τsmall : M.mem τ κHeight)
    (leftOrdinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) leftOrdinalGraph δL height)
    (rightOrdinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rightOrdinalGraph δR height)
    (leftAgrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftOrdinalGraph → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b f)
    (rightAgrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightOrdinalGraph → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b g)
    (leftStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δL τ sourceAllowedL leftSeed)
    (rightStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δR τ sourceAllowedR rightSeed)
    (leftContinuous : ∀ a b, M.mem a leftSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftOrdinalGraph →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x z leftOrdinalGraph ∧ M.mem y z)
    (rightContinuous : ∀ a b, M.mem a rightSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightOrdinalGraph →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x z rightOrdinalGraph ∧ M.mem y z)
    (leftAllowed : ∀ a b, M.mem a leftSeed → M.mem a sourceAllowedL →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftOrdinalGraph → M.mem b targetAllowed)
    (rightAllowed : ∀ a b, M.mem a rightSeed → M.mem a sourceAllowedR →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightOrdinalGraph → M.mem b targetAllowed)
    (cover : ∀ commonRange,
      (∀ y, M.mem y commonRange ↔
        (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y g)) →
      Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y height τ targetAllowed commonRange →
      ∀ n D, M.mem n ω → Ep_space_d κ n D → M.MemberSubset D C ∧
        ∀ A H, (∀ x, M.mem x A ↔
          ∃ y, (M.mem y commonRange ∨ M.mem y C) ∧ Rd_entry_d x y f) →
          Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ Mc_iso_d H N F ∧
            ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N) :
    ∃ H G, Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω θ H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) G E H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) G E' H ∧
      ∀ n a U W, M.mem n ω → Fn0_d n θ a → Rd_entry_d a U E → Rd_entry_d a W E' → U = W := by
  have leftArrow := leftLeg.elementary_l V mx
  have rightArrow := rightLeg.elementary_l V mx
  obtain_dep ⟨commonRange, commonRead, commonThick⟩ :=
    js_cover_comparison_range_intersection_thick_l V hω hcf regular ωsmall τsmall
      leftArrow rightArrow leftOrdinal rightOrdinal leftAgrees rightAgrees
      leftStrong rightStrong leftContinuous rightContinuous leftAllowed rightAllowed
  have common : ∀ y, M.mem y commonRange →
      (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g) :=
    fun y member => (commonRead y).mp member
  exact js_cover_comparison_original_extenders_l V source oκ mx my ty leftLeg rightLeg
    leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree sourceGraph targetGraph
    tupleSpace tableDomain leftRows rightRows common lowerTrans leftFixed rightFixed
    below below' tailFixed tailFixed' (cover commonRange commonRead commonThick)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
