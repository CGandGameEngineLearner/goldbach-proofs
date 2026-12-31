import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.ComparisonSupport_CoverComparisonCommonThickness
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

theoremₛ js_smap_continuous_of_internal_cofinal_map_l
    {ω c d X R Y S f κ κ' s η γ Γ : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d X Y f)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κ')
    (sourceGraph : M.mem s X)
    (cofinal : Js_cofinal_map_d s η γ)
    (fixed : M.mem η κ)
    (image : Rd_entry_d γ Γ f) :
    ∀ x, M.mem x Γ → ∃ b y, M.mem b γ ∧ Rd_entry_d b y f ∧ M.mem x y := by
  have γX := map.1.1.input_mem_of_pairMember image
  obtain_dep ⟨t, _, st⟩ := map.1.1.2.2 s sourceGraph
  have ηη := crit.fixed η fixed
  have ct := (js_cofinal_graph_image_l (ZFC.models_zf_l V) hω tX tY mx my map st ηη image).mp cofinal
  intro x xΓ
  obtain_dep ⟨i, iη, y, yΓ, iy, xy⟩ := ct.2 x xΓ
  obtain_dep ⟨b, bγ, ib⟩ := cofinal.1.2.1 i iη
  obtain_dep ⟨v, _, bv⟩ := map.1.1.2.2 b (tX γ γX b bγ)
  have iκ : M.mem i κ := crit.ordinal.transitive η fixed i iη
  have iv := (map.entry_l (ZFC.models_zf_l V) hω tX tY mx my (crit.fixed i iκ) bv st).mp ib
  have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) ct.1).1.2 i v y iv iy
  exact ⟨b, y, bγ, same ▸ bv, xy⟩

theoremₛ js_smap_ordinal_restriction_cofinal_l
    {ω c d X R Y S f κ κ' s η δ θ : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d X Y f)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κ')
    (sourceGraph : M.mem s X)
    (cofinal : Js_cofinal_map_d s η δ)
    (limitδ : M.IsLimitOrdinal δ)
    (fixed : M.mem η κ)
    (image : Rd_entry_d δ θ f) :
    ∃ q, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q δ θ ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q f δ ∧
      ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b q ↔ M.mem a δ ∧ Rd_entry_d a b f := by
  obtain ⟨q, cut⟩ := ZF.exists_restriction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f δ
  have δX := map.1.1.input_mem_of_pairMember image
  have qP := cut.isSetFunctionFromTo map.1.1 (tX δ δX)
  have mor {x y : M.Domain} (h : Rd_entry_d x y f) : M.mem x δ ↔ M.mem y θ :=
    Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω mx my map h image
  have qfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q δ θ := by
    refine ⟨qP.1, qP.2.1, fun x hx => ?_⟩
    obtain ⟨y, _, xy⟩ := qP.2.2 x hx
    exact ⟨y, (mor ((cut.2 x y).mp xy).2).mp hx, xy⟩
  have limitθ := (map.limit_l (ZFC.models_zf_l V) hω tX tY mx my image).mp limitδ
  have ordinalValues : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q δ :=
    ⟨⟨limitδ.1, qfn.1, qfn.2.1⟩, fun _ _ _ xy =>
      limitθ.1.mem (qfn.output_mem_of_pairMember xy)⟩
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q δ :=
    ⟨ordinalValues, fun x hx y hy xy a b xa yb =>
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω mx my map ((cut.2 x a).mp xa).2
        ((cut.2 y b).mp yb).2).mp xy⟩
  obtainₛ U, range := ⟪ranₛ(q)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via qfn
  have continuous := js_smap_continuous_of_internal_cofinal_map_l V hω tX tY mx my map crit
    sourceGraph cofinal fixed image
  have union : M.IsUnionOf θ U := by
    intro y
    constructor
    · intro yθ
      obtain_dep ⟨x, z, xδ, xz, yz⟩ := continuous y yθ
      exact ⟨z, (range z).mpr ⟨x, (cut.2 x z).mpr ⟨xδ, xz⟩⟩, yz⟩
    · rintro ⟨z, hz, yz⟩
      obtain ⟨x, xz⟩ := (range z).mp hz
      exact limitθ.1.transitive z (qfn.output_mem_of_pairMember xz) y yz
  have qCof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q δ θ :=
    ⟨limitθ, increasing, ⟨limitθ.1, ordinalValues, U, range, union⟩,
      fun _ _ _ xy => qfn.output_mem_of_pairMember xy⟩
  exact ⟨q, qCof, cut, fun a b => cut.2 a b⟩

theoremₛ js_smap_restriction_seed_continuous_l
    {ω c d X R Y S f κ κ' δ θ τ sourceAllowed seed q : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d X Y f)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κ')
    (ordinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q δ θ)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q f δ)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ sourceAllowed seed)
    (certificates : ∀ a, M.mem a seed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      ∃ η s, M.mem s X ∧ Js_cofinal_map_d s η a ∧ M.mem η κ) :
    ∀ a b, M.mem a seed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b q →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x z q ∧ M.mem y z := by
  intro a b ha hcf ab y yb
  have aδ := strong.1.1 a ha
  have af := ((restriction.2 a b).mp ab).2
  obtain_dep ⟨η, s, sX, cofinal, fixed⟩ := certificates a ha hcf
  obtain_dep ⟨x, z, xa, xz, yz⟩ :=
    js_smap_continuous_of_internal_cofinal_map_l V hω tX tY mx my map crit sX cofinal fixed af y yb
  have xδ := ordinal.isIncreasing.1.1.1.transitive a aδ x xa
  exact ⟨x, z, xa, (restriction.2 x z).mpr ⟨xδ, xz⟩, yz⟩

theoremₛ js_cover_comparison_selected_left_common_range_l
    {ω sourceCode targetCode X R Y S f g δL δR θ κFilter τ κCrit κCrit' ηL
      leftSourceGraph sourceAllowedL sourceAllowedR targetAllowed leftSeed rightSeed
      rightGraph : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (leftArrow : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω sourceCode targetCode X Y f)
    (rightArrow : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω sourceCode targetCode X Y g)
    (leftCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κCrit κCrit')
    (leftGlobalGraph : M.mem leftSourceGraph X)
    (leftGlobalCofinal : Js_cofinal_map_d leftSourceGraph ηL δL)
    (leftLimit : M.IsLimitOrdinal δL)
    (leftGlobalFixed : M.mem ηL κCrit)
    (leftImage : Rd_entry_d δL θ f)
    (leftStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δL τ sourceAllowedL leftSeed)
    (leftCertificates : ∀ a, M.mem a leftSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      ∃ η s, M.mem s X ∧ Js_cofinal_map_d s η a ∧ M.mem η κCrit)
    (leftAllowed : ∀ a b, M.mem a leftSeed → M.mem a sourceAllowedL →
      Rd_entry_d a b f → M.mem b targetAllowed)
    (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κFilter θ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωsmall : M.mem ω κFilter) (τsmall : M.mem τ κFilter)
    (rightOrdinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rightGraph δR θ)
    (rightAgrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightGraph → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b g)
    (rightStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δR τ sourceAllowedR rightSeed)
    (rightContinuous : ∀ a b, M.mem a rightSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightGraph →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x z rightGraph ∧ M.mem y z)
    (rightAllowed : ∀ a b, M.mem a rightSeed → M.mem a sourceAllowedR →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightGraph → M.mem b targetAllowed) :
    ∃ leftGraph commonRange,
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) leftGraph δL θ ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) leftGraph f δL ∧
      (∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftGraph ↔ M.mem a δL ∧ Rd_entry_d a b f) ∧
      (∀ y, M.mem y commonRange ↔
        (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y g)) ∧
      Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y θ τ targetAllowed commonRange := by
  obtain_dep ⟨leftGraph, leftOrdinal, leftRestriction, leftRead⟩ :=
    js_smap_ordinal_restriction_cofinal_l V hω tX tY sourceModel targetModel
      leftArrow leftCrit leftGlobalGraph leftGlobalCofinal leftLimit leftGlobalFixed leftImage
  have leftAgrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftGraph → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b f :=
    fun a b ab => ((leftRestriction.2 a b).mp ab).2
  have leftContinuous := js_smap_restriction_seed_continuous_l V hω tX tY sourceModel targetModel
    leftArrow leftCrit leftOrdinal leftRestriction leftStrong leftCertificates
  have leftGraphAllowed : ∀ a b, M.mem a leftSeed → M.mem a sourceAllowedL →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftGraph → M.mem b targetAllowed :=
    fun a b ha hallowed ab => leftAllowed a b ha hallowed ((leftRestriction.2 a b).mp ab).2
  obtain_dep ⟨commonRange, commonRead, commonThick⟩ :=
    js_cover_comparison_range_intersection_thick_l V hω hcf regular ωsmall τsmall
      leftArrow rightArrow leftOrdinal rightOrdinal leftAgrees rightAgrees
      leftStrong rightStrong leftContinuous rightContinuous leftGraphAllowed rightAllowed
  exact ⟨leftGraph, commonRange, leftOrdinal, leftRestriction, leftRead, commonRead, commonThick⟩

theoremₛ js_cover_comparison_selected_left_leg_common_range_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E t δL δR θ κFilter τ
      κCrit κCrit' ηL leftSourceGraph sourceAllowedL sourceAllowedR targetAllowed leftSeed
      rightSeed rightGraph : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (leftLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightArrow : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω sourceCode targetCode X Y g)
    (leftCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κCrit κCrit')
    (leftGlobalGraph : M.mem leftSourceGraph X)
    (leftGlobalCofinal : Js_cofinal_map_d leftSourceGraph ηL δL)
    (leftLimit : M.IsLimitOrdinal δL)
    (leftGlobalFixed : M.mem ηL κCrit)
    (leftImage : Rd_entry_d δL θ f)
    (leftStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δL τ sourceAllowedL leftSeed)
    (leftCertificates : ∀ a, M.mem a leftSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      ∃ η s, M.mem s X ∧ Js_cofinal_map_d s η a ∧ M.mem η κCrit)
    (leftAllowed : ∀ a b, M.mem a leftSeed → M.mem a sourceAllowedL →
      Rd_entry_d a b f → M.mem b targetAllowed)
    (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κFilter θ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωsmall : M.mem ω κFilter) (τsmall : M.mem τ κFilter)
    (rightOrdinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rightGraph δR θ)
    (rightAgrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightGraph → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b g)
    (rightStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δR τ sourceAllowedR rightSeed)
    (rightContinuous : ∀ a b, M.mem a rightSeed → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightGraph →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x z rightGraph ∧ M.mem y z)
    (rightAllowed : ∀ a b, M.mem a rightSeed → M.mem a sourceAllowedR →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b rightGraph → M.mem b targetAllowed) :
    ∃ leftGraph commonRange,
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) leftGraph δL θ ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) leftGraph f δL ∧
      (∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b leftGraph ↔ M.mem a δL ∧ Rd_entry_d a b f) ∧
      (∀ y, M.mem y commonRange ↔
        (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y g)) ∧
      Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y θ τ targetAllowed commonRange := by
  have leftArrow := leftLeg.elementary_l V sourceModel
  exact js_cover_comparison_selected_left_common_range_l V hω tX tY sourceModel targetModel
    leftArrow rightArrow leftCrit leftGlobalGraph leftGlobalCofinal leftLimit leftGlobalFixed
    leftImage leftStrong leftCertificates leftAllowed hcf regular ωsmall τsmall rightOrdinal
    rightAgrees rightStrong rightContinuous rightAllowed

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
