import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackCandidateCollapsedInitialSegment

/-! # 坍塌因子的低层被动行标签

实际候选的常值代表把低层两个对象之间的普通成员关系送到真实比较关系 `W`。
已有低层 range 定理再给出同一坍塌 `σ` 下的原像，因此被动行标签对序列的成员
关系可以双向拉回。这里不把因子像假定为传递集，也不把低层逐点固定作为输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ js_stack_candidate_low_constant_representative_l
    {ω κ K L X R F J O Usys A p T V q b C W i m a D Xc U P idx
      CC TC g point : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc)
    (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
    (hpoint : M.mem point Xc) (hfix : Rd_entry_d point point i) :
    ∃ fn rep, M.mem fn Xc ∧ Fn0_d D Xc fn ∧ Rs_const_d D point fn ∧
      M.mem rep CC ∧ M.mem fn rep ∧ Rd_entry_d rep point g := by
  have closed : Rd_closed_d Xc := (ja_value_closed_l (ZF.models_kpi_l Z) oidx level).1
  obtain_dep ⟨fn₀, hfn₀Xc, hfn₀, constant₀⟩ :=
    js_stack_candidate_constant_function_l Z closed hD hpoint
  obtain_dep ⟨value, _hvalueC, hfn₀value⟩ :=
    ep_repr_exists_l Z family full limit haJ ha space (inside fn₀ hfn₀Xc)
      (hfn₀.mono_target_l inside)
  obtain_dep ⟨u, a', B₀, originalFn, D', _hD'X, function, constant,
    horiginalB, pair, hu⟩ := constants point point hfix
  have original : Ep_repr_d q a' originalFn point := ⟨u, B₀, pair, horiginalB, hu⟩
  have hvalue : value = point := ep_repr_constant_l Z source family full limit
    (hfn₀.mono_target_l inside) (function.function_l source.transitive) constant₀ constant
    hfn₀value original
  subst value
  obtain_dep ⟨V, Gc, cC, pC, hV, _agree, hGc, rpModel, _inj, read,
    _model, _preserve⟩ := witness
  have hfn₀G : M.mem fn₀ Gc := (hGc fn₀).mpr ⟨hfn₀Xc, hfn₀⟩
  obtain_dep ⟨rep, hrep, hfn₀rep⟩ := rpModel.map.projection.2.2 fn₀ hfn₀G
  have hreppoint : Rd_entry_d rep point g := (read rep point).mpr
    ⟨hrep, fn₀, hfn₀G, rpModel.map.representative_l (kp_pair_l (ZF.modelsKP Z)) hV.base hfn₀rep, hfn₀value⟩
  exact ⟨fn₀, rep, hfn₀Xc, hfn₀, constant₀, hrep, rpModel.map.representative_l (kp_pair_l (ZF.modelsKP Z)) hV.base hfn₀rep, hreppoint⟩

include Z in
/-- 低层候选对象的普通成员关系与真实比较关系 `W` 一致。证明只使用实际常值
    代表、源谓词码和同一候选商图，不假设因子像传递。 -/
theoremₛ js_stack_candidate_low_factor_mem_l
    {ω κ K L X R F J O Usys A p T V q b C W i m a D Xc U P idx code
      CC TC g left right : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) code X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
    (hleft : M.mem left Xc) (hright : M.mem right Xc)
    (hfixleft : Rd_entry_d left left i) (hfixright : Rd_entry_d right right i) :
    M.mem left right ↔ Rd_entry_d left right W := by
  obtain_dep ⟨fnLeft, repLeft, hfnLeftXc, hfnLeft, constantLeft, hrepLeft,
    hfnLeftRep, hrepLeftLeft⟩ :=
    js_stack_candidate_low_constant_representative_l Z source family full limit constants
      oidx level inside hD witness haJ ha space hleft hfixleft
  obtain_dep ⟨fnRight, repRight, hfnRightXc, hfnRight, constantRight, hrepRight,
    hfnRightRep, hrepRightRight⟩ :=
    js_stack_candidate_low_constant_representative_l Z source family full limit constants
      oidx level inside hD witness haJ ha space hright hfixright
  obtain_dep ⟨V, Gc, cC, pC, hV, _agree, hGc, rpModel, _inj, read,
    _model, preserve⟩ := witness
  have hrel : Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R fnLeft fnRight ↔ M.mem left right := by
    constructor
    · rintro ⟨A, hA, point⟩
      obtain_dep ⟨v, hv⟩ := hV.proper A hA
      obtain_dep ⟨x, hx, y, hy, hvx, hvy, hxy⟩ := point v hv
      have hvD : M.mem v D := hV.base.bounds A hA v hv
      have hxx : left = x := hfnLeft.2.2 v hvD left hleft x hx (constantLeft v hvD) hvx
      have hyy : right = y := hfnRight.2.2 v hvD right hright y hy (constantRight v hvD) hvy
      subst x
      subst y
      exact ((sourceCode.2 left right).mp hxy).2.2
    · intro hlr
      refine ⟨D, hV.base.top, fun v hv => ?_⟩
      have hvD : M.mem v D := hV.base.bounds D hV.base.top v hv
      exact ⟨left, hleft, right, hright, constantLeft v hvD, constantRight v hvD,
        (sourceCode.2 left right).mpr ⟨inside left hleft, inside right hright, hlr⟩⟩
  have hfnLeftPair := rpModel.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hrepLeft hfnLeftRep
  have hfnRightPair := rpModel.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hrepRight hfnRightRep
  have hcolumns : Rd_entry_d repLeft repRight TC ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc V R fnLeft fnRight :=
    rpModel.relation fnLeft fnRight repLeft repRight hfnLeftPair hfnRightPair
  exact hrel.symm.trans (hcolumns.symm.trans (preserve repLeft repRight left right
    hrepLeftLeft hrepRightRight))

include Z in
/-- 已有低层 range 定理给出同一真实 `σ` 下的行标签原像；普通成员关系与
    `W` 的一致使该原像对序列的成员关系双向反映原被动行标签。 -/
theoremₛ js_stack_candidate_collapsed_low_row_mem_l
    {ω κ K L X R F J O Usys A p T V q b C W i m a D Xc U P idx code
      CC TC g Img S Y h inv σ α heights N row seq : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) code X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
      (σ := σ) (α := α) (F := heights))
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
    (hN : M.mem N Xc) (hfixN : Rd_entry_d N N i)
    (hfix : ∀ x, M.mem x N → Rd_entry_d x x i)
    (hrow : M.mem row N) (hseq : M.mem seq N) :
    ∃ yRow ySeq, M.mem yRow Y ∧ M.mem ySeq Y ∧
      Rd_entry_d yRow row σ ∧ Rd_entry_d ySeq seq σ ∧
      (M.mem yRow ySeq ↔ M.mem row seq) := by
  have trXc : M.TransitiveSet Xc := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨_hNImg, _yN, hrange⟩ :=
    js_stack_candidate_fixed_lower_layer_range_l Z source family full limit constants
      oidx level inside hD witness collapse haJ ha space hN hfixN hfix
  obtain_dep ⟨_hrowImg, yRow, hyRow, hyRowRow⟩ := hrange row hrow
  obtain_dep ⟨_hseqImg, ySeq, hySeq, hySeqSeq⟩ := hrange seq hseq
  have hrowXc : M.mem row Xc := trXc N hN row hrow
  have hseqXc : M.mem seq Xc := trXc N hN seq hseq
  have hmem : M.mem row seq ↔ Rd_entry_d row seq W :=
    js_stack_candidate_low_factor_mem_l Z source family full limit constants
      oidx level sourceCode inside hD witness haJ ha space hrowXc hseqXc
      (hfix row hrow) (hfix seq hseq)
  obtain_dep ⟨_image, _inj, _wfCC, _wfImg, _rank, _iso, _canonical, _invBij,
    _inverse, _σFn, _σRead, _sigma_image, _sigma_onto, _image_target, sigma_compare⟩ := collapse
  exact ⟨yRow, ySeq, hyRow, hySeq, hyRowRow, hySeqSeq,
    (sigma_compare yRow ySeq row seq hyRowRow hySeqSeq).trans hmem.symm⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
