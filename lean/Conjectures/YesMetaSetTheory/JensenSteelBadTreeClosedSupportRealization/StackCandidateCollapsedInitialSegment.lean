import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackCandidateCollapseExtensionality
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationCandidateFactorClosure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraCertificate

/-! # §4.22–4.23：候选超幂坍塌的低层值与 Skolem 行

实际常值图固定的低层对象在坍塌因子的值域中。已有的内部 Skolem 运算行给出
同一次坍塌中的运算、输入和输出原像，供凝聚论证使用。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ js_stack_candidate_collapse_preimage_l
    {CC C TC W g Img S Y h inv σ α F E : M.Domain}
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
      (σ := σ) (α := α) (F := F))
    (hE : M.mem E Img) :
    ∃ x B, M.mem x Y ∧ Rd_entry_d x B inv ∧ Rd_entry_d B E g ∧ Rd_entry_d x E σ := by
  obtain_dep ⟨_image, _inj, _wfCC, _wfImg, _rank, _iso, _canonical, _invBij,
    _inverse, _σFn, σRead, _sigma_image, sigma_onto, _image_target, _sigma_compare⟩ := collapse
  obtain_dep ⟨x, hxE⟩ := sigma_onto E hE
  obtain_dep ⟨hxY, B, xB, BE⟩ := (σRead x E).mp hxE
  exact ⟨x, B, hxY, xB, BE, hxE⟩

include Z in
theoremₛ js_stack_candidate_factor_image_collapse_preimage_l
    {q b C W a D Xc U R CC TC g Img S Y h inv σ α F E : M.Domain}
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
      (σ := σ) (α := α) (F := F))
    (image : Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
      (Xc := Xc) (C := C) (E := E)) :
    ∃ x B, M.mem x Y ∧ Rd_entry_d x B inv ∧ Rd_entry_d B E g ∧
      Rd_entry_d x E σ ∧ M.mem E Img := by
  obtain_dep ⟨V, Gc, cC, pC, hV, _agree, hGc, rpModel, _inj, read,
    _model, _preserve⟩ := witness
  obtain_dep ⟨f, hfX, hf, _hEC, hfE⟩ := image
  have hfG : M.mem f Gc := (hGc f).mpr ⟨hfX, hf⟩
  obtain_dep ⟨B, hB, hfB⟩ := rpModel.map.projection.2.2 f hfG
  have hBE : Rd_entry_d B E g := (read B E).mpr
    ⟨hB, f, hfG, rpModel.map.representative_l (kp_pair_l (ZF.modelsKP Z)) hV.base hfB, hfE⟩
  have hEImg : M.mem E Img := (collapse.1.2.2.1 E).mpr ⟨B, hB, hBE⟩
  obtain_dep ⟨x, B', hxY, xB', B'E, xE⟩ :=
    js_stack_candidate_collapse_preimage_l Z collapse hEImg
  exact ⟨x, B', hxY, xB', B'E, xE, hEImg⟩

include Z in
theoremₛ js_stack_candidate_fixed_factor_image_l
    {ω κ K L X R F J O Usys A p T V q b C W i m a D Xc U P idx
      CC TC g Img Sc Yc hc inv σ α heights x : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := Sc) (Y := Yc) (h := hc) (inv := inv)
      (σ := σ) (α := α) (F := heights))
    (haJ : M.mem a J) (ha : Fn0_d m L a)
    (space : Ep_space_d κ m D) (hxXc : M.mem x Xc) (hfix : Rd_entry_d x x i) :
    ∃ E y B, Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
      (Xc := Xc) (C := C) (E := E) ∧ E = x ∧ M.mem E Img ∧
      M.mem y Yc ∧ Rd_entry_d y B inv ∧ Rd_entry_d B E g ∧ Rd_entry_d y E σ := by
  have closed : Rd_closed_d Xc := (ja_value_closed_l (ZF.models_kpi_l Z) oidx level).1
  obtain_dep ⟨f₀, hf₀Xc, hf₀, constant₀⟩ :=
    js_stack_candidate_constant_function_l Z closed hD hxXc
  obtain_dep ⟨E, hEC, hf₀E⟩ :=
    ep_repr_exists_l Z family full limit haJ ha space (inside f₀ hf₀Xc) (hf₀.mono_target_l inside)
  obtain_dep ⟨u, a', B, f, D', _, function, constant, hfB, pair, hu⟩ := constants x x hfix
  have original : Ep_repr_d q a' f x := ⟨u, B, pair, hfB, hu⟩
  have hEx := ep_repr_constant_l Z source family full limit
    (hf₀.mono_target_l inside) (function.function_l source.transitive) constant₀ constant hf₀E original
  have image : Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
      (Xc := Xc) (C := C) (E := E) := ⟨f₀, hf₀Xc, hf₀, hEC, hf₀E⟩
  obtain_dep ⟨yc, B, hyc, yB, BE, yE, hEImg⟩ :=
    js_stack_candidate_factor_image_collapse_preimage_l Z witness collapse image
  exact ⟨E, yc, B, image, hEx, hEImg, hyc, yB, BE, yE⟩

include Z in
theoremₛ js_stack_candidate_fixed_lower_layer_range_l
    {ω κ K L X R F J O Usys A p T V q b C W i m a D Xc U P idx
      CC TC g Img Sc Yc hc inv σ α heights N : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := Sc) (Y := Yc) (h := hc) (inv := inv)
      (σ := σ) (α := α) (F := heights))
    (haJ : M.mem a J) (ha : Fn0_d m L a)
    (space : Ep_space_d κ m D) (hNmem : M.mem N Xc)
    (hfixN : Rd_entry_d N N i) (hfix : ∀ x, M.mem x N → Rd_entry_d x x i) :
    M.mem N Img ∧ (∃ y, M.mem y Yc ∧ Rd_entry_d y N σ) ∧
      ∀ E, M.mem E N → M.mem E Img ∧ ∃ y, M.mem y Yc ∧ Rd_entry_d y E σ := by
  have trXc : M.TransitiveSet Xc := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨E, y, B, image, hEN, hEImg, hy, yB, BE, yE⟩ :=
    js_stack_candidate_fixed_factor_image_l Z source family full limit constants
      oidx level inside hD witness collapse haJ ha space hNmem hfixN
  have hNImg : M.mem N Img := hEN ▸ hEImg
  have hyN : Rd_entry_d y N σ := hEN ▸ yE
  refine ⟨hNImg, ⟨y, hy, hyN⟩, ?_⟩
  intro E hE
  have hEXc : M.mem E Xc := trXc N hNmem E hE
  obtain_dep ⟨E', y', B', image', hE'E, hE'Img, hy', yB', B'E', yE'⟩ :=
    js_stack_candidate_fixed_factor_image_l Z source family full limit constants
      oidx level inside hD witness collapse haJ ha space hEXc (hfix E hE)
  exact ⟨hE'E ▸ hE'Img, ⟨y', hy', hE'E ▸ yE'⟩⟩

include Z in
theoremₛ js_stack_candidate_collapsed_factor_row_l
    {ω Ω L X R F J O Usys A p T V q b C W m a D Xc U P idx c Op x Top : M.Domain}
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (family : Em_source_d ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d Ω m D)
    (graph : Js_stack_candidate_membership_graph_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R))
    (wf : Wf_rel_d C W) (hOp : M.mem Op Xc)
    (operation : Fc_value_d (kp_pair_l (ZF.modelsKP Z)) ω Top Op Xc x) :
    ∃ CC TC g Img S Y h inv σ α heights K₀ P₀ f B E yK yP yE,
      Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
        (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
        (σ := σ) (α := α) (F := heights) ∧
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D) (Xc := Xc) (C := C) (E := K₀) ∧
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D) (Xc := Xc) (C := C) (E := P₀) ∧
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D) (Xc := Xc) (C := C) (E := E) ∧
      Rs_const_d D x f ∧ M.mem B CC ∧ Rd_entry_d B E g ∧
      M.mem yK Y ∧ Rd_entry_d yK K₀ σ ∧
      M.mem yP Y ∧ Rd_entry_d yP P₀ σ ∧
      M.mem yE Y ∧ Rd_entry_d yE E σ := by
  have closed : Rd_closed_d Xc := (ja_value_closed_l (ZF.models_kpi_l Z) oidx level).1
  have trXc : M.TransitiveSet Xc := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨K₀, P₀, f, B, E, hK₀, hP₀, constant, atGraph, hE⟩ :=
    js_stack_candidate_factor_row_closed_l Z family full limit haJ ha space graph
      closed trXc inside hD hOp operation
  obtain_dep ⟨V, Gc, cC, pC, CC, TC, g, hV, agree, hGc, rpModel, inj, read,
    model, preserve, hB, hBE⟩ := atGraph
  have witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g) :=
    ⟨V, Gc, cC, pC, hV, agree, hGc, rpModel, inj, read, model, preserve⟩
  have ext : Wc_ext_d CC TC :=
    js_stack_candidate_membership_extensional_l Z oidx level sourceCode inside hD witness
  obtain_dep ⟨Img, S, Y, h, inv, σ, α, heights, collapse⟩ :=
    js_stack_candidate_image_collapse_of_witness_l Z witness ext wf
  obtain_dep ⟨yK, _BK, hyK, _yKB, _BKE, yKE, _hKImg⟩ :=
    js_stack_candidate_factor_image_collapse_preimage_l Z witness collapse hK₀
  obtain_dep ⟨yP, _BP, hyP, _yPB, _BPE, yPE, _hPImg⟩ :=
    js_stack_candidate_factor_image_collapse_preimage_l Z witness collapse hP₀
  obtain_dep ⟨yE, _BE, hyE, _yEB, _BEE, yEE, _hEImg⟩ :=
    js_stack_candidate_factor_image_collapse_preimage_l Z witness collapse hE
  exact ⟨CC, TC, g, Img, S, Y, h, inv, σ, α, heights, K₀, P₀, f, B, E, yK, yP, yE,
    collapse, hK₀, hP₀, hE, constant, hB, hBE, hyK, yKE, hyP, yPE, hyE, yEE⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
