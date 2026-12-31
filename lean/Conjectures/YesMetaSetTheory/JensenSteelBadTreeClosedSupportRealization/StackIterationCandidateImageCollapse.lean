import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationCandidateFactorClosure
import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.RelationRankCertificate
import YesMetaZFC.SetTheory.Collapse.RelationBounded

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

def Js_stack_candidate_membership_witness_d
    {q b C W a D Xc U R CC TC g : M.Domain} : Prop :=
  ∃ V Gc cC pC,
    Sf_ultra_d Xc D V ∧
    (∀ A, M.mem A Xc → M.MemberSubset A D → (M.mem A V ↔ M.mem A U)) ∧
    (∀ f, M.mem f Gc ↔ M.mem f Xc ∧ Fn0_d D Xc f) ∧
    Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D Xc V R cC Gc pC CC TC ∧
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g CC C ∧
    (∀ B E, Rd_entry_d B E g ↔ M.mem B CC ∧
      ∃ f, M.mem f Gc ∧ M.mem f B ∧ Ep_repr_d q a f E) ∧
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W ∧
    (∀ B B' E H, Rd_entry_d B E g → Rd_entry_d B' H g →
      (Rd_entry_d B B' TC ↔ Rd_entry_d E H W))

def Js_stack_candidate_image_graph_d
    {CC C TC g Img S : M.Domain} : Prop :=
  M.MemberSubset Img C ∧
  M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) S Img ∧
  (∀ E, M.mem E Img ↔ ∃ B, M.mem B CC ∧ Rd_entry_d B E g) ∧
  (∀ E H, Rd_entry_d E H S ↔ M.mem E Img ∧ M.mem H Img ∧
    ∃ B, M.mem B CC ∧ ∃ B', M.mem B' CC ∧
      Rd_entry_d B E g ∧ Rd_entry_d B' H g ∧ Rd_entry_d B B' TC)

def Js_stack_candidate_image_collapse_d
    {CC C TC W g Img S Y h inv σ α F : M.Domain} : Prop :=
  Js_stack_candidate_image_graph_d Z (CC := CC) (C := C) (TC := TC) (g := g)
    (Img := Img) (S := S) ∧
  M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g CC C ∧
  Wf_rel_d CC TC ∧ Wf_rel_d Img S ∧ Wf_rank0_d CC TC α F ∧
  Wc_iso_d CC TC Y h ∧
  (∀ Y' h', Wc_iso_d CC TC Y' h' → Y = Y' ∧ h = h') ∧
  M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) inv Y CC ∧
  (∀ x B, Rd_entry_d x B inv ↔ Rd_entry_d B x h) ∧
  Fn0_d Y C σ ∧
  (∀ x E, Rd_entry_d x E σ ↔ M.mem x Y ∧
    ∃ B, Rd_entry_d x B inv ∧ Rd_entry_d B E g) ∧
  (∀ x E, Rd_entry_d x E σ → M.mem E Img) ∧
  (∀ E, M.mem E Img → ∃ x, Rd_entry_d x E σ) ∧
  (∀ E H, Rd_entry_d E H S ↔ M.mem E Img ∧ M.mem H Img ∧ Rd_entry_d E H W) ∧
  (∀ x y E H, Rd_entry_d x E σ → Rd_entry_d y H σ →
    (M.mem x y ↔ Rd_entry_d E H W))

include Z in
theoremₛ js_stack_candidate_image_collapse_of_witness_l
    {q b C W a D Xc U R CC TC g : M.Domain}
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (ext : Wc_ext_d CC TC) (wf : Wf_rel_d C W) :
    ∃ Img S Y h inv σ α F,
      Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC) (W := W)
        (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv) (σ := σ)
        (α := α) (F := F) := by
  obtain_dep ⟨V, Gc, cC, pC, hV, agree, hGc, rpModel, inj, read, model, preserve⟩ := witness
  have gFn := fn0_of_function_l (ZF.modelsKP Z) inj.1
  obtainₛ Img, image := ⟪E ∈ C | ∃ B ∈ CC, Rd_entry_d(B, E, g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have image_read (E : M.Domain) :
      M.mem E Img ↔ M.mem E C ∧ ∃ B, M.mem B CC ∧ Rd_entry_d B E g := image E
  have imgC : M.MemberSubset Img C := fun E hE => ((image_read E).mp hE).1
  have image_spec (E : M.Domain) :
      M.mem E Img ↔ ∃ B, M.mem B CC ∧ Rd_entry_d B E g := by
    constructor
    · intro hE
      exact ((image_read E).mp hE).2
    · rintro ⟨B, hB, BE⟩
      exact (image_read E).mpr ⟨inj.1.output_mem_of_pairMember BE, B, hB, BE⟩
  obtainₛ S, relation, edge := ⟪E, H ∈ Img |
    ∃ B ∈ CC, ∃ B' ∈ CC,
      Rd_entry_d(B, E, g) ∧ Rd_entry_d(B', H, g) ∧ Rd_entry_d(B, B', TC)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have edge_read (E H : M.Domain) :
      Rd_entry_d E H S ↔ M.mem E Img ∧ M.mem H Img ∧
        ∃ B, M.mem B CC ∧ ∃ B', M.mem B' CC ∧
          Rd_entry_d B E g ∧ Rd_entry_d B' H g ∧ Rd_entry_d B B' TC := edge E H
  have edge_target (E H : M.Domain) (h : Rd_entry_d E H S) : Rd_entry_d E H W := by
    obtain_dep ⟨_hE, _hH, B, hB, B', hB', BE, B'H, BB'⟩ := (edge_read E H).mp h
    exact (preserve B B' E H BE B'H).mp BB'
  have wfCC : Wf_rel_d CC TC :=
    wf_of_map_l Z wf gFn (fun B B' E H hBB' hBE hB'H =>
      (preserve B B' E H hBE hB'H).mp hBB')
  have wfImg : Wf_rel_d Img S := by
    intro Y hY hne
    have hYC : M.MemberSubset Y C := fun E hE => ((image_read E).mp (hY E hE)).1
    obtain_dep ⟨E, hE, minimal⟩ := wf Y hYC hne
    refine ⟨E, hE, ?_⟩
    intro H hH hHE
    exact minimal H hH (edge_target H E hHE)
  have image_target (E H : M.Domain) :
      Rd_entry_d E H S ↔ M.mem E Img ∧ M.mem H Img ∧ Rd_entry_d E H W := by
    constructor
    · intro h
      obtain_dep ⟨hE, hH, B, hB, B', hB', BE, B'H, BB'⟩ := (edge_read E H).mp h
      exact ⟨hE, hH, (preserve B B' E H BE B'H).mp BB'⟩
    · rintro ⟨hE, hH, hEH⟩
      obtain_dep ⟨_EC, B, hB, BE⟩ := (image_read E).mp hE
      obtain_dep ⟨_HC, B', hB', B'H⟩ := (image_read H).mp hH
      exact (edge_read E H).mpr
        ⟨hE, hH, B, hB, B', hB', BE, B'H, (preserve B B' E H BE B'H).mpr hEH⟩
  obtain_dep ⟨α, F, rank⟩ := (wf_rank_exists_iff_l Z CC TC).mp wfCC
  obtain_dep ⟨Y, h, iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) wfCC ext
  have canonical (Y' h' : M.Domain) (other : Wc_iso_d CC TC Y' h') :
      Y = Y' ∧ h = h' :=
    ⟨iso.unique_l Z other, iso.graph_unique_l Z other⟩
  obtain_dep ⟨inv, invBij, inverse⟩ :=
    ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) (iso.bijection_l (ZF.modelsKP Z))
  obtain_dep ⟨σ, σFn, σRead⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) invBij.1.1 inj.1
  have sigma_image (x E : M.Domain) (hxE : Rd_entry_d x E σ) : M.mem E Img := by
    obtain_dep ⟨_hx, B, xB, BE⟩ := (σRead x E).mp hxE
    exact (image_read E).mpr
      ⟨inj.1.output_mem_of_pairMember BE, B, invBij.1.1.output_mem_of_pairMember xB, BE⟩
  have sigma_onto (E : M.Domain) (hE : M.mem E Img) : ∃ x, Rd_entry_d x E σ := by
    obtain_dep ⟨_EC, B, hB, BE⟩ := (image_read E).mp hE
    obtain_dep ⟨x, hx, Bx⟩ := iso.function.2.1 B hB
    have xInvB : Rd_entry_d x B inv := (inverse x B).mpr Bx
    exact ⟨x, (σRead x E).mpr ⟨hx, B, xInvB, BE⟩⟩
  have sigma_compare (x y E H : M.Domain)
      (hxE : Rd_entry_d x E σ) (hyH : Rd_entry_d y H σ) :
      M.mem x y ↔ Rd_entry_d E H W := by
    obtain_dep ⟨hx, B, xInvB, BE⟩ := (σRead x E).mp hxE
    obtain_dep ⟨hy, B', yInvB', B'H⟩ := (σRead y H).mp hyH
    have hB : M.mem B CC := invBij.1.1.output_mem_of_pairMember xInvB
    have hB' : M.mem B' CC := invBij.1.1.output_mem_of_pairMember yInvB'
    have Bx : Rd_entry_d B x h := (inverse x B).mp xInvB
    have B'y : Rd_entry_d B' y h := (inverse y B').mp yInvB'
    exact (iso.member B hB B' hB' x hx y hy Bx B'y).symm.trans (preserve B B' E H BE B'H)
  refine ⟨Img, S, Y, h, inv, σ, α, F, ?_⟩
  refine ⟨⟨imgC, relation, image_spec, edge_read⟩, inj, wfCC, wfImg, rank, iso,
    canonical, invBij, inverse, fn0_of_function_l (ZF.modelsKP Z) σFn, σRead, sigma_image,
    sigma_onto, image_target, sigma_compare⟩

include Z in
theoremₛ js_stack_candidate_image_collapse_l
    {q b C W a D Xc U R : M.Domain}
    (graph : Js_stack_candidate_membership_graph_d Z (q := q) (b := b)
      (C := C) (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R))
    (extensional : ∀ CC TC g, Js_stack_candidate_membership_witness_d Z (q := q)
      (b := b) (C := C) (W := W) (a := a) (D := D) (Xc := Xc) (U := U)
      (R := R) (CC := CC) (TC := TC) (g := g) → Wc_ext_d CC TC)
    (wf : Wf_rel_d C W) :
    ∃ CC TC g Img S Y h inv σ α F,
      Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC) (W := W)
        (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv) (σ := σ)
        (α := α) (F := F) := by
  obtain_dep ⟨V, Gc, cC, pC, CC, TC, g, hV, agree, hGc, rpModel, inj, read, model, preserve⟩ := graph
  have witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b)
      (C := C) (W := W) (a := a) (D := D) (Xc := Xc) (U := U)
      (R := R) (CC := CC) (TC := TC) (g := g) :=
    ⟨V, Gc, cC, pC, hV, agree, hGc, rpModel, inj, read, model, preserve⟩
  obtain_dep ⟨Img, S, Y, h, inv, σ, α, F, collapse⟩ :=
    js_stack_candidate_image_collapse_of_witness_l Z witness (extensional CC TC g witness) wf
  exact ⟨CC, TC, g, Img, S, Y, h, inv, σ, α, F, collapse⟩

include Z in
theoremₛ js_stack_candidate_image_collapse_represented_compare_l
    {CC C TC W g Img S Y h inv σ α F B B' E H : M.Domain}
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
      (σ := σ) (α := α) (F := F))
    (hBE : Rd_entry_d B E g) (hB'H : Rd_entry_d B' H g) :
    ∃ x y, M.mem x Y ∧ M.mem y Y ∧
      Rd_entry_d x B inv ∧ Rd_entry_d y B' inv ∧
      Rd_entry_d x E σ ∧ Rd_entry_d y H σ ∧
      (M.mem x y ↔ Rd_entry_d B B' TC) ∧
      (M.mem x y ↔ Rd_entry_d E H W) := by
  obtain_dep ⟨_image, inj, _wfCC, _wfImg, _rank, iso, _canonical, _invBij, inverse,
    _σFn, σRead, _sigma_image, _sigma_onto, _image_target, sigma_compare⟩ := collapse
  have hB : M.mem B CC := inj.1.input_mem_of_pairMember hBE
  have hB' : M.mem B' CC := inj.1.input_mem_of_pairMember hB'H
  obtain_dep ⟨x, hx, Bx⟩ := iso.function.2.1 B hB
  obtain_dep ⟨y, hy, B'y⟩ := iso.function.2.1 B' hB'
  have xInvB : Rd_entry_d x B inv := (inverse x B).mpr Bx
  have yInvB' : Rd_entry_d y B' inv := (inverse y B').mpr B'y
  have xE : Rd_entry_d x E σ := (σRead x E).mpr ⟨hx, B, xInvB, hBE⟩
  have yH : Rd_entry_d y H σ := (σRead y H).mpr ⟨hy, B', yInvB', hB'H⟩
  refine ⟨x, y, hx, hy, xInvB, yInvB', xE, yH, ?_, sigma_compare x y E H xE yH⟩
  exact (iso.member B hB B' hB' x hx y hy Bx B'y).symm

include Z in
theoremₛ js_stack_candidate_factor_images_compare_l
    {q b C W a D Xc U R E H : M.Domain}
    (graph : Js_stack_candidate_membership_graph_d Z (q := q) (b := b)
      (C := C) (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R))
    (extensional : ∀ CC TC g, Js_stack_candidate_membership_witness_d Z (q := q)
      (b := b) (C := C) (W := W) (a := a) (D := D) (Xc := Xc) (U := U)
      (R := R) (CC := CC) (TC := TC) (g := g) → Wc_ext_d CC TC)
    (wf : Wf_rel_d C W)
    (left : Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
      (Xc := Xc) (C := C) (E := E))
    (right : Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
      (Xc := Xc) (C := C) (E := H)) :
    ∃ CC TC g Img S Y h inv σ α F B B' x y,
      Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC) (W := W)
        (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv) (σ := σ)
        (α := α) (F := F) ∧
      M.mem B CC ∧ M.mem B' CC ∧
      Rd_entry_d B E g ∧ Rd_entry_d B' H g ∧
      M.mem x Y ∧ M.mem y Y ∧
      Rd_entry_d x B inv ∧ Rd_entry_d y B' inv ∧
      Rd_entry_d x E σ ∧ Rd_entry_d y H σ ∧
      (M.mem x y ↔ Rd_entry_d B B' TC) ∧
      (M.mem x y ↔ Rd_entry_d E H W) := by
  obtain_dep ⟨V, Gc, cC, pC, CC, TC, g, hV, agree, hGc, rpModel, inj, read, model, preserve⟩ := graph
  have witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b)
      (C := C) (W := W) (a := a) (D := D) (Xc := Xc) (U := U)
      (R := R) (CC := CC) (TC := TC) (g := g) :=
    ⟨V, Gc, cC, pC, hV, agree, hGc, rpModel, inj, read, model, preserve⟩
  obtain_dep ⟨f, hfX, hf, _hEC, hfE⟩ := left
  have hfG : M.mem f Gc := (hGc f).mpr ⟨hfX, hf⟩
  obtain_dep ⟨B, hB, hfB⟩ := rpModel.map.projection.2.2 f hfG
  have hBE : Rd_entry_d B E g := (read B E).mpr ⟨hB, f, hfG, ((rpModel.map.classes f B).mp hfB).2 f |>.mpr ⟨hfG, rp_eq_refl_l hV.base hf⟩, hfE⟩
  obtain_dep ⟨k, hkX, hk, _hHC, hkH⟩ := right
  have hkG : M.mem k Gc := (hGc k).mpr ⟨hkX, hk⟩
  obtain_dep ⟨B', hB', hkB'⟩ := rpModel.map.projection.2.2 k hkG
  have hB'H : Rd_entry_d B' H g := (read B' H).mpr ⟨hB', k, hkG, ((rpModel.map.classes k B').mp hkB').2 k |>.mpr ⟨hkG, rp_eq_refl_l hV.base hk⟩, hkH⟩
  obtain_dep ⟨Img, S, Y, h, inv, σ, α, F, collapse⟩ :=
    js_stack_candidate_image_collapse_of_witness_l Z witness (extensional CC TC g witness) wf
  obtain_dep ⟨x, y, hx, hy, xInvB, yInvB', xE, yH, candidateOrder, targetOrder⟩ :=
    js_stack_candidate_image_collapse_represented_compare_l Z collapse hBE hB'H
  exact ⟨CC, TC, g, Img, S, Y, h, inv, σ, α, F, B, B', x, y, collapse,
    hB, hB', hBE, hB'H, hx, hy, xInvB, yInvB', xE, yH, candidateOrder, targetOrder⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
