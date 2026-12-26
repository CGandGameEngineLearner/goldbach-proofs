import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.DiagMarkerCompNat

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open Filter
open scoped Classical Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep TensorWalls qRat RatReal)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC06.Diagonal
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerWaveEV1

/-! ## 1. `Map.PP` for `tensorLeft` and `tensorRight` over ranked product-length sheets -/

section TensorPP

variable {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength]

private lemma len_comap_eq {f : C.Arr} {W : C.Cut} (hW : W ≤ f.tgt.full) :
    len (f.comap W) = len f.ker + len (f.im ⊓ W) := by
  let p := f.tgt.proj W
  let i := f.tgt.incl f.im
  have hp_src : p.src = f.tgt := Ob.src_proj f.tgt W
  have hp_ker : p.ker = W := Ob.ker_proj hW
  have hi_tgt : i.tgt = f.tgt := Ob.tgt_incl f.tgt f.im
  have hi_im : i.im = f.im := Ob.im_incl f.im_le_full
  have hi_mono : i.Mono := Ob.mono_incl f.tgt f.im
  have hpf_ker : (p.comp f).ker = f.comap W := by
    change (p.comp f).comap ⊥ = f.comap W
    rw [Arr.comap_comp hp_src.symm]
    exact congrArg f.comap hp_ker
  have hpf_im : (p.comp f).im = p.map f.im := by
    unfold Arr.im
    rw [Arr.src_comp, Arr.map_comp]
  have hpi_im : (p.comp i).im = p.map f.im := by
    unfold Arr.im
    rw [Arr.src_comp, Arr.map_comp]
    change p.map i.im = p.map f.im
    rw [hi_im]
  have hpi_ker : (p.comp i).ker = i.comap W := by
    change (p.comp i).comap ⊥ = i.comap W
    rw [Arr.comap_comp (hi_tgt.trans hp_src.symm)]
    exact congrArg i.comap hp_ker
  have hker_i : len (i.comap W) = len (f.im ⊓ W) := by
    have hmap : i.map (i.comap W) = f.im ⊓ W := by
      rw [Arr.map_comap, hi_im]
    rw [← hmap]
    exact (hi_mono.len_map (i.comap_le_full W)).symm
  have h1 := Arr.len_add_ker (p.comp f)
  have h2 := Arr.len_add_ker (p.comp i)
  have h3 := Arr.len_add_ker f
  have hi_src_rk : i.src.rk = len f.im := by
    rw [← hi_im]; exact hi_mono.len_eq.symm
  rw [hpf_ker, Arr.src_comp] at h1
  rw [hpi_ker, Arr.src_comp, hi_src_rk, hker_i] at h2
  change len (p.comp f).im + len (f.comap W) = f.src.rk at h1
  change len (p.comp i).im + len (f.im ⊓ W) = len f.im at h2
  change len f.im + len f.ker = f.src.rk at h3
  rw [hpf_im] at h1
  rw [hpi_im] at h2
  linarith

private lemma cut_mul_mono {A₁ A₂ B₁ B₂ : C.Cut} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    A₁ * B₁ ≤ A₂ * B₂ := by
  have h1 : A₁ * B₁ ≤ A₂ * B₁ := by
    have := Rectangle.sup_mul A₁ A₂ B₁
    rw [sup_eq_right.mpr hA] at this
    exact le_sup_left.trans this.symm.le
  have h2 : A₂ * B₁ ≤ A₂ * B₂ := by
    have := Rectangle.mul_sup A₂ B₁ B₂
    rw [sup_eq_right.mpr hB] at this
    exact le_sup_left.trans this.symm.le
  exact h1.trans h2

private lemma ob_id_map_full (X : C.Ob) : X.id.map X.full = X.full := by
  change X.id.im = X.full
  exact (Ob.iso_id X).2.im

private lemma cut_inf_mul_full {X Y : C.Ob} {U V : C.Cut} (hU : U ≤ X.full) (hV : V ≤ X.full) :
    (U ⊓ V) * Y.full = U * Y.full ⊓ V * Y.full := by
  apply ranked_eq_of_le (le_inf (cut_mul_mono inf_le_left le_rfl) (cut_mul_mono inf_le_right le_rfl))
  have hm1 : len (U ⊓ V) + len (U ⊔ V) = len U + len V := (Sheet.Length.charge C).val U V
  have hm2 : len (U * Y.full ⊓ V * Y.full) + len (U * Y.full ⊔ V * Y.full) =
      len (U * Y.full) + len (V * Y.full) := (Sheet.Length.charge C).val (U * Y.full) (V * Y.full)
  rw [ProductLength.len_mul hU le_rfl, ProductLength.len_mul hV le_rfl,
    ← Rectangle.sup_mul U V Y.full, ProductLength.len_mul (sup_le hU hV) le_rfl] at hm2
  rw [ProductLength.len_mul (inf_le_left.trans hU) le_rfl]
  have h3 : (len (U ⊓ V) + len (U ⊔ V)) * len Y.full = (len U + len V) * len Y.full :=
    congrArg (· * len Y.full) hm1
  linarith

private lemma cut_full_mul_inf {X Y : C.Ob} {U V : C.Cut} (hU : U ≤ Y.full) (hV : V ≤ Y.full) :
    X.full * (U ⊓ V) = X.full * U ⊓ X.full * V := by
  apply ranked_eq_of_le (le_inf (cut_mul_mono le_rfl inf_le_left) (cut_mul_mono le_rfl inf_le_right))
  have hm1 : len (U ⊓ V) + len (U ⊔ V) = len U + len V := (Sheet.Length.charge C).val U V
  have hm2 : len (X.full * U ⊓ X.full * V) + len (X.full * U ⊔ X.full * V) =
      len (X.full * U) + len (X.full * V) := (Sheet.Length.charge C).val (X.full * U) (X.full * V)
  rw [ProductLength.len_mul le_rfl hU, ProductLength.len_mul le_rfl hV,
    ← Rectangle.mul_sup X.full U V, ProductLength.len_mul le_rfl (sup_le hU hV)] at hm2
  rw [ProductLength.len_mul le_rfl (inf_le_left.trans hU)]
  have h3 : len X.full * (len (U ⊓ V) + len (U ⊔ V)) = len X.full * (len U + len V) :=
    congrArg (len X.full * ·) hm1
  linarith

private lemma cut_comap_mul_id (f : C.Arr) (Y : C.Ob) {W : C.Cut} (hW : W ≤ f.tgt.full) :
    f.comap W * Y.full = (f * Y.id).comap (W * Y.full) := by
  have hYsrc : Y.full ≤ Y.id.src.full := le_rfl
  have hle : f.comap W * Y.full ≤ (f * Y.id).comap (W * Y.full) := by
    have hsrc : f.comap W * Y.full ≤ (f * Y.id).src.full := by
      rw [Tensor.src_mul, Ob.src_id, Rectangle.full_mul]
      exact cut_mul_mono (f.comap_le_full W) le_rfl
    have hmap : (f * Y.id).map (f.comap W * Y.full) ≤ W * Y.full := by
      rw [Rectangle.map_mul (f := f) (g := Y.id) (f.comap_le_full W) hYsrc,
        Arr.map_comap, ob_id_map_full Y]
      exact cut_mul_mono inf_le_right le_rfl
    exact (Arr.map_le_iff_le_comap hsrc).mp hmap
  apply ranked_eq_of_le hle
  have hWt : W * Y.full ≤ (f * Y.id).tgt.full := by
    rw [Tensor.tgt_mul, Ob.tgt_id, Rectangle.full_mul]
    exact cut_mul_mono hW le_rfl
  have him : (f * Y.id).im = f.im * Y.full := by
    unfold Arr.im
    rw [Tensor.src_mul, Ob.src_id, Rectangle.full_mul,
      Rectangle.map_mul (f := f) (g := Y.id) le_rfl hYsrc, ob_id_map_full Y]
  have hker : len (f * Y.id).ker = len f.ker * len Y.full := by
    have h1 := Arr.len_add_ker (f * Y.id)
    have h2 := Arr.len_add_ker f
    change len (f * Y.id).im + len (f * Y.id).ker = (f * Y.id).src.rk at h1
    change len f.im + len f.ker = len f.src.full at h2
    have hsrc : (f * Y.id).src.rk = len f.src.full * len Y.full := by
      rw [Tensor.src_mul, Ob.src_id]
      change len (f.src * Y).full = len f.src.full * len Y.full
      rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]
    rw [him, ProductLength.len_mul f.im_le_full le_rfl, hsrc] at h1
    have h3 : (len f.im + len f.ker) * len Y.full = len f.src.full * len Y.full :=
      congrArg (· * len Y.full) h2
    linarith
  rw [len_comap_eq hWt, hker, him, ← cut_inf_mul_full f.im_le_full hW,
    ProductLength.len_mul (inf_le_left.trans f.im_le_full) le_rfl,
    ProductLength.len_mul (f.comap_le_full W) le_rfl, len_comap_eq hW]
  exact le_of_eq (by ring)

private lemma cut_comap_id_mul (X : C.Ob) (f : C.Arr) {W : C.Cut} (hW : W ≤ f.tgt.full) :
    X.full * f.comap W = (X.id * f).comap (X.full * W) := by
  have hXsrc : X.full ≤ X.id.src.full := le_rfl
  have hle : X.full * f.comap W ≤ (X.id * f).comap (X.full * W) := by
    have hsrc : X.full * f.comap W ≤ (X.id * f).src.full := by
      rw [Tensor.src_mul, Ob.src_id, Rectangle.full_mul]
      exact cut_mul_mono le_rfl (f.comap_le_full W)
    have hmap : (X.id * f).map (X.full * f.comap W) ≤ X.full * W := by
      rw [Rectangle.map_mul (f := X.id) (g := f) hXsrc (f.comap_le_full W),
        Arr.map_comap, ob_id_map_full X]
      exact cut_mul_mono le_rfl inf_le_right
    exact (Arr.map_le_iff_le_comap hsrc).mp hmap
  apply ranked_eq_of_le hle
  have hWt : X.full * W ≤ (X.id * f).tgt.full := by
    rw [Tensor.tgt_mul, Ob.tgt_id, Rectangle.full_mul]
    exact cut_mul_mono le_rfl hW
  have him : (X.id * f).im = X.full * f.im := by
    unfold Arr.im
    rw [Tensor.src_mul, Ob.src_id, Rectangle.full_mul,
      Rectangle.map_mul (f := X.id) (g := f) hXsrc le_rfl, ob_id_map_full X]
  have hker : len (X.id * f).ker = len X.full * len f.ker := by
    have h1 := Arr.len_add_ker (X.id * f)
    have h2 := Arr.len_add_ker f
    change len (X.id * f).im + len (X.id * f).ker = (X.id * f).src.rk at h1
    change len f.im + len f.ker = len f.src.full at h2
    have hsrc : (X.id * f).src.rk = len X.full * len f.src.full := by
      rw [Tensor.src_mul, Ob.src_id]
      change len (X * f.src).full = len X.full * len f.src.full
      rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]
    rw [him, ProductLength.len_mul le_rfl f.im_le_full, hsrc] at h1
    have h3 : len X.full * (len f.im + len f.ker) = len X.full * len f.src.full :=
      congrArg (len X.full * ·) h2
    linarith
  rw [len_comap_eq hWt, hker, him, ← cut_full_mul_inf f.im_le_full hW,
    ProductLength.len_mul le_rfl (inf_le_left.trans f.im_le_full),
    ProductLength.len_mul le_rfl (f.comap_le_full W), len_comap_eq hW]
  exact le_of_eq (by ring)

instance instPPTensorLeft (R : C.Ob) : (tensorLeft R).PP where
  cut U := R.full * U
  bot := Rectangle.mul_bot R.full
  sup U V := Rectangle.mul_sup R.full U V
  full Y _ := (Rectangle.full_mul R Y).symm
  inf _ _ _ _ hu hv := cut_full_mul_inf hu hv
  map f U _ _ hu := by
    have hRsrc : R.full ≤ R.id.src.full := le_rfl
    change R.full * f.map U = (R.id * f).map (R.full * U)
    rw [Rectangle.map_mul (f := R.id) (g := f) hRsrc hu, ob_id_map_full R]
  comap f U _ _ hu := cut_comap_id_mul R f hu

instance instPPTensorRight (R : C.Ob) : (tensorRight R).PP where
  cut U := U * R.full
  bot := Rectangle.bot_mul R.full
  sup U V := Rectangle.sup_mul U V R.full
  full Y _ := (Rectangle.full_mul Y R).symm
  inf _ _ _ _ hu hv := cut_inf_mul_full hu hv
  map f U _ _ hu := by
    have hRsrc : R.full ≤ R.id.src.full := le_rfl
    change f.map U * R.full = (f * R.id).map (U * R.full)
    rw [Rectangle.map_mul (f := f) (g := R.id) hu hRsrc, ob_id_map_full R]
  comap f U _ _ hu := cut_comap_mul_id f R hu

end TensorPP

lemma arr_on_mul {C : Sheet} [C.Tensor] {f g : C.Arr} {X₁ Y₁ X₂ Y₂ : C.Ob}
    (hf : f.On X₁ Y₁) (hg : g.On X₂ Y₂) : (f * g).On (X₁ * X₂) (Y₁ * Y₂) :=
  ⟨by rw [Tensor.src_mul, hf.src, hg.src], by rw [Tensor.tgt_mul, hf.tgt, hg.tgt]⟩

/-! ## 2. Transport of `TensorWalls.IsStd` along strict monoidal injective functors -/

section MapIsStd

lemma arr_comp_of_inj {C D : Sheet} (F : C.Map D) [F.Total]
    (hi : Function.Injective F.ob) (g f : C.Arr) :
    F.arr (g.comp f) = (F.arr g).comp (F.arr f) := by
  by_cases he : f.tgt = g.src
  · exact map_arr_compT F he
  · have he' : (F.arr f).tgt ≠ (F.arr g).src := by
      rw [F.tgt_arr, F.src_arr]
      exact fun e => he (hi e)
    rw [Arr.comp_of_ne (Ne.symm he), Arr.comp_of_ne (Ne.symm he'),
      map_arr_zeroT F, F.src_arr, F.tgt_arr]

lemma wallLaws_map_of_inj {C D : Sheet} (F : C.Map D) [F.Total]
    {J : Type} {W : WallRep C J} {dom : WallDom}
    (h : W.Laws dom) (hi : Function.Injective F.ob) :
    (W.map F).Laws dom where
  on ha hp := map_arr_on F (h.on ha hp)
  zero ha hp he := (congrArg F.arr (h.zero ha hp he)).trans (map_arr_idT F _)
  add ha hp hq he := (congrArg F.arr (h.add ha hp hq he)).trans (arr_comp_of_inj F hi _ _)
  comm ha hp hq := by
    have hc := congrArg F.arr (h.comm ha hp hq)
    rw [arr_comp_of_inj F hi, arr_comp_of_inj F hi] at hc
    exact hc

lemma wallMarkLaws_map_of_inj {C D : Sheet} (F : C.Map D) [F.Total]
    {T : SeedC06.Tower} {W : WallRep C ℤ} {dom : WallDom} {P : HMat ℕ → Prop} {m : MarkMap T C}
    (h : W.MarkLaws dom P m) (hi : Function.Injective F.ob) :
    (W.map F).MarkLaws dom P (m.map F) where
  on ha hv hu := map_arr_on F (h.on ha hv hu)
  one ha := (congrArg F.arr (h.one ha)).trans (map_arr_idT F _)
  add ha hv hs ht := (congrArg F.arr (h.add ha hv hs ht)).trans
    (map_arr_addT F ((h.on ha hv hs).par (h.on ha hv ht)))
  mul ha hv hk hs ht := (congrArg F.arr (h.mul ha hv hk hs ht)).trans (arr_comp_of_inj F hi _ _)
  comm ha hv hs hp := by
    have hc := congrArg F.arr (h.comm ha hv hs hp)
    rw [arr_comp_of_inj F hi, arr_comp_of_inj F hi] at hc
    exact hc

lemma wallCover_map {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {J : Type} {W : WallRep C J} {dom : WallDom} (h : W.Cover dom) :
    (W.map F).Cover dom := by
  intro A p q ha hp hq alt hnz
  have hnz' : (W.X A).full ≠ ⊥ := fun hb => hnz (by
    change (F.ob (W.X A)).full = ⊥
    rw [← Map.PP.full (F := F) _ (Map.Total.all _), hb, Map.PP.bot (F := F)])
  have h1 := h ha hp hq alt hnz'
  have h2 := congrArg (Map.PP.cut (F := F)) h1
  have him (a : C.Arr) : Map.PP.cut (F := F) a.im = (F.arr a).im := by
    unfold Arr.im
    rw [Map.PP.map (F := F) a a.src.full (Map.Total.all _) (Map.Total.all _) le_rfl,
      Map.PP.full (F := F) a.src (Map.Total.all _), F.src_arr]
  rw [Map.PP.sup (F := F), him, him, Map.PP.full (F := F) _ (Map.Total.all _)] at h2
  exact h2

lemma wallMarkCover_map {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {T : SeedC06.Tower} {W : WallRep C ℤ} {dom : WallDom} {P : HMat ℕ → Prop} {m : MarkMap T C}
    (h : W.MarkCover dom P m) :
    (W.map F).MarkCover dom P (m.map F) := by
  intro A H s t ha hH hstep hpen hnz
  have hnz' : (W.X A).full ≠ ⊥ := fun hb => hnz (by
    change (F.ob (W.X A)).full = ⊥
    rw [← Map.PP.full (F := F) _ (Map.Total.all _), hb, Map.PP.bot (F := F)])
  have h1 := h ha hH hstep hpen hnz'
  have h2 := congrArg (Map.PP.cut (F := F)) h1
  have him (a : C.Arr) : Map.PP.cut (F := F) a.im = (F.arr a).im := by
    unfold Arr.im
    rw [Map.PP.map (F := F) a a.src.full (Map.Total.all _) (Map.Total.all _) le_rfl,
      Map.PP.full (F := F) a.src (Map.Total.all _), F.src_arr]
  rw [Map.PP.sup (F := F), him, him, Map.PP.full (F := F) _ (Map.Total.all _)] at h2
  exact h2

lemma tensorWalls_isStd_mono {C : Sheet} [C.Tensor] [C.Length] {Y : TensorWalls C}
    {pool₁ pool₂ : Set ℕ} {rw : Bool} (h : Y.IsStd pool₂ rw) (hsub : pool₁ ⊆ pool₂) :
    Y.IsStd pool₁ rw where
  coherent :=
    { on := fun hs ht st ha hb => h.coherent.on (hs.trans hsub) (ht.trans hsub) st ha hb
      iso := fun hs ht st ha hb => h.coherent.iso (hs.trans hsub) (ht.trans hsub) st ha hb
      mul_unit := fun hs ha => h.coherent.mul_unit (hs.trans hsub) ha
      assoc := fun hs ht hu st su tu ha hb hc =>
        h.coherent.assoc (hs.trans hsub) (ht.trans hsub) (hu.trans hsub) st su tu ha hb hc
      d_left := fun hs ht st ha hb hp =>
        h.coherent.d_left (hs.trans hsub) (ht.trans hsub) st ha hb hp
      d_right := fun hs ht st ha hb hp =>
        h.coherent.d_right (hs.trans hsub) (ht.trans hsub) st ha hb hp
      unit := h.coherent.unit
      comm := fun hs ht st ha hb => h.coherent.comm (hs.trans hsub) (ht.trans hsub) st ha hb }
  std hs := h.std (hs.trans hsub)

lemma tensorWalls_isStd_map_upConst [UPTheory] {C : Sheet}
    [C.Length] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength]
    {Y : TensorWalls C} {pool : Set ℕ} {rw : Bool} (U : Ultrafilter ℕ)
    (h : Y.IsStd pool rw) :
    letI : (SheetU U C).Tensor := UPP.instUPTensor
    (Y.map (upConstMap U C)).IsStd pool rw := by
  letI : (SheetU U C).Tensor := UPP.instUPTensor
  let F := upConstMap U C
  have hi : Function.Injective F.ob := injective_upConstMap_ob U C
  refine ⟨{
    on := fun hs ht st ha hb => by
      change (F.arr (Y.mul _ _ _ _)).On (F.ob (Y.X _ _) * F.ob (Y.X _ _)) (F.ob (Y.X _ _))
      rw [← upConstMap_ob_mul U C]
      exact map_arr_on F (h.coherent.on hs ht st ha hb)
    iso := fun hs ht st ha hb => map_iso_arrT F (h.coherent.iso hs ht st ha hb)
    mul_unit := fun hs ha => by
      change F.arr (Y.mul _ ∅ _ 0) = (F.ob (Y.X _ _)).id
      rw [h.coherent.mul_unit hs ha, map_arr_idT F]
    assoc := fun hs ht hu st su tu ha hb hc => by
      have e := congrArg F.arr (h.coherent.assoc hs ht hu st su tu ha hb hc)
      rw [arr_comp_of_inj F hi, arr_comp_of_inj F hi,
        upConstMap_arr_mul U C, upConstMap_arr_mul U C, map_arr_idT F, map_arr_idT F] at e
      exact e
    d_left := fun hs ht st ha hb hp => by
      have e := congrArg F.arr (h.coherent.d_left hs ht st ha hb hp)
      rw [arr_comp_of_inj F hi, arr_comp_of_inj F hi,
        upConstMap_arr_mul U C, map_arr_idT F] at e
      exact e
    d_right := fun hs ht st ha hb hp => by
      have e := congrArg F.arr (h.coherent.d_right hs ht st ha hb hp)
      rw [arr_comp_of_inj F hi, arr_comp_of_inj F hi,
        upConstMap_arr_mul U C, map_arr_idT F] at e
      exact e
    unit := by
      change F.ob (Y.X ∅ 0) = 1
      rw [h.coherent.unit, upConstMap_ob_one U C]
    comm := fun hs ht st ha hb => by
      have e := congrArg F.arr (h.coherent.comm hs ht st ha hb)
      have hsw (X Z : C.Ob) : F.arr (X.swap Z) = (F.ob X).swap (F.ob Z) := upConstMap_arr_braid U C X Z
      rw [arr_comp_of_inj F hi, hsw] at e
      exact e
  }, fun hs => ⟨wallLaws_map_of_inj F (h.std hs).laws hi,
    wallCover_map F (h.std hs).cover, fun ha => by
      change (F.ob (Y.X _ _)).rk = _
      rw [upConstMap_rk U C, (h.std hs).rk ha]⟩⟩

end MapIsStd

/-! ## 3. Coupled diagonal transfer (`C06/Diagonal/Coupled.lean`) -/

section Coupled

variable {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
  [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB]
  {T : SeedC06.Tower} {g : Chart} {Y : TensorWalls C} {p t : Finset ℕ} {A B H : HMat ℕ}

abbrev stageSystems (s : Stages T g Y) (p : Finset ℕ) (i : ℕ) : WallRep C ℤ :=
  (s.W i).wall p

structure StageSeat (s : Stages T g Y) (p : Finset ℕ) where
  batch : Batch g p (stageSystems s p)
  ink : batch.Ink (fun i => (s.W i).mark p)

lemma stages_seat [T.BasicLaws] (s : Stages T g Y) (hp : g.Scope p) :
    Nonempty (StageSeat s p) := by
  obtain ⟨b⟩ := Batch.build_std hp (fun i => s.std i hp.upper)
  obtain ⟨ink⟩ := b.ink (m := fun i => (s.W i).mark p) (fun i =>
    ⟨(s.laws i).markLaws (Finset.coe_subset.mpr hp.upper),
     (s.laws i).linear (Finset.coe_subset.mpr hp.upper),
     s.markCover i hp.upper⟩)
  exact ⟨⟨b, ink⟩⟩

def stageCore (s : Stages T g Y) (i : ℕ) : C.Ob := (s.W i).X ∅ (thin g.l i)

def stageIdentify (s : Stages T g Y) (p : Finset ℕ) (A : HMat ℕ) (i : ℕ) : C.Arr :=
  (s.W i).mul ∅ p (thin g.l i) A

lemma chart_thin_ok (g : Chart) (i : ℕ) : (g.dom ∅).Valid (thin g.l i) :=
  WallDom.valid_mono Finset.subset_union_left (WallDom.valid_thin g.l i)

lemma stageCore_rk (s : Stages T g Y) (i : ℕ) : (stageCore s i).rk = 1 := by
  unfold stageCore
  rw [(s.std i (Finset.empty_subset _)).rk (chart_thin_ok g i)]
  have h1 := scale_mul_detP_thin_add (l := g.l) (p := ∅) (Finset.disjoint_empty_right g.l)
    (WallDom.valid_zero ∅).1 i
  have h0 : ((0 : HMat ℕ).restr (∅ : Finset ℕ)).detP = 1 := by
    have hpd : ((0 : HMat ℕ).restr (∅ : Finset ℕ)).PosDef := fun x hx => by
      exfalso; apply hx; apply QMat.ext; intro j _; exact (Finset.notMem_empty j.1 j.2).elim
    rw [hpd.detP_eq]
    have h1eq : ((0 : HMat ℕ).restr (∅ : Finset ℕ)).mat = 1 := by
      apply QMat.ext; intro j _; exact (Finset.notMem_empty j.1 j.2).elim
    unfold HMat.det
    rw [h1eq, QMat.gdet_one]
  rw [add_zero, h0] at h1
  exact h1

lemma stageCore_tendsto (s : Stages T g Y) (U : Ultrafilter ℕ) :
    Tendsto (fun i => (stageCore s i).rk) U (𝓝 1) := by
  simp only [stageCore_rk]; exact tendsto_const_nhds

lemma stageCore_fits (s : Stages T g Y) (U : Ultrafilter ℕ) :
    UP.Fits (C := fun _ => C) U (stageCore s) :=
  fits_of_tendsto (stageCore_tendsto s U)

section WithUP

variable [UPTheory] (U : Ultrafilter ℕ)

local instance instTenU' : (SheetU U C).Tensor := UPP.instUPTensor

def stageS (s : Stages T g Y) : (SheetU U C).Ob :=
  uob (C := fun _ => C) U (stageCore s)

lemma rank_stageS (s : Stages T g Y) : (stageS U s).rk = 1 :=
  tendsto_nhds_unique (uob_rk (stageCore_fits s U)) (stageCore_tendsto s U)

def stageIdentifyLim (s : Stages T g Y) (p : Finset ℕ) (A : HMat ℕ) : (SheetU U C).Arr :=
  uarr (C := fun _ => C) U (stageIdentify s p A)

lemma seat_sub {s : Stages T g Y} (a : StageSeat s p) : p ⊆ g.env := a.batch.scope.upper

lemma seat_on {s : Stages T g Y} (a : StageSeat s p) (ha : (WallDom.rat p).Valid A) (i : ℕ) :
    (stageIdentify s p A i).On (stageCore s i * Y.X p A) ((s.W i).X p (chartStrip g A i)) := by
  have h := (s.laws i).action.on (Finset.coe_subset.mpr (Finset.empty_subset _))
    (Finset.coe_subset.mpr (seat_sub a)) (by simp) (chart_thin_ok g i) ha
  rw [Finset.empty_union] at h
  exact h

lemma seat_fit {s : Stages T g Y} (a : StageSeat s p) (ha : (WallDom.rat p).Valid A) :
    UP.FitsArr (C := fun _ => C) U (stageIdentify s p A) :=
  fitsArr_of_on (fits_mul (stageCore_fits s U) (fits_const (Y.X p A)))
    (a.batch.strip_fit U ha) (Eventually.of_forall (seat_on a ha))

lemma seat_iso {s : Stages T g Y} (a : StageSeat s p) :
    (diagTensor (stageS U s) ((Y.map (upConstMap U C)).wall p)).Iso (WallDom.rat p)
      (diagNarrow U g.l (stageSystems s p)) (stageIdentifyLim U s p) where
  on {A} ha := by
    have q := uarr_on (U := U) (C := fun _ => C) (Eventually.of_forall (seat_on a ha))
    rw [uob_mul (stageCore_fits s U) (fits_const (Y.X p A))] at q
    exact q
  iso {A} ha := uarr_iso (seat_fit U a ha) (Eventually.of_forall fun i =>
    (s.laws i).action.iso (Finset.coe_subset.mpr (Finset.empty_subset _))
      (Finset.coe_subset.mpr (seat_sub a)) (by simp) (chart_thin_ok g i) ha)
  comm {A w} ha hw := by
    have hs := (WallDom.rat_closed p).step ha hw
    have hd : UP.FitsArr (C := fun _ => C) U (fun i => (s.W i).d p w (chartStrip g A i)) :=
      fitsArr_of_on (a.batch.strip_fit U ha) (a.batch.strip_fit U hs)
        (Eventually.of_forall fun i => by
          rw [chartStrip_add]
          exact ((s.laws i).laws (Finset.coe_subset.mpr (seat_sub a))).on
            (chartStrip_valid g ha i) (WallDom.step_mono_finset Finset.subset_union_right hw))
    have eq (i : ℕ) : (stageIdentify s p (A + w.wt) i).comp ((stageCore s i).id * Y.d p w A) =
        ((s.W i).d p w (chartStrip g A i)).comp (stageIdentify s p A i) := by
      have h := (s.laws i).action.d_right (Finset.coe_subset.mpr (Finset.empty_subset _))
        (Finset.coe_subset.mpr (seat_sub a)) (by simp) (chart_thin_ok g i) ha hw
      rw [Finset.empty_union] at h
      exact h
    have q := uarr_congr (U := U) (C := fun _ => C) (Eventually.of_forall eq)
    have hcore_id : UP.FitsArr (C := fun _ => C) U (fun i => (stageCore s i).id) :=
      fitsArr_id (stageCore_fits s U)
    rw [uarr_comp (seat_fit U a hs) (fitsArr_mul hcore_id (fitsArr_const (Y.d p w A))),
      uarr_mul hcore_id (fitsArr_const (Y.d p w A)), uarr_id (stageCore_fits s U),
      uarr_comp hd (seat_fit U a ha)] at q
    exact q

lemma seat_typed {s : Stages T g Y} (a : StageSeat s p) :
    WallTyped (diagTensor (stageS U s) ((Y.map (upConstMap U C)).wall p)) (WallDom.rat p) :=
  fun {_ _} ha hw =>
    arr_on_mul (⟨rfl, rfl⟩ : (stageS U s).id.On (stageS U s) (stageS U s))
      (map_arr_on (upConstMap U C) ((s.stdY.std (Finset.coe_subset.mpr (seat_sub a))).laws.on ha hw))

def seatMark {s : Stages T g Y} [FreeUl U] [T.BasicLaws] (a : StageSeat s p) :
    MarkMap T (SheetU U C) :=
  transport (stageIdentifyLim U s p) (a.ink.transfer U)

lemma seat_marks {s : Stages T g Y} [FreeUl U] [T.BasicLaws] (a : StageSeat s p) :
    DiagActs p g.r (diagTensor (stageS U s) ((Y.map (upConstMap U C)).wall p)) (seatMark U a) ∧
    (seatMark U a).Intertwine (WallDom.rat p) (WallDom.rat g.r).Valid
      (a.ink.transfer U) (stageIdentifyLim U s p) :=
  acts_transport (seat_iso U a) (seat_typed U a) (a.batch.typed U)
    (a.ink.acts_transfer U) a.batch.scope.lower

def stageTens (L : C.Ob) : Port U C C where
  F := tensorRight L
  G := tensorRight ((upConstMap U C).ob L)
  total := inferInstance
  pp := inferInstance
  limTotal := inferInstance
  lift := by
    have h : UP.Fits (C := fun _ => C) U (fun _ => L) := fits_const L
    refine ⟨fun hx => fits_mul hx h, fun hx => (uob_mul hx h).symm, fun hf => ?_⟩
    have e := uarr_mul hf (fitsArr_id h)
    rw [uarr_id h] at e
    exact e.symm

section Split

variable {s : Stages T g Y} (a : StageSeat s g.r) (b : StageSeat s (g.r ∪ t))
  (d : Disjoint g.r t) (v : (WallDom.rat t).Valid B)

def stageSplit : Comparison U C a.batch b.batch where
  l := stageTens U (Y.X t B)
  r := Port.id U C
  sub := Finset.subset_union_left
  z := B
  valid := WallDom.valid_mono Finset.subset_union_right v
  f i A := (s.W i).mul g.r t A B
  hom i := by
    have ht : t ⊆ g.env := Finset.subset_union_right.trans (seat_sub b)
    constructor
    · intro A ha
      have e := (s.laws i).action.on (Finset.coe_subset.mpr (seat_sub a))
        (Finset.coe_subset.mpr ht) d ha v
      rw [add_comm] at e
      exact e
    · intro A w ha hw
      have e := (s.laws i).action.d_left (Finset.coe_subset.mpr (seat_sub a))
        (Finset.coe_subset.mpr ht) d ha v hw
      rw [add_comm A B] at e
      exact e

lemma stageSplit_inter : (stageSplit U a b d v).Intertwines
    (fun i => (s.W i).mark g.r) (fun i => (s.W i).mark (g.r ∪ t)) := by
  intro i A H u ha h hu
  have ht : t ⊆ g.env := Finset.subset_union_right.trans (seat_sub b)
  rw [show (stageSplit U a b d v).z = B from rfl, add_comm B A, chartStrip_add]
  exact (s.laws i).compat (Finset.coe_subset.mpr (seat_sub a))
    (Finset.coe_subset.mpr ht) d (chartStrip_valid g ha i) v h hu

lemma stageSplit_assoc (ha : (WallDom.rat g.r).Valid A) :
    ((stageSplit U a b d v).thinMap A).comp
        (stageIdentifyLim U s g.r A * ((Y.map (upConstMap U C)).X t B).id) =
      (stageIdentifyLim U s (g.r ∪ t) (A + B)).comp
        ((stageS U s).id * (Y.map (upConstMap U C)).mul g.r t A B) := by
  have ht : t ⊆ g.env := Finset.subset_union_right.trans (seat_sub b)
  have eq (i : ℕ) : ((stageSplit U a b d v).f i (chartStrip g A i)).comp
        (stageIdentify s g.r A i * (Y.X t B).id) =
      (stageIdentify s (g.r ∪ t) (A + B) i).comp ((stageCore s i).id * Y.mul g.r t A B) := by
    have h := (s.laws i).action.assoc (Finset.coe_subset.mpr (Finset.empty_subset _))
      (Finset.coe_subset.mpr (seat_sub a)) (Finset.coe_subset.mpr ht)
      (by simp) (by simp) d (chart_thin_ok g i) ha v
    rw [Finset.empty_union] at h
    exact h
  have hv := WallDom.valid_add (WallDom.valid_mono Finset.subset_union_left ha)
    (WallDom.valid_mono Finset.subset_union_right v)
  have hb : UP.Fits (C := fun _ => C) U (fun _ => Y.X t B) := fits_const (Y.X t B)
  have q := uarr_congr (U := U) (C := fun _ => C) (Eventually.of_forall eq)
  rw [uarr_comp ((stageSplit U a b d v).fits ha) (fitsArr_mul (seat_fit U a ha) (fitsArr_id hb)),
    uarr_mul (seat_fit U a ha) (fitsArr_id hb), uarr_id hb,
    uarr_comp (seat_fit U b hv) (fitsArr_mul (fitsArr_id (stageCore_fits s U))
      (fitsArr_const (Y.mul g.r t A B))),
    uarr_mul (fitsArr_id (stageCore_fits s U)) (fitsArr_const (Y.mul g.r t A B)),
    uarr_id (stageCore_fits s U)] at q
  exact q

lemma stageSplit_trans [FreeUl U] [T.BasicLaws] {u : T.A}
    (ha : (WallDom.rat g.r).Valid A) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    ((stageSplit U a b d v).thinMap (A + H)).comp
        (a.ink.transfer U H A u * ((Y.map (upConstMap U C)).X t B).id) =
      (b.ink.transfer U H (A + B) u).comp ((stageSplit U a b d v).thinMap A) := by
  rw [add_comm A B]
  exact (stageSplit U a b d v).transfer_comm a.ink b.ink (stageSplit_inter U a b d v) ha h hu

include d v in
lemma stageSplit_compatible [FreeUl U] [T.BasicLaws] {u : T.A}
    (ha : (WallDom.rat g.r).Valid A) (h : (WallDom.rat g.r).Valid H) (hu : u ∈ T.H H) :
    ((stageS U s).id * (Y.map (upConstMap U C)).mul g.r t (A + H) B).comp
        (seatMark U a H A u * ((Y.map (upConstMap U C)).X t B).id) =
      (seatMark U b H (A + B) u).comp ((stageS U s).id * (Y.map (upConstMap U C)).mul g.r t A B) := by
  have ht : t ⊆ g.env := Finset.subset_union_right.trans (seat_sub b)
  have hv := WallDom.valid_add (WallDom.valid_mono Finset.subset_union_left ha)
    (WallDom.valid_mono Finset.subset_union_right v)
  have hv' := WallDom.valid_add hv (WallDom.valid_mono Finset.subset_union_left h)
  have hv'' := WallDom.valid_add ha h
  have hstd1 := tensorWalls_isStd_map_upConst U s.stdY
  have hmul_on := hstd1.coherent.on (Finset.coe_subset.mpr (seat_sub a))
    (Finset.coe_subset.mpr ht) d hv'' v
  have w := (seat_iso U b).on hv'
  apply ((seat_iso U b).iso hv').1.cancel
  · rw [Arr.tgt_comp, Tensor.tgt_mul, hmul_on.tgt, add_right_comm, w.src]; rfl
  · rw [Arr.tgt_comp, ((seat_marks U b).1.laws.on hv h hu).tgt, w.src]
  have e := (seat_marks U a).1.laws.on ha h hu
  have f := (a.ink.acts_transfer U).laws.on ha h hu
  rw [← Arr.comp_assoc, add_right_comm A B H, ← stageSplit_assoc U a b d v hv'',
    Arr.comp_assoc,
    arr_comp_mul_id ((Y.map (upConstMap U C)).X t B) (e.tgt.trans ((seat_iso U a).on hv'').src.symm),
    (seat_marks U a).2 ha h hu,
    ← arr_comp_mul_id ((Y.map (upConstMap U C)).X t B) (((seat_iso U a).on ha).tgt.trans f.src.symm),
    ← Arr.comp_assoc, stageSplit_trans U a b d v ha h hu,
    Arr.comp_assoc, stageSplit_assoc U a b d v ha,
    ← Arr.comp_assoc, ← (seat_marks U b).2 hv h hu, add_right_comm A B H, Arr.comp_assoc]

end Split

theorem stages_spectator [FreeUl U] [T.BasicLaws] (s : Stages T g Y)
    (ht : t ⊆ g.env) (d : Disjoint g.r t) :
    ∃ S₀ m n, DiagSpectator (T := T) g.r t (Y.map (upConstMap U C)) S₀ m n := by
  have hmin : g.Scope g.r := ⟨Finset.Subset.refl g.r, g.sub⟩
  have hbig : g.Scope (g.r ∪ t) := ⟨Finset.subset_union_left, Finset.union_subset g.sub ht⟩
  obtain ⟨a⟩ := stages_seat s hmin
  obtain ⟨b⟩ := stages_seat s hbig
  exact ⟨stageS U s, seatMark U a, seatMark U b,
    rank_stageS U s, (seat_marks U a).1, (seat_marks U b).1,
    fun ha hb h hu => stageSplit_compatible U a b d hb ha h hu⟩

end WithUP

end Coupled

end Conjectures.Bsd.DiagFirst
