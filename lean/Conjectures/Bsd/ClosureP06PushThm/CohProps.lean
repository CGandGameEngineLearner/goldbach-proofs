import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase2Sig

noncomputable section

namespace Conjectures.Bsd.ClosureP06PushThm.P06Push

open Set Filter MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet.Map.Total

/-! ## Section 1: Basic Sheet, Tensor, Rectangle, and Map helpers -/

section BasicSheet

lemma cut_mul_mono_left {C : Sheet} [C.Tensor] [C.Rectangle]
    {U V W : C.Cut} (h : U ≤ V) : U * W ≤ V * W := by
  have hs := Rectangle.sup_mul U V W
  rw [sup_eq_right.mpr h] at hs
  exact sup_eq_right.mp hs.symm

lemma cut_mul_mono_right {C : Sheet} [C.Tensor] [C.Rectangle]
    {U V W : C.Cut} (h : V ≤ W) : U * V ≤ U * W := by
  have hs := Rectangle.mul_sup U V W
  rw [sup_eq_right.mpr h] at hs
  exact sup_eq_right.mp hs.symm

lemma cut_mul_mono {C : Sheet} [C.Tensor] [C.Rectangle]
    {U U' V V' : C.Cut} (hu : U ≤ U') (hv : V ≤ V') : U * V ≤ U' * V' :=
  (cut_mul_mono_left hu).trans (cut_mul_mono_right hv)

lemma cut_mul_le_full {C : Sheet} [C.Tensor] [C.Rectangle]
    {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U * V ≤ (X * Y).full := by
  rw [Rectangle.full_mul]
  exact cut_mul_mono hu hv

lemma im_right {C : Sheet} [C.Tensor] [C.Rectangle] (f : C.Arr) (Z : C.Ob) :
    (f * Z.id).im = f.im * Z.full := by
  unfold Arr.im
  rw [Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl,
    Ob.src_id, Ob.map_id, inf_idem]

lemma ker_right {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle]
    (f : C.Arr) {Z : C.Ob} (hZ : Z.Flat) :
    (f * Z.id).ker = f.ker * Z.full := by
  have e : Exact (f.src.incl f.ker) f := ⟨Ob.tgt_incl .., Ob.im_incl f.ker_le_full⟩
  rw [← (hZ e).eq, im_right, e.eq]

lemma iso_right {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle]
    {f : C.Arr} (hf : f.Iso) {Z : C.Ob} (hZ : Z.Flat) :
    (f * Z.id).Iso := by
  refine ⟨?_, ?_⟩
  · rw [Arr.Mono, ker_right f hZ, show f.ker = ⊥ from hf.1, Rectangle.bot_mul]
  · rw [Arr.Epi, im_right, show f.im = f.tgt.full from hf.2,
      Tensor.tgt_mul, Ob.tgt_id, Rectangle.full_mul]

lemma on_right {C : Sheet} [C.Tensor] {f : C.Arr} {X Y : C.Ob}
    (hf : f.On X Y) (Z : C.Ob) : (f * Z.id).On (X * Z) (Y * Z) :=
  ⟨by rw [Tensor.src_mul, hf.src, Ob.src_id], by rw [Tensor.tgt_mul, hf.tgt, Ob.tgt_id]⟩

lemma comp_right {C : Sheet} [C.Tensor] {g f : C.Arr}
    (h : f.tgt = g.src) (Z : C.Ob) :
    (g.comp f) * Z.id = (g * Z.id).comp (f * Z.id) := by
  have e := Tensor.comp_mul_comp (h := Z.id) (k := Z.id) h (by rw [Ob.tgt_id, Ob.src_id])
  rwa [Arr.comp_id (Ob.src_id Z)] at e

lemma zero_right {C : Sheet} [C.Tensor] (X Y Z : C.Ob) :
    X.zero Y * Z.id = (X * Z).zero (Y * Z) := by
  have h := on_right (show (X.zero Y).On X Y from ⟨rfl, rfl⟩) Z
  have p : (X.zero Y).Par (X.zero Y) := ⟨rfl, rfl⟩
  have e : X.zero Y + X.zero Y = X.zero Y := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Arr.add_apply p]
    exact zero_add _
  have he := Tensor.add_mul p Z.id
  rw [e] at he
  refine Arr.ext h.src h.tgt fun x => ?_
  have hx := congrArg (fun a : C.Arr => a.run x) he
  rw [Arr.add_apply (h.par h)] at hx
  exact (add_left_cancel ((add_zero _).trans hx)).symm

lemma neg_right {C : Sheet} [C.Tensor] (f : C.Arr) (Z : C.Ob) :
    (-f) * Z.id = -(f * Z.id) := by
  have hp : f.Par (-f) := ⟨rfl, rfl⟩
  have h1 := Tensor.add_mul hp Z.id
  have h0 : f + (-f) = f.src.zero f.tgt := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Arr.add_apply hp]
    exact add_neg_cancel _
  rw [h0, zero_right] at h1
  have hpar : (f * Z.id).Par ((-f) * Z.id) :=
    ⟨by rw [Tensor.src_mul, Tensor.src_mul]; rfl, by rw [Tensor.tgt_mul, Tensor.tgt_mul]; rfl⟩
  refine Arr.ext (by rw [Tensor.src_mul]; change f.src * Z.id.src = (f * Z.id).src; rw [Tensor.src_mul])
    (by rw [Tensor.tgt_mul]; change f.tgt * Z.id.tgt = (f * Z.id).tgt; rw [Tensor.tgt_mul]) fun x => ?_
  have hx := congrArg (fun a : C.Arr => a.run x) h1
  rw [Arr.add_apply hpar] at hx
  exact eq_neg_of_add_eq_zero_right hx.symm

lemma sub_right {C : Sheet} [C.Tensor] {f g : C.Arr} (hp : f.Par g) (Z : C.Ob) :
    (f - g) * Z.id = f * Z.id - g * Z.id := by
  change (f + -g) * Z.id = f * Z.id + -(g * Z.id)
  rw [Tensor.add_mul (f := f) (g := -g) ⟨hp.src, hp.tgt⟩ Z.id, neg_right]

lemma inf_mul_cut_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength]
    {X Y : C.Ob} {U V W : C.Cut} (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    (U ⊓ V) * W = U * W ⊓ V * W := by
  have hle : (U ⊓ V) * W ≤ U * W ⊓ V * W :=
    le_inf (cut_mul_mono_left inf_le_left) (cut_mul_mono_left inf_le_right)
  have hval := len_val (U * W) (V * W)
  rw [← Rectangle.sup_mul, ProductLength.len_mul (sup_le hu hv) hw,
    ProductLength.len_mul hu hw, ProductLength.len_mul hv hw] at hval
  have hval0 := congrArg (· * len W) (len_val U V)
  have hlen : len (U * W ⊓ V * W) = len ((U ⊓ V) * W) := by
    rw [ProductLength.len_mul (inf_le_left.trans hu) hw]
    linarith
  by_contra hne
  exact (strictMono_len (lt_of_le_of_ne hle hne)).ne hlen.symm

lemma comap_mul_id_ranked {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength]
    (f : C.Arr) (Y : C.Ob) {U : C.Cut} (hu : U ≤ f.tgt.full) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  have hle : f.comap U * Y.full ≤ (f * Y.id).comap (U * Y.full) := by
    have hle_src : f.comap U * Y.full ≤ (f * Y.id).src.full := by
      rw [Tensor.src_mul, Ob.src_id]
      exact cut_mul_le_full (f.comap_le_full U) le_rfl
    have hmap : (f * Y.id).map (f.comap U * Y.full) ≤ U * Y.full := by
      rw [Rectangle.map_mul (f.comap_le_full U) (by rw [Ob.src_id]),
        Ob.map_id, inf_idem, f.map_comap U]
      exact cut_mul_mono_left inf_le_right
    intro x hx
    exact ⟨hle_src hx, hmap ⟨x, hx, rfl⟩⟩
  have h1 := congrArg (· * len Y.full) (f.len_map_add (f.comap_le_full U))
  rw [f.map_comap U, inf_eq_right.mpr (f.ker_le_comap U)] at h1
  have h2 := (f * Y.id).len_map_add ((f * Y.id).comap_le_full (U * Y.full))
  rw [(f * Y.id).map_comap (U * Y.full),
    inf_eq_right.mpr ((f * Y.id).ker_le_comap (U * Y.full)),
    im_right, ker_right f (Biexact.flat Y),
    ← inf_mul_cut_ranked f.im_le_full hu le_rfl,
    ProductLength.len_mul (inf_le_right.trans hu) le_rfl,
    ProductLength.len_mul f.ker_le_full le_rfl] at h2
  have hlen : len ((f * Y.id).comap (U * Y.full)) = len (f.comap U * Y.full) := by
    rw [ProductLength.len_mul (f.comap_le_full U) le_rfl]
    linarith
  by_contra hne
  exact (strictMono_len (lt_of_le_of_ne hle (Ne.symm hne))).ne hlen.symm

/-! ### Map helpers (Total + PP + Strict) -/

lemma map_cut_mono {C D : Sheet} (F : C.Map D) [F.PP] {U V : C.Cut} (h : U ≤ V) :
    F.cut U ≤ F.cut V := by
  have h1 := Sheet.Map.PP.sup (F := F) U V
  rw [sup_eq_right.mpr h] at h1
  exact sup_eq_right.mp h1.symm

lemma map_cut_bot {C D : Sheet} (F : C.Map D) [F.PP] : F.cut ⊥ = ⊥ :=
  Sheet.Map.PP.bot

lemma map_cut_full {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (X : C.Ob) :
    F.cut X.full = (F.ob X).full :=
  Sheet.Map.PP.full X (all _)

lemma map_cut_inf {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {X : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  Sheet.Map.PP.inf U V (all X) hu hv

lemma map_cut_map {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    (f : C.Arr) {U : C.Cut} (hu : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  Sheet.Map.PP.map f U (all _) (all _) hu

lemma map_cut_comap {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    (f : C.Arr) {U : C.Cut} (hu : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  Sheet.Map.PP.comap f U (all _) (all _) hu

lemma map_cut_ker {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) :
    F.cut f.ker = (F.arr f).ker := by
  rw [Arr.ker, Arr.ker, map_cut_comap F f bot_le, map_cut_bot]

lemma map_cut_im {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) :
    F.cut f.im = (F.arr f).im := by
  rw [Arr.im, Arr.im, map_cut_map F f le_rfl, map_cut_full, F.src_arr]

lemma map_arr_id {C D : Sheet} (F : C.Map D) [F.Total] (X : C.Ob) :
    F.arr X.id = (F.ob X).id :=
  F.arr_id' X (all _)

lemma map_arr_comp {C D : Sheet} (F : C.Map D) [F.Total] (g f : C.Arr)
    (h : f.tgt = g.src) :
    F.arr (g.comp f) = (F.arr g).comp (F.arr f) :=
  F.arr_comp' g f h (all _) (all _) (all _)

lemma map_arr_add {C D : Sheet} (F : C.Map D) [F.Total] {f g : C.Arr}
    (hp : f.Par g) :
    F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add' f g hp (all _) (all _)

lemma map_arr_zero {C D : Sheet} (F : C.Map D) [F.Total] (X Y : C.Ob) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  have hp : (X.zero Y).Par (X.zero Y) := ⟨rfl, rfl⟩
  have h1 := map_arr_add F hp
  have h0 : X.zero Y + X.zero Y = X.zero Y := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Arr.add_apply hp]
    exact zero_add _
  rw [h0] at h1
  have hpar : (F.arr (X.zero Y)).Par (F.arr (X.zero Y)) := ⟨rfl, rfl⟩
  refine Arr.ext (F.src_arr _) (F.tgt_arr _) fun x => ?_
  have hx := congrArg (fun a : D.Arr => a.run x) h1
  rw [Arr.add_apply hpar] at hx
  exact (add_left_cancel ((add_zero _).trans hx)).symm

lemma map_arr_neg {C D : Sheet} (F : C.Map D) [F.Total] (f : C.Arr) :
    F.arr (-f) = -F.arr f := by
  have hp : f.Par (-f) := ⟨rfl, rfl⟩
  have h1 := map_arr_add F hp
  have h0 : f + (-f) = f.src.zero f.tgt := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Arr.add_apply hp]
    exact add_neg_cancel _
  rw [h0, map_arr_zero] at h1
  have hpar : (F.arr f).Par (F.arr (-f)) :=
    ⟨by rw [F.src_arr, F.src_arr]; rfl, by rw [F.tgt_arr, F.tgt_arr]; rfl⟩
  refine Arr.ext (by change (F.arr (-f)).src = (F.arr f).src; rw [F.src_arr, F.src_arr]; rfl)
    (by change (F.arr (-f)).tgt = (F.arr f).tgt; rw [F.tgt_arr, F.tgt_arr]; rfl) fun x => ?_
  have hx := congrArg (fun a : D.Arr => a.run x) h1
  rw [Arr.add_apply hpar] at hx
  exact eq_neg_of_add_eq_zero_right hx.symm

lemma map_arr_sub {C D : Sheet} (F : C.Map D) [F.Total] {f g : C.Arr}
    (hp : f.Par g) :
    F.arr (f - g) = F.arr f - F.arr g := by
  change F.arr (f + -g) = F.arr f + -(F.arr g)
  rw [map_arr_add F (f := f) (g := -g) ⟨hp.src, hp.tgt⟩, map_arr_neg]

lemma map_iso {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] {f : C.Arr}
    (hf : f.Iso) : (F.arr f).Iso := by
  refine ⟨?_, ?_⟩
  · rw [Arr.Mono, ← map_cut_ker F f, show f.ker = ⊥ from hf.1, map_cut_bot]
  · rw [Arr.Epi, ← map_cut_im F f, show f.im = f.tgt.full from hf.2, map_cut_full, F.tgt_arr]

lemma map_ob_plus {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.ob (X.plus Y) = (F.ob X).plus (F.ob Y) := by
  have h := Sheet.Map.StrictAdd.fst (F := F) X Y (all _) (all _)
  have hs := congrArg Arr.src h
  rw [F.src_arr] at hs
  exact hs

lemma map_ob_one {C D : Sheet} [C.Tensor] [D.Tensor]
    (F : C.Map D) [F.Total] [F.Sym] [F.StrictMul] :
    F.ob 1 = 1 := by
  have hu : F.unit.On (F.ob 1) 1 := F.splits.unit_on
  rw [Sheet.Map.StrictMul.unit_one (F := F)] at hu
  have h1 := congrArg Arr.src (one_mul (1 : D.Ob).id)
  rw [Tensor.src_mul, Ob.src_id, mul_one] at h1
  exact hu.src.symm.trans h1

lemma map_ob_mul {C D : Sheet} [C.Tensor] [D.Tensor]
    (F : C.Map D) [F.Total] [F.Sym] [F.StrictMul] (X Y : C.Ob) :
    F.ob (X * Y) = F.ob X * F.ob Y := by
  have hs : (F.split X Y).On (F.ob (X * Y)) (F.ob X * F.ob Y) := F.splits.split_on X Y
  rw [Sheet.Map.StrictMul.split_id (F := F) X Y (all _) (all _)] at hs
  exact hs.src.symm

lemma map_arr_mul {C D : Sheet} [C.Tensor] [D.Tensor]
    (F : C.Map D) [F.Total] [F.Sym] [F.StrictMul] (f g : C.Arr) :
    F.arr (f * g) = F.arr f * F.arr g := by
  have hn := Sheet.Map.Sym.natural (F := F) f g (all _) (all _) (all _) (all _)
  change ((F.arr f * F.arr g).comp (F.split f.src g.src)) =
    (F.split f.tgt g.tgt).comp (F.arr (f * g)) at hn
  rw [Sheet.Map.StrictMul.split_id (F := F) f.src g.src (all _) (all _),
    Sheet.Map.StrictMul.split_id (F := F) f.tgt g.tgt (all _) (all _),
    Arr.comp_id (by rw [Tensor.src_mul, F.src_arr, F.src_arr]),
    Arr.id_comp (by rw [F.tgt_arr, Tensor.tgt_mul, map_ob_mul])] at hn
  exact hn.symm

lemma map_cut_mul {C D : Sheet} [C.Ab] [C.Tensor] [C.Rectangle]
    [D.Ab] [D.Tensor] [D.Rectangle]
    (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.StrictMul]
    {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    F.cut (U * V) = F.cut U * F.cut V := by
  have h1 := map_cut_im F (X.incl U * Y.incl V)
  rw [map_arr_mul] at h1
  have him : ∀ {E : Sheet} [E.Tensor] [E.Rectangle] (a b : E.Arr), (a * b).im = a.im * b.im :=
    fun a b => by
      unfold Arr.im
      rw [Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]
  rw [him, him, Ob.im_incl hu, Ob.im_incl hv, ← map_cut_im F (X.incl U),
    ← map_cut_im F (Y.incl V), Ob.im_incl hu, Ob.im_incl hv] at h1
  exact h1

lemma map_arr_inl {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  have hf := Sheet.Map.StrictAdd.fst (F := F) X Y (all _) (all _)
  have hs := Sheet.Map.StrictAdd.snd (F := F) X Y (all _) (all _)
  have h1 : ((F.ob X).fst (F.ob Y)).comp (F.arr (X.inl Y)) = (F.ob X).id := by
    rw [← hf, ← map_arr_comp F (X.fst Y) (X.inl Y) rfl, Ob.fst_inl, map_arr_id]
  have h2 : ((F.ob X).snd (F.ob Y)).comp (F.arr (X.inl Y)) = (F.ob X).zero (F.ob Y) := by
    rw [← hs, ← map_arr_comp F (X.snd Y) (X.inl Y) rfl, Ob.snd_inl, map_arr_zero]
  refine Arr.ext (F.src_arr _) ((F.tgt_arr _).trans (map_ob_plus F X Y)) fun x => ?_
  have hsrc : F.arr (X.inl Y) x ∈ ((F.ob X).plus (F.ob Y)).full := by
    rw [← map_ob_plus F X Y]
    change (F.arr (X.inl Y)).run x ∈ (F.ob (X.inl Y).tgt).full
    rw [← F.tgt_arr]
    exact (F.arr (X.inl Y)).apply_mem x
  have hz := Ob.zip_fst_snd (X := F.ob X) (Y := F.ob Y) (F.arr (X.inl Y) x)
  change (F.ob X).zip (F.ob Y) _ _ = D.pr ((F.ob X).plus (F.ob Y)) (F.arr (X.inl Y) x) at hz
  rw [D.pr_self _ hsrc] at hz
  rw [← hz]
  have hx1 : (F.ob X).fst (F.ob Y) (F.arr (X.inl Y) x) = (F.ob X).id x :=
    congrArg (fun a : D.Arr => a.run x) h1
  have hx2 : (F.ob X).snd (F.ob Y) (F.arr (X.inl Y) x) = 0 :=
    congrArg (fun a : D.Arr => a.run x) h2
  rw [hx1, hx2, Ob.zip_zero_right, ← Arr.comp_apply, Arr.comp_id (Ob.src_inl _ _)]

lemma map_arr_inr {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  have hf := Sheet.Map.StrictAdd.fst (F := F) X Y (all _) (all _)
  have hs := Sheet.Map.StrictAdd.snd (F := F) X Y (all _) (all _)
  have h1 : ((F.ob X).fst (F.ob Y)).comp (F.arr (X.inr Y)) = (F.ob Y).zero (F.ob X) := by
    rw [← hf, ← map_arr_comp F (X.fst Y) (X.inr Y) rfl, Ob.fst_inr, map_arr_zero]
  have h2 : ((F.ob X).snd (F.ob Y)).comp (F.arr (X.inr Y)) = (F.ob Y).id := by
    rw [← hs, ← map_arr_comp F (X.snd Y) (X.inr Y) rfl, Ob.snd_inr, map_arr_id]
  refine Arr.ext (F.src_arr _) ((F.tgt_arr _).trans (map_ob_plus F X Y)) fun x => ?_
  have hsrc : F.arr (X.inr Y) x ∈ ((F.ob X).plus (F.ob Y)).full := by
    rw [← map_ob_plus F X Y]
    change (F.arr (X.inr Y)).run x ∈ (F.ob (X.inr Y).tgt).full
    rw [← F.tgt_arr]
    exact (F.arr (X.inr Y)).apply_mem x
  have hz := Ob.zip_fst_snd (X := F.ob X) (Y := F.ob Y) (F.arr (X.inr Y) x)
  change (F.ob X).zip (F.ob Y) _ _ = D.pr ((F.ob X).plus (F.ob Y)) (F.arr (X.inr Y) x) at hz
  rw [D.pr_self _ hsrc] at hz
  rw [← hz]
  have hx1 : (F.ob X).fst (F.ob Y) (F.arr (X.inr Y) x) = 0 :=
    congrArg (fun a : D.Arr => a.run x) h1
  have hx2 : (F.ob X).snd (F.ob Y) (F.arr (X.inr Y) x) = (F.ob Y).id x :=
    congrArg (fun a : D.Arr => a.run x) h2
  rw [hx1, hx2, Ob.zip_zero_left, ← Arr.comp_apply, Arr.comp_id (Ob.src_inr _ _)]

lemma map_arr_pair {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd]
    {f g : C.Arr} (h : f.src = g.src) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  unfold Arr.pair
  have hp : ((f.tgt.inl g.tgt).comp f).Par ((f.tgt.inr g.tgt).comp g) :=
    ⟨by rw [Arr.src_comp, Arr.src_comp, h], by rw [Arr.tgt_comp, Arr.tgt_comp]; rfl⟩
  rw [map_arr_add F hp, map_arr_comp F _ _ rfl, map_arr_comp F _ _ rfl,
    map_arr_inl, map_arr_inr, F.tgt_arr, F.tgt_arr]

lemma map_cut_graph {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] [F.StrictAdd]
    (f : C.Arr) :
    F.cut f.graph = (F.arr f).graph := by
  unfold Arr.graph
  rw [map_cut_im F, map_arr_pair F (Ob.src_id _), map_arr_id, F.src_arr]

lemma map_len_cut {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
    {A : W.G.Ob} {X : W.G.Cut} (hX : X ≤ A.full) :
    len (F.g.cut X) = len X := by
  have hsub := F.rk (A.sub X)
  have h1 : len (F.g.cut X) = (F.g.ob (A.sub X)).rk := by
    have hm : (F.g.arr (A.incl X)).ker = ⊥ := by
      rw [← map_cut_ker F.g, (A.mono_incl X).ker, map_cut_bot]
    have hadd := (F.g.arr (A.incl X)).len_map_add le_rfl
    rw [show (F.g.arr (A.incl X)).map _ = (F.g.arr (A.incl X)).im from rfl,
      ← map_cut_im F.g, Ob.im_incl hX,
      inf_eq_right.mpr (Arr.ker_le_full _), hm, Cut.len_bot, add_zero,
      F.g.src_arr] at hadd
    exact hadd
  have h2 : len X = (A.sub X).rk := by
    have hadd := (A.incl X).len_map_add le_rfl
    rw [show (A.incl X).map _ = (A.incl X).im from rfl, Ob.im_incl hX,
      inf_eq_right.mpr (Arr.ker_le_full _), (A.mono_incl X).ker, Cut.len_bot, add_zero] at hadd
    exact hadd
  rw [h1, hsub, ← h2]

end BasicSheet

/-! ## Section 2: Infimum preservation on Sheet.Cut -/

section InfPres

lemma finset_inf_le_ciInf_len {C : Sheet} [C.Length] [C.Complete]
    {ι : Type*} [Nonempty ι] {A : C.Ob} (U : ι → C.Cut) (hU : ∀ i, U i ≤ A.full) :
    ∀ ε > 0, ∃ (s : Finset ι) (hs : s.Nonempty),
      len (s.inf' hs U) < len (⨅ i, U i) + ε := by
  classical
  have hbdd : BddBelow (range U) := ⟨⊥, by rintro _ ⟨i, rfl⟩; exact bot_le⟩
  let S : Set ℝ := {r | ∃ (s : Finset ι) (hs : s.Nonempty), r = len (s.inf' hs U)}
  have hSne : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨len (U i₀), {i₀}, Finset.singleton_nonempty i₀, by simp⟩
  have hSbd : BddBelow S := ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact Cut.len_nonneg _⟩
  let M : ℝ := sInf S
  have hM_le : ∀ (s : Finset ι) (hs : s.Nonempty), M ≤ len (s.inf' hs U) :=
    fun s hs => csInf_le hSbd ⟨s, hs, rfl⟩
  have hchoose : ∀ n : ℕ, ∃ (s : Finset ι) (hs : s.Nonempty),
      len (s.inf' hs U) < M + 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨r, ⟨s, hs, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSne (by linarith : M < M + 1 / (n + 1 : ℝ))
    exact ⟨s, hs, hr⟩
  choose t ht hlt using hchoose
  let s : ℕ → Finset ι := fun n => (Finset.range (n + 1)).biUnion t
  have hs_ne : ∀ n, (s n).Nonempty := fun n => by
    obtain ⟨i, hi⟩ := ht n
    exact ⟨i, Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hi⟩⟩
  have hs_mono : Monotone s := by
    intro m n hmn i hi
    rcases Finset.mem_biUnion.mp hi with ⟨k, hk, hki⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hmn 1)), hki⟩
  let x : ℕ → C.Cut := fun n => (s n).inf' (hs_ne n) U
  have hx_le_A : ∀ n, x n ≤ A.full := fun n => by
    obtain ⟨i, hi⟩ := hs_ne n
    exact (Finset.inf'_le U hi).trans (hU i)
  have hx_anti : Antitone x := fun m n hmn =>
    Finset.le_inf' (hs_ne m) _ fun i hi => Finset.inf'_le U (hs_mono hmn hi)
  have hx_len_ge : ∀ n, M ≤ len (x n) := fun n => hM_le (s n) (hs_ne n)
  have hx_len_le : ∀ n, len (x n) ≤ M + 1 / (n + 1 : ℝ) := fun n => by
    have hle : x n ≤ (t n).inf' (ht n) U :=
      Finset.le_inf' (ht n) _ fun i hi =>
        Finset.inf'_le U (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hi⟩)
    exact (len_mono hle).trans (hlt n).le
  have hlen_tendsto : Tendsto (fun n => len (x n)) atTop (𝓝 M) := by
    have hupper : Tendsto (fun n : ℕ => M + 1 / (n + 1 : ℝ)) atTop (𝓝 M) := by
      have h1 := (tendsto_const_nhds (x := M)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hx_len_ge hx_len_le
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlen_tendsto) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist_le : ∀ a b, a ≤ b → dist (x a) (x b) = len (x a) - len (x b) := fun a b hab => by
      rw [Cut.dist_eq]
      exact d1_of_ge (hx_anti hab)
    have hba : |len (x m) - len (x n)| < ε := by
      have hm' := hN m hm
      have hn' := hN n hn
      rw [Real.dist_eq] at hm' hn'
      calc |len (x m) - len (x n)|
          = |(len (x m) - M) - (len (x n) - M)| := by ring_nf
        _ ≤ |len (x m) - M| + |len (x n) - M| := abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add hm' hn'
        _ = ε := add_halves ε
    rcases le_total m n with hmn | hnm
    · rw [hdist_le m n hmn]
      exact (le_abs_self _).trans_lt hba
    · rw [dist_comm, hdist_le n m hnm]
      rw [abs_sub_comm] at hba
      exact (le_abs_self _).trans_lt hba
  obtain ⟨L, hLA, hLx⟩ := Cut.isComplete_Iic A.full _ hcauchy (by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun n => hx_le_A n)
  have hlen_L : len L = M :=
    tendsto_nhds_unique (continuous_len.continuousAt.tendsto.comp hLx) hlen_tendsto
  have hL_le : ∀ i, L ≤ U i := by
    intro i
    have hinf_ge : ∀ n, M ≤ len (x n ⊓ U i) := fun n => by
      have hne : (insert i (s n)).Nonempty := Finset.insert_nonempty i (s n)
      have heq : (insert i (s n)).inf' hne U = U i ⊓ x n := Finset.inf'_insert (hs_ne n) U
      rw [inf_comm, ← heq]
      exact hM_le (insert i (s n)) hne
    have hinf_le : ∀ n, len (x n ⊓ U i) ≤ len (x n) := fun n => len_mono inf_le_left
    have hinf_tendsto : Tendsto (fun n => len (x n ⊓ U i)) atTop (𝓝 M) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlen_tendsto hinf_ge hinf_le
    have hinf_lim : Tendsto (fun n => x n ⊓ U i) atTop (𝓝 (L ⊓ U i)) := by
      have hlip : Continuous (fun y : C.Cut => y ⊓ U i) :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun y z => by
          rw [NNReal.coe_one, one_mul, Cut.dist_eq, Cut.dist_eq]
          exact d1_inf_right_le y z (U i)).continuous
      exact hlip.continuousAt.tendsto.comp hLx
    have heq_len : len (L ⊓ U i) = len L := by
      rw [hlen_L]
      exact tendsto_nhds_unique (continuous_len.continuousAt.tendsto.comp hinf_lim) hinf_tendsto
    have hinf_eq : L ⊓ U i = L := by
      by_contra hne
      have hlt' : L ⊓ U i < L := lt_of_le_of_ne inf_le_left hne
      exact (strictMono_len hlt').ne heq_len
    exact inf_eq_left.mp hinf_eq
  have hL_le_iInf : L ≤ ⨅ i, U i := le_ciInf hL_le
  have hM_le_iInf : M ≤ len (⨅ i, U i) := by
    rw [← hlen_L]
    exact len_mono hL_le_iInf
  intro ε hε
  obtain ⟨r, ⟨s₀, hs₀, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSne (by linarith : M < M + ε)
  exact ⟨s₀, hs₀, hr.trans_le (by linarith)⟩

lemma map_iInf_cut {C D : Sheet} [C.Length] [C.Complete]
    [D.Length] [D.Complete]
    {A : C.Ob} (φ : C.Cut → D.Cut) (c : ℝ) (hc : 0 ≤ c)
    (hmono : ∀ ⦃X Y⦄, X ≤ A.full → Y ≤ A.full → X ≤ Y → φ X ≤ φ Y)
    (hinf : ∀ ⦃X Y⦄, X ≤ A.full → Y ≤ A.full → φ (X ⊓ Y) = φ X ⊓ φ Y)
    (hlen : ∀ ⦃X⦄, X ≤ A.full → len (φ X) = len X * c)
    {ι : Type*} [Nonempty ι] (U : ι → C.Cut) (hU : ∀ i, U i ≤ A.full) :
    φ (⨅ i, U i) = ⨅ i, φ (U i) := by
  classical
  have hbddU : BddBelow (range U) := ⟨⊥, by rintro _ ⟨i, rfl⟩; exact bot_le⟩
  have hbddφ : BddBelow (range (fun i => φ (U i))) := ⟨⊥, by rintro _ ⟨i, rfl⟩; exact bot_le⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hiInf_le : (⨅ i, U i) ≤ A.full := (ciInf_le hbddU i₀).trans (hU i₀)
  have hle : φ (⨅ i, U i) ≤ ⨅ i, φ (U i) :=
    le_ciInf fun i => hmono hiInf_le (hU i) (ciInf_le hbddU i)
  have hφ_fin : ∀ (s : Finset ι) (hs : s.Nonempty),
      φ (s.inf' hs U) = s.inf' hs (fun i => φ (U i)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a s ha hs ih =>
      rw [Finset.inf'_cons hs, Finset.inf'_cons hs]
      have hs_le : s.inf' hs U ≤ A.full := by
        obtain ⟨j, hj⟩ := hs
        exact (Finset.inf'_le U hj).trans (hU j)
      rw [hinf (hU a) hs_le, ih]
  have hlen_le : len (⨅ i, φ (U i)) ≤ len (φ (⨅ i, U i)) := by
    rw [hlen hiInf_le]
    by_cases hc0 : c = 0
    · subst hc0
      simp only [mul_zero]
      have h1 := len_mono (ciInf_le hbddφ i₀)
      rw [hlen (hU i₀), mul_zero] at h1
      exact h1
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨s, hs, hlt⟩ := finset_inf_le_ciInf_len U hU (ε / c) (div_pos hε hcpos)
      have h1 : (⨅ i, φ (U i)) ≤ s.inf' hs (fun i => φ (U i)) :=
        Finset.le_inf' hs _ fun i _ => ciInf_le hbddφ i
      rw [← hφ_fin s hs] at h1
      have hs_le : s.inf' hs U ≤ A.full := by
        obtain ⟨j, hj⟩ := hs
        exact (Finset.inf'_le U hj).trans (hU j)
      calc len (⨅ i, φ (U i))
          ≤ len (φ (s.inf' hs U)) := len_mono h1
        _ = len (s.inf' hs U) * c := hlen hs_le
        _ ≤ (len (⨅ i, U i) + ε / c) * c := mul_le_mul_of_nonneg_right hlt.le hc
        _ = len (⨅ i, U i) * c + ε := by field_simp [hcpos.ne']
  by_contra hne
  have hlt' : φ (⨅ i, U i) < ⨅ i, φ (U i) := lt_of_le_of_ne hle hne
  exact not_lt_of_ge hlen_le (strictMono_len hlt')

lemma cut_iInf_push {W V : Coh} [W.Here] [V.Here] (f : Coh.Strong W V)
    {A : W.G.Ob} {ι : Type*} [Nonempty ι] (U : ι → W.G.Cut) (hU : ∀ i, U i ≤ A.full) :
    f.g.cut (⨅ i, U i) = ⨅ i, f.g.cut (U i) :=
  map_iInf_cut (A := A) f.g.cut 1 zero_le_one
    (fun _ _ _ _ h => map_cut_mono f.g h)
    (fun _ _ hX hY => map_cut_inf f.g hX hY)
    (fun _ hX => by rw [mul_one]; exact map_len_cut f.toMap hX)
    U hU

lemma mul_iInf_right {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle]
    [C.Length] [C.ProductLength] [C.Complete]
    {A B : C.Ob} {ι : Type*} [Nonempty ι] (U : ι → C.Cut) (hU : ∀ i, U i ≤ A.full) :
    (⨅ i, U i) * B.full = ⨅ i, (U i * B.full) :=
  map_iInf_cut (A := A) (fun X => X * B.full) (len B.full) (Cut.len_nonneg _)
    (fun _ _ _ _ h => cut_mul_mono_left h)
    (fun _ _ hX hY => inf_mul_cut_ranked hX hY le_rfl)
    (fun _ hX => ProductLength.len_mul hX le_rfl)
    U hU

lemma box_nonempty : Nonempty Box :=
  ⟨⟨⟨0, 0.5, by norm_num, by norm_num⟩, 0, le_rfl⟩⟩

end InfPres

/-! ## Section 3: Coh saturation, Reg, deg, Strong, and Right-Neutral -/

section CohProps

lemma bundle_of_epi_ker {W : Coh} {A : W.C.Ob} {U : W.C.Cut} (hU : U ≤ A.full)
    {f : W.C.Arr} (hsrc : f.src = A) (hker : f.ker = U) (hB : W.Bundle f.tgt) :
    W.Bundle (A.quot U) := by
  let p := A.proj U
  rw [W.bundle_iff]
  intro V hV hηV
  let U' := p.comap V
  have hU'le : U' ≤ A.full := by
    have := p.comap_le_full V
    rwa [Ob.src_proj] at this
  have hmapU' : p.map U' = V := by
    rw [p.map_comap V, (Ob.epi_proj A U).im, Ob.tgt_proj, inf_eq_right.mpr hV]
  have hηU' : (W.η.arr f).map (W.η.cut U') = ⊥ := by
    have h1 : (W.η.arr p).map (W.η.cut U') = ⊥ := by
      rw [← map_cut_map W.η p (by rw [Ob.src_proj]; exact hU'le), hmapU', hηV]
    have hle_src : W.η.cut U' ≤ (W.η.arr p).src.full := by
      rw [W.η.src_arr, Ob.src_proj, ← map_cut_full W.η]
      exact map_cut_mono W.η hU'le
    have hle_ker : W.η.cut U' ≤ (W.η.arr f).ker := by
      rw [← map_cut_ker W.η f, hker, ← Ob.ker_proj hU, map_cut_ker W.η p]
      exact (Arr.map_eq_bot_iff hle_src).mp h1
    exact le_bot_iff.mp (((W.η.arr f).map_mono hle_ker).trans (by rw [Arr.map_ker]))
  have hfmap : f.map U' = ⊥ := by
    apply (W.bundle_iff _).mp hB (f.map_le_full U')
    rw [map_cut_map W.η f (by rw [hsrc]; exact hU'le), hηU']
  have hU'ker : U' ≤ p.ker := by
    rw [Ob.ker_proj hU, ← hker]
    exact (Arr.map_eq_bot_iff (by rw [hsrc]; exact hU'le)).mp hfmap
  rw [← hmapU']
  exact le_bot_iff.mp ((p.map_mono hU'ker).trans (by rw [Arr.map_ker]))

lemma sat_spec {W : Coh} {A : W.C.Ob} {X : W.G.Cut} (h : W.Reg A X) :
    W.Saturated A (W.sat A X) ∧ W.η.cut (W.sat A X) = X := by
  have hex : ∃ U, W.Saturated A U ∧ W.η.cut U = X := by
    obtain ⟨U, hU, hηU⟩ := h.lift
    obtain ⟨T, hT, hηT, hB⟩ := W.exists_torsion (A.quot U)
    let p := A.proj U
    let U' := p.comap T
    have hU'le : U' ≤ A.full := by
      have := p.comap_le_full T
      rwa [Ob.src_proj] at this
    have hmapU' : p.map U' = T := by
      rw [p.map_comap T, (Ob.epi_proj A U).im, Ob.tgt_proj, inf_eq_right.mpr hT]
    have hηU' : W.η.cut U' = X := by
      have hmapη : (W.η.arr p).map (W.η.cut U') = ⊥ := by
        rw [← map_cut_map W.η p (by rw [Ob.src_proj]; exact hU'le), hmapU', hηT]
      have hkerη : (W.η.arr p).ker = X := by
        rw [← map_cut_ker W.η p, Ob.ker_proj hU, hηU]
      have hU'ge : U ≤ U' := by
        rw [← Ob.ker_proj hU]
        exact p.ker_le_comap T
      apply le_antisymm
      · have hle_src : W.η.cut U' ≤ (W.η.arr p).src.full := by
          rw [W.η.src_arr, Ob.src_proj, ← map_cut_full W.η]
          exact map_cut_mono W.η hU'le
        rw [← hkerη]
        exact (Arr.map_eq_bot_iff hle_src).mp hmapη
      · rw [← hηU]
        exact map_cut_mono W.η hU'ge
    let q := (A.quot U).proj T
    let qp := q.comp p
    have hqp_ker : qp.ker = U' := by
      rw [Arr.ker, Arr.comap_comp (mid := (Ob.tgt_proj A U).trans (Ob.src_proj (A.quot U) T).symm),
        ← Arr.ker, Ob.ker_proj hT]
    have hB' : W.Bundle (A.quot U') :=
      bundle_of_epi_ker hU'le (f := qp) (by rw [Arr.src_comp, Ob.src_proj]) hqp_ker
        (by rw [Arr.tgt_comp, Ob.tgt_proj]; exact hB)
    exact ⟨U', ⟨hU'le, hB'⟩, hηU'⟩
  exact Classical.epsilon_spec hex

lemma below_sat {W : Coh} {A : W.C.Ob} {X : W.G.Cut} {U : W.C.Cut}
    (r : W.Reg A X) (hu : U ≤ A.full) (he : W.η.cut U ≤ X) :
    U ≤ W.sat A X := by
  obtain ⟨b, eb⟩ := sat_spec r
  let q := A.proj (W.sat A X)
  have hk : q.ker = W.sat A X := Ob.ker_proj b.le
  have hz : U ≤ q.src.full := by rw [Ob.src_proj]; exact hu
  have ht : W.Bundle q.tgt := by rw [Ob.tgt_proj]; exact b.bundle
  rw [← hk, ← Arr.map_eq_bot_iff hz]
  apply (W.bundle_iff _).mp ht (q.map_le_full _)
  rw [map_cut_map W.η q hz]
  apply bot_unique
  apply ((W.η.arr q).map_mono (he.trans (show X ≤ W.η.cut q.ker by rw [hk, eb]))).trans
  rw [← map_cut_map W.η q q.ker_le_full, Arr.map_ker, map_cut_bot]

lemma sat_eq_of_saturated {W : Coh} {A : W.C.Ob} {X : W.G.Cut} {U : W.C.Cut}
    (r : W.Reg A X) (hs : W.Saturated A U) (he : W.η.cut U = X) :
    W.sat A X = U := by
  obtain ⟨b, eb⟩ := sat_spec r
  refine le_antisymm ?_ (below_sat r hs.le he.le)
  let q := A.proj U
  have hk : q.ker = U := Ob.ker_proj hs.le
  have hz : W.sat A X ≤ q.src.full := by rw [Ob.src_proj]; exact b.le
  rw [← hk, ← Arr.map_eq_bot_iff hz]
  apply (W.bundle_iff _).mp (by rw [Ob.tgt_proj]; exact hs.bundle) (q.map_le_full _)
  rw [map_cut_map W.η q hz, eb, ← he, ← hk, ← map_cut_map W.η q q.ker_le_full,
    Arr.map_ker, map_cut_bot]

lemma reg_bot {W : Coh} {A : W.C.Ob} (hA : W.Bundle A) : W.Reg A ⊥ :=
  ⟨⟨hA, bot_le⟩, ⊥, bot_le, map_cut_bot W.η⟩

lemma reg_full {W : Coh} {A : W.C.Ob} (hA : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  ⟨⟨hA, le_rfl⟩, A.full, le_rfl, map_cut_full W.η A⟩

lemma deg_bot {W : Coh} {A : W.C.Ob} (hA : W.Bundle A) : W.deg A ⊥ = 0 := by
  obtain ⟨b, eb⟩ := sat_spec (reg_bot hA)
  unfold Coh.deg
  rw [(W.bundle_iff _).mp hA b.le eb]
  exact W.charge.zero

lemma deg_full {W : Coh} {A : W.C.Ob} (hA : W.Bundle A) :
    W.deg A (W.η.ob A).full = W.d A := by
  have hs : W.Saturated A A.full := ⟨le_rfl, by
    rw [W.bundle_iff]
    intro U hU _
    have h0 : (A.quot A.full).full = ⊥ := by
      have him := (Ob.epi_proj A A.full).im
      rw [Ob.tgt_proj] at him
      rw [← him, Arr.im, Ob.src_proj, Ob.map_proj_self]
    exact le_bot_iff.mp (hU.trans h0.le)⟩
  unfold Coh.deg Coh.d
  rw [sat_eq_of_saturated (reg_full hA) hs (map_cut_full W.η A)]

lemma ob_mul_eta {W : Coh} [W.Strict] (A B : W.C.Ob) :
    W.η.ob (A * B) = W.η.ob A * W.η.ob B :=
  map_ob_mul W.η A B

lemma rank_mul {W : Coh} [W.Strict] (A B : W.C.Ob) :
    W.r (A * B) = W.r A * W.r B := by
  unfold Coh.r
  rw [ob_mul_eta, ← Ob.len_full, Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl,
    Ob.len_full, Ob.len_full]

lemma eta_right {W : Coh} [W.Strict] (f : W.C.Arr) (Z : W.C.Ob) :
    W.η.arr (f * Z.id) = W.η.arr f * (W.η.ob Z).id := by
  rw [map_arr_mul W.η, map_arr_id W.η]

lemma d_of_iso {W : Coh} {f : W.C.Arr} (hf : f.Iso) :
    W.d f.src = W.d f.tgt := by
  have h := W.charge.map f le_rfl
  rw [show f.map f.src.full = f.im from rfl, hf.2.im,
    show f.src.full ⊓ f.ker = f.ker from inf_eq_right.mpr f.ker_le_full,
    hf.1.ker, W.charge.zero, add_zero] at h
  exact h.symm

lemma bundle_of_iso {W : Coh} {f : W.C.Arr} (hf : f.Iso) (hb : W.Bundle f.tgt) :
    W.Bundle f.src := by
  rw [W.bundle_iff]
  intro U hU hηU
  have hmap : f.map U = ⊥ := by
    apply (W.bundle_iff _).mp hb (f.map_le_full U)
    rw [map_cut_map W.η f hU, hηU, Arr.map_bot]
  exact le_bot_iff.mp (((Arr.map_eq_bot_iff hU).mp hmap).trans hf.1.ker.le)

lemma d_right_neutral {W : Coh} [W.Strict] {A : W.C.Ob} (ha : W.Neutral A) (X : W.C.Ob) :
    W.d (X * A) = W.d X * W.r A := by
  have hon : (X.swap A).On (X * A) (A * X) := Tensor.braid_on X A
  have hswap : (X.swap A).Iso := by
    have h1 : (A.swap X).comp (X.swap A) = (X.swap A).src.id := by
      rw [hon.src]; exact Tensor.braid_braid A X
    have h2 : (X.swap A).comp (A.swap X) = (X.swap A).tgt.id := by
      rw [hon.tgt]; exact Tensor.braid_braid X A
    exact ⟨Arr.mono_of_left_inv h1, Arr.epi_of_right_inv h2⟩
  have hds := d_of_iso hswap
  rw [hon.src, hon.tgt] at hds
  rw [hds, W.d_mul ha.bundle X, ha.eq, zero_mul, add_zero, mul_comm]

lemma map_eta_cut {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) (U : W.C.Cut)
    {A : W.C.Ob} (hu : U ≤ A.full) :
    V.η.cut (F.c.cut U) = F.g.cut (W.η.cut U) := by
  rw [← Ob.im_incl hu, map_cut_im F.c, map_cut_im V.η, F.eta_arr,
    map_cut_im W.η, map_cut_im F.g]

lemma map_reg {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) {A : W.C.Ob} {X : W.G.Cut}
    (h : W.Reg A X) : V.Reg (F.c.ob A) (F.g.cut X) := by
  obtain ⟨U, hU, hηU⟩ := h.lift
  refine ⟨⟨F.bundle h.bundle, ?_⟩, F.c.cut U, ?_, ?_⟩
  · rw [F.eta_ob, ← map_cut_full F.g]
    exact map_cut_mono F.g h.le
  · rw [← map_cut_full F.c]
    exact map_cut_mono F.c hU
  · rw [map_eta_cut F U hU, hηU]

lemma map_charge_cut {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
    {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    V.charge (F.c.cut U) = W.charge U := by
  have h1 : W.d (A.sub U) = W.charge U := by
    unfold Coh.d
    exact W.charge.obj_sub A U hu
  have h2 : V.d (F.c.ob (A.sub U)) = V.charge (F.c.cut U) := by
    have hm : (F.c.arr (A.incl U)).Mono := by
      rw [Arr.Mono, ← map_cut_ker F.c, (A.mono_incl U).ker, map_cut_bot]
    have hcm := V.charge.map (F.c.arr (A.incl U)) le_rfl
    rw [show (F.c.arr (A.incl U)).map _ = (F.c.arr (A.incl U)).im from rfl,
      ← map_cut_im F.c, Ob.im_incl hu,
      inf_eq_right.mpr (Arr.ker_le_full _), hm.ker, V.charge.zero, add_zero,
      F.c.src_arr] at hcm
    exact hcm.symm
  rw [← h2, F.d, h1]

lemma map_sat {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) {A : W.C.Ob} {X : W.G.Cut}
    (h : W.Reg A X) :
    V.sat (F.c.ob A) (F.g.cut X) = F.c.cut (W.sat A X) := by
  obtain ⟨b, eb⟩ := sat_spec h
  have hcut_le : F.c.cut (W.sat A X) ≤ (F.c.ob A).full := by
    rw [← map_cut_full F.c]
    exact map_cut_mono F.c b.le
  refine sat_eq_of_saturated (map_reg F h) ⟨hcut_le, ?_⟩ (by rw [map_eta_cut F _ b.le, eb])
  let p := A.proj (W.sat A X)
  let fp := F.c.arr p
  have hfp_ker : fp.ker = F.c.cut (W.sat A X) := by
    rw [← map_cut_ker F.c, Ob.ker_proj b.le]
  exact bundle_of_epi_ker hcut_le (by rw [F.c.src_arr, Ob.src_proj]) hfp_ker
    (by rw [F.c.tgt_arr, Ob.tgt_proj]; exact F.bundle b.bundle)

lemma map_deg {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) {A : W.C.Ob} {X : W.G.Cut}
    (h : W.Reg A X) :
    V.deg (F.c.ob A) (F.g.cut X) = W.deg A X := by
  obtain ⟨b, _⟩ := sat_spec h
  unfold Coh.deg
  rw [map_sat F h, map_charge_cut F b.le]

lemma strong_reg_iff {W V : Coh} [W.Here] [V.Here] (f : Coh.Strong W V)
    {X : W.C.Ob} {K : W.G.Cut} (hX : W.Bundle X) (hK : K ≤ (W.η.ob X).full) :
    V.Reg (f.c.ob X) (f.g.cut K) ↔ W.Reg X K := by
  refine ⟨fun hr => ?_, fun hr => map_reg f.toMap hr⟩
  let d₀ := V.deg (f.c.ob X) (f.g.cut K)
  have hP_ge : ∀ n : ℕ, d₀ + ((n + 1 : ℕ) : ℝ) * len K ≤
      (W.D X).P ⟨fun _ : Fin 1 => 2 * ((n + 1 : ℕ) : ℝ), fun _ => K⟩ ((n + 1 : ℕ) : ℝ) := by
    intro n
    let s : ℝ := (n + 1 : ℕ)
    let p : Pens (Fin 1) W.G.Cut := ⟨fun _ => 2 * s, fun _ => K⟩
    have hp_nn : p.Nonneg := fun _ => by positivity
    have hp_le : ∀ i, p.tgt i ≤ (W.η.ob X).full := fun _ => hK
    rw [← f.P_fin hX p s hp_nn hp_le]
    have hbdd : BddAbove ((((V.D (f.c.ob X)).penalize (p.map f.g.cut)).score (-s)) ''
        {Y | V.Reg (f.c.ob X) Y}) := by
      obtain ⟨C, hC⟩ := Coh.Metric.bdd (f.toMap.bundle hX)
      refine ⟨C + s * len (V.η.ob (f.c.ob X)).full, ?_⟩
      rintro _ ⟨Y, hY, rfl⟩
      have hloss : 0 ≤ (p.map f.g.cut).loss Y := by
        unfold Pens.loss
        refine Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) ?_
        have hle' : len (Y ⊓ (p.map f.g.cut).tgt i) ≤ len Y := len_mono inf_le_left
        linarith
      change V.deg (f.c.ob X) Y - (p.map f.g.cut).loss Y - (-s) * len Y ≤ _
      have hlenY : len Y ≤ len (V.η.ob (f.c.ob X)).full := len_mono hY.le
      have hdegY := hC hY
      have hs0 : 0 ≤ s := by positivity
      nlinarith
    have hmem : ((V.D (f.c.ob X)).penalize (p.map f.g.cut)).score (-s) (f.g.cut K) ∈
        (((V.D (f.c.ob X)).penalize (p.map f.g.cut)).score (-s)) '' {Y | V.Reg (f.c.ob X) Y} :=
      ⟨f.g.cut K, hr, rfl⟩
    have hle := le_csSup hbdd hmem
    have heq : ((V.D (f.c.ob X)).penalize (p.map f.g.cut)).score (-s) (f.g.cut K) =
        d₀ + s * len K := by
      change V.deg (f.c.ob X) (f.g.cut K) - (p.map f.g.cut).loss (f.g.cut K) -
          (-s) * len (f.g.cut K) = _
      have hl : (p.map f.g.cut).loss (f.g.cut K) = 0 := by
        unfold Pens.loss
        simp [p, Pens.map]
      rw [hl, map_len_cut f.toMap hK]
      ring
    rwa [heq] at hle
  have hpick : ∀ n : ℕ, ∃ Y : W.G.Cut, W.Reg X Y ∧
      d₀ - 1 ≤ W.deg X Y - ((n + 1 : ℕ) : ℝ) * dist Y K := by
    intro n
    let s : ℝ := (n + 1 : ℕ)
    let p : Pens (Fin 1) W.G.Cut := ⟨fun _ => 2 * s, fun _ => K⟩
    have hne : ((((W.D X).penalize p).score (-s)) '' {Y | W.Reg X Y}).Nonempty :=
      ⟨_, ⊥, reg_bot hX, rfl⟩
    have hlt : d₀ + s * len K - 1 < (W.D X).P p s := by linarith [hP_ge n]
    obtain ⟨_, ⟨Y, hY, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    refine ⟨Y, hY, ?_⟩
    have heq : ((W.D X).penalize p).score (-s) Y = W.deg X Y + s * len K - s * dist Y K := by
      change W.deg X Y - p.loss Y - (-s) * len Y = _
      have hloss : p.loss Y = 2 * s * (len Y - len (Y ⊓ K)) := by
        unfold Pens.loss
        simp [p]
      have hdist : dist Y K = len Y - len (Y ⊓ K) + (len K - len (K ⊓ Y)) := rfl
      rw [hloss, hdist, inf_comm K Y]
      ring
    rw [heq] at hgt
    linarith
  choose Y hYreg hYineq using hpick
  obtain ⟨C, hC⟩ := Coh.Metric.bdd hX
  have hYdeg : ∀ n, d₀ - 1 ≤ W.deg X (Y n) := fun n => by
    have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * dist (Y n) K := mul_nonneg (by positivity) dist_nonneg
    linarith [hYineq n]
  have hYdist : ∀ n, dist (Y n) K ≤ (C - (d₀ - 1)) / ((n + 1 : ℕ) : ℝ) := fun n => by
    have h1 : ((n + 1 : ℕ) : ℝ) * dist (Y n) K ≤ C - (d₀ - 1) := by
      linarith [hYineq n, hC (hYreg n)]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr (by linarith)
  have hYt : Tendsto Y atTop (𝓝 K) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((C - (d₀ - 1)) / ε))
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (max 0 ((C - (d₀ - 1)) / ε)) < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      linarith
    have h2 : (C - (d₀ - 1)) / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      have h3 := lt_of_le_of_lt (le_max_right _ _) hn'
      rw [div_lt_iff₀ hε] at h3
      linarith
    exact (hYdist n).trans_lt h2
  have hprod : Tendsto (fun n => (Y n, d₀ - 1)) atTop (𝓝 (K, d₀ - 1)) :=
    hYt.prodMk_nhds tendsto_const_nhds
  exact ((Coh.Metric.closed hX).mem_of_tendsto hprod
    (Eventually.of_forall fun n => ⟨hYreg n, hYdeg n⟩)).1

lemma strong_neutral {W V : Coh} [W.Here] [V.Here] (f : Coh.Strong W V)
    {X : W.C.Ob} (hX : W.Neutral X) :
    V.Neutral (f.c.ob X) := by
  refine Coh.neutral_iff.mpr ⟨f.toMap.bundle hX.bundle, by rw [f.toMap.d, hX.eq], ?_⟩
  intro Y hY
  let p : Pens (Fin 0) W.G.Cut := ⟨Fin.elim0, Fin.elim0⟩
  have hP := f.P_fin hX.bundle p 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hW_le : (W.D X).P p 0 ≤ 0 := by
    have hne : ((((W.D X).penalize p).score (-0)) '' {Z | W.Reg X Z}).Nonempty :=
      ⟨_, ⊥, reg_bot hX.bundle, rfl⟩
    apply csSup_le hne
    rintro _ ⟨Z, hZ, rfl⟩
    change W.deg X Z - p.loss Z - (-0) * len Z ≤ 0
    have hl : p.loss Z = 0 := by unfold Pens.loss; simp
    rw [hl]
    have := (Coh.neutral_iff.mp hX).2.2 Z hZ
    linarith
  have hbdd : BddAbove ((((V.D (f.c.ob X)).penalize (p.map f.g.cut)).score (-0)) ''
      {Z | V.Reg (f.c.ob X) Z}) := by
    obtain ⟨C, hC⟩ := Coh.Metric.bdd (f.toMap.bundle hX.bundle)
    refine ⟨C, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    change V.deg (f.c.ob X) Z - (p.map f.g.cut).loss Z - (-0) * len Z ≤ C
    have hl : (p.map f.g.cut).loss Z = 0 := by unfold Pens.loss; simp
    rw [hl]
    linarith [hC hZ]
  have hle : ((V.D (f.c.ob X)).penalize (p.map f.g.cut)).score (-0) Y ≤
      (V.D (f.c.ob X)).P (p.map f.g.cut) 0 := le_csSup hbdd ⟨Y, hY, rfl⟩
  have hl : (p.map f.g.cut).loss Y = 0 := by unfold Pens.loss; simp
  change V.deg (f.c.ob X) Y - (p.map f.g.cut).loss Y - (-0) * len Y ≤ _ at hle
  rw [hl, hP] at hle
  linarith

lemma d_one' {W : Coh} [W.Strict] : W.d 1 = 0 := by
  have h1 := W.d_mul W.bundle_one 1
  have hr : W.r 1 = W.r 1 * W.r 1 := by
    have := rank_mul (W := W) 1 1
    rwa [mul_one] at this
  rw [mul_one] at h1
  have hor : W.r 1 = 0 ∨ W.r 1 = 1 := by
    have h0 : W.r 1 * (W.r 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hor with hr0 | hr1
  · rw [hr0] at h1; linarith
  · rw [hr1] at h1; linarith

lemma lift_unique {W : Coh} {A B : W.C.Ob} (hB : W.Bundle B)
    {f g : W.C.Arr} (hf : f.On A B) (hg : g.On A B)
    (heq : W.η.arr f = W.η.arr g) : f = g := by
  have hp : f.Par g := ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩
  have hsub : W.η.arr (f - g) = (W.η.ob A).zero (W.η.ob B) := by
    rw [map_arr_sub W.η hp, heq]
    refine Arr.ext (by change (W.η.arr g).src = W.η.ob A; rw [W.η.src_arr, hg.src])
      (by change (W.η.arr g).tgt = W.η.ob B; rw [W.η.tgt_arr, hg.tgt]) fun x => ?_
    change (W.η.arr g + -W.η.arr g).run x = 0
    rw [Arr.add_apply (⟨rfl, rfl⟩ : (W.η.arr g).Par (-W.η.arr g))]
    exact add_neg_cancel _
  have him : (f - g).im = ⊥ := by
    apply (W.bundle_iff _).mp hB (by rw [← hf.tgt]; exact (f - g).im_le_full)
    rw [map_cut_im W.η, hsub]
    apply bot_unique
    intro z hz
    obtain ⟨y, _, rfl⟩ := Arr.mem_im.mp hz
    exact Cut.zero_mem _
  refine Arr.ext hp.src hp.tgt fun x => ?_
  have hx : (f - g).run x ∈ (f - g).im := by
    have h1 : (f - g).run x = (f - g).run (f.src.id x) := by
      rw [← Arr.comp_apply, Arr.comp_id (by rfl)]
    rw [h1]
    exact Arr.mem_im.mpr ⟨f.src.id x, f.src.id_mem x, rfl⟩
  rw [him] at hx
  have h0 : (f - g).run x = 0 := hx
  change (f + -g).run x = 0 at h0
  rw [Arr.add_apply (f := f) (g := -g) ⟨hp.src, hp.tgt⟩] at h0
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0)

lemma below_line_one_iff {W : Coh} [W.Strict] (v : W.Place) (d : ℝ) :
    W.Below (v.line (-d)) 1 ↔ 0 ≤ d := by
  constructor
  · intro hb
    let f := W.incl (v.line (-d)) 1
    have hspec : f.On (v.line (-d)) 1 ∧ W.η.arr f = (W.η.ob (v.line (-d))).id := by
      unfold f Coh.incl Coh.lift
      rw [dite_eq_left hb.toIntegral]
      exact hb.toIntegral.lift.choose_spec
    have hm : f.Mono := by
      rw [Arr.Mono]
      apply (W.bundle_iff _).mp (v.isLine (-d)).bundle (by rw [← hspec.1.src]; exact f.ker_le_full)
      rw [map_cut_ker W.η f, hspec.2]
      exact (Ob.iso_id _).1
    have hch := W.charge.map f le_rfl
    rw [show f.map f.src.full = f.im from rfl, inf_eq_right.mpr f.ker_le_full,
      hspec.1.src, hm.ker, W.charge.zero, add_zero] at hch
    have hq := W.charge.obj_quot 1 f.im (by rw [← hspec.1.tgt]; exact f.im_le_full)
    have htor : W.Tor ((1 : W.C.Ob).quot f.im) := by
      unfold Coh.Tor Coh.r
      rw [← Ob.len_full]
      have him1 : W.η.cut f.im = (W.η.ob 1).full := by
        rw [map_cut_im W.η, hspec.2, Ob.im_id, (v.isLine (-d)).eta, map_ob_one W.η]
      have h0 : (W.η.ob ((1 : W.C.Ob).quot f.im)).full = ⊥ := by
        have hproj := map_cut_im W.η ((1 : W.C.Ob).proj f.im)
        rw [(Ob.epi_proj 1 f.im).im, Ob.tgt_proj, map_cut_full W.η] at hproj
        rw [hproj]
        have hker : (W.η.arr ((1 : W.C.Ob).proj f.im)).ker = (W.η.ob 1).full := by
          rw [← map_cut_ker W.η, Ob.ker_proj (by rw [← hspec.1.tgt]; exact f.im_le_full), him1]
        have hsrc : (W.η.arr ((1 : W.C.Ob).proj f.im)).src = W.η.ob 1 := by
          rw [W.η.src_arr, Ob.src_proj]
        rw [Arr.im, hsrc, ← hker, Arr.map_ker]
      rw [h0, Cut.len_bot]
    have hqd_nonneg : 0 ≤ W.d ((1 : W.C.Ob).quot f.im) := by
      by_cases hbot : ((1 : W.C.Ob).quot f.im).full = ⊥
      · unfold Coh.d; rw [hbot, W.charge.zero]
      · exact (W.tor_pos htor hbot).le
    have hd1 : W.d 1 = 0 := d_one'
    have hdl : W.d (v.line (-d)) = v.weight * (-d) := v.d_line (-d)
    change W.d ((1 : W.C.Ob).quot f.im) = W.d 1 - W.charge f.im at hq
    change W.charge f.im = W.d (v.line (-d)) at hch
    have hwn : v.weight * (-d) ≤ 0 := by linarith
    have hneg : -d ≤ 0 := nonpos_of_mul_nonpos_right hwn v.pos
    linarith
  · intro hd
    rw [← v.zero]
    exact v.mono (by linarith)

lemma map_arr_incl_line {W V : Coh} [W.Here] [V.Here] (f : W.Map V) [f.Here]
    (p : Nat.Primes) (d : ℝ) :
    f.c.arr (W.incl ((W.place (some p)).line (-d)) 1) =
      V.incl ((V.place (some p)).line (-d)) 1 := by
  have hline : f.c.ob ((W.place (some p)).line (-d)) = (V.place (some p)).line (-d) :=
    (f.place (some p)).line (-d)
  have hone : f.c.ob 1 = 1 := map_ob_one f.c
  by_cases hd : 0 ≤ d
  · have hbw : W.Below ((W.place (some p)).line (-d)) 1 := (below_line_one_iff _ d).mpr hd
    have hbv : V.Below ((V.place (some p)).line (-d)) 1 := (below_line_one_iff _ d).mpr hd
    have hsw : (W.incl ((W.place (some p)).line (-d)) 1).On ((W.place (some p)).line (-d)) 1 ∧
        W.η.arr (W.incl ((W.place (some p)).line (-d)) 1) =
          (W.η.ob ((W.place (some p)).line (-d))).id := by
      unfold Coh.incl Coh.lift
      rw [dite_eq_left hbw.toIntegral]
      exact hbw.toIntegral.lift.choose_spec
    have hsv : (V.incl ((V.place (some p)).line (-d)) 1).On ((V.place (some p)).line (-d)) 1 ∧
        V.η.arr (V.incl ((V.place (some p)).line (-d)) 1) =
          (V.η.ob ((V.place (some p)).line (-d))).id := by
      unfold Coh.incl Coh.lift
      rw [dite_eq_left hbv.toIntegral]
      exact hbv.toIntegral.lift.choose_spec
    apply lift_unique V.bundle_one
    · exact ⟨by rw [f.c.src_arr, hsw.1.src, hline], by rw [f.c.tgt_arr, hsw.1.tgt, hone]⟩
    · exact hsv.1
    · rw [f.eta_arr, hsw.2, map_arr_id f.g, ← f.eta_ob, hline, hsv.2]
  · have hnw : ¬ W.Below ((W.place (some p)).line (-d)) 1 := by
      rwa [below_line_one_iff]
    have hnv : ¬ V.Below ((V.place (some p)).line (-d)) 1 := by
      rwa [below_line_one_iff]
    have hnw' : ¬ W.Integral ((W.place (some p)).line (-d)) 1
        (W.η.ob ((W.place (some p)).line (-d))).id := fun hi => hnw ⟨hi⟩
    have hnv' : ¬ V.Integral ((V.place (some p)).line (-d)) 1
        (V.η.ob ((V.place (some p)).line (-d))).id := fun hi => hnv ⟨hi⟩
    unfold Coh.incl Coh.lift
    rw [dite_eq_right hnw', dite_eq_right hnv', map_arr_zero f.c, hline, hone]

lemma map_ob_tape {W V : Coh} [W.Here] [V.Here] (f : W.Map V) [f.Here]
    (p : Nat.Primes) (d : ℝ) :
    f.c.ob ((W.place (some p)).tape d) = (V.place (some p)).tape d := by
  unfold Coh.Place.tape Coh.band
  have him_le : (W.incl ((W.place (some p)).line (-d)) 1).im ≤ (1 : W.C.Ob).full := by
    have hst : (W.incl ((W.place (some p)).line (-d)) 1).tgt = 1 := by
      unfold Coh.incl Coh.lift
      split
      · rename_i hi; exact hi.lift.choose_spec.1.tgt
      · rfl
    have hle := Arr.im_le_full (W.incl ((W.place (some p)).line (-d)) 1)
    rwa [hst] at hle
  have hp := Sheet.Map.StrictQuot.proj (F := f.c) 1 _ (all _) (all _) him_le
  have ht := congrArg Arr.tgt hp
  rw [f.c.tgt_arr, Ob.tgt_proj, Ob.tgt_proj, map_ob_one f.c,
    map_cut_im f.c, map_arr_incl_line f p d] at ht
  exact ht

lemma map_red {W V : Coh} [W.Here] [V.Here] (f : W.Map V) [f.Here]
    (p : Nat.Primes) (d : ℝ) (A : W.C.Ob) :
    f.c.ob ((W.place (some p)).red d A) = (V.place (some p)).red d (f.c.ob A) := by
  unfold Coh.Place.red
  rw [map_ob_mul f.c, map_ob_tape f p d]

lemma map_redArr {W V : Coh} [W.Here] [V.Here] (f : W.Map V) [f.Here]
    (p : Nat.Primes) (d : ℝ) (g : W.C.Arr) :
    f.c.arr ((W.place (some p)).redArr d g) = (V.place (some p)).redArr d (f.c.arr g) := by
  unfold Coh.Place.redArr
  rw [map_arr_mul f.c, map_arr_id f.c, map_ob_tape f p d]

lemma map_power {W V : Coh} [W.Here] [V.Here] (f : W.Map V) [f.Here]
    (p : Nat.Primes) (d : ℝ) (B : W.C.Ob) :
    f.c.cut ((W.place (some p)).power d B) = (V.place (some p)).power d (f.c.ob B) := by
  unfold Coh.Place.power Coh.Place.incoming
  rw [map_cut_im f.c, map_arr_mul f.c, map_arr_incl_line f p d, map_arr_id f.c]

lemma map_sharp {W V : Coh} [W.Here] [V.Here] (f : W.Map V) [f.Here]
    {p : Nat.Primes} {A B : W.C.Ob} {g : W.C.Arr} {lo hi : ℝ}
    (h : (W.place (some p)).Sharp A B g lo hi) :
    (V.place (some p)).Sharp (f.c.ob A) (f.c.ob B) (f.c.arr g) lo hi := by
  refine ⟨⟨f.bundle h.source, f.bundle h.target,
    ⟨by rw [f.c.src_arr, h.on.src], by rw [f.c.tgt_arr, h.on.tgt]⟩,
    by rw [f.eta_arr]; exact map_iso f.g h.generic⟩, h.nonneg, h.le, ?_, ?_⟩
  · rw [← map_cut_im f.c, ← map_power f p lo B]
    exact map_cut_mono f.c h.lower
  · rw [← map_cut_im f.c, ← map_power f p hi B]
    exact map_cut_mono f.c h.upper

/-! ### Right-multiplication by a neutral bundle: Neutral, Reg, deg, and Reg-reflection -/

lemma anchor_mul {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Rectangle]
    (M N : C.Ob) (s : ℝ) : M.tensorFlag N (anchor s) (anchor s) = anchor (s + s) := by
  have l : M.lFlag N (anchor s) = anchor s := by
    refine Eq.trans ?_ (Cut.ofCuts_atCut (anchor s : (M * N).Flag))
    unfold Ob.lFlag Ob.ofCuts
    apply congrArg (M * N).full.ofCuts
    funext t
    by_cases h : t ≤ s <;> simp only [atCut, cut_anchor, h, ↓reduceIte]
    · exact (Rectangle.full_mul M N).symm
    · exact Rectangle.bot_mul N.full
  have r : M.rFlag N (anchor s) = anchor s := by
    refine Eq.trans ?_ (Cut.ofCuts_atCut (anchor s : (M * N).Flag))
    unfold Ob.rFlag Ob.ofCuts
    apply congrArg (M * N).full.ofCuts
    funext t
    by_cases h : t ≤ s <;> simp only [atCut, cut_anchor, h, ↓reduceIte]
    · exact (Rectangle.full_mul M N).symm
    · exact Rectangle.mul_bot M.full
  rw [Ob.tensorFlag, l, r, cadd_anchor, shift_anchor]

lemma slaw_zero_iff (a : SLaw) (s : ℝ) : a.call s = 0 ↔ ∀ᵐ x ∂a.μ, x ≤ s := by
  have hi : Integrable (fun x => max (x - s) 0) a.μ :=
    (a.integrable.sub (integrable_const s)).sup (integrable_const 0)
  rw [SLaw.call, integral_eq_zero_iff_of_nonneg (f := fun x => max (x - s) 0)
    (fun x => le_max_right _ _) hi]
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact sub_nonpos.mp ((le_max_left _ _).trans (show max (x - s) 0 = 0 from hx).le)
  · intro h
    filter_upwards [h] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)

lemma slaw_prod_zero (a b : SLaw) (s : ℝ) :
    (a * b).call s = 0 ↔ ∀ᵐ x ∂a.μ, ∀ᵐ y ∂b.μ, x + y ≤ s := by
  rw [slaw_zero_iff, SLaw.μ_mul, Measure.conv, ae_map_iff (by fun_prop) measurableSet_Iic,
    Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) measurable_const)]

def tilted (W : Coh) [W.Here] (A : W.C.Ob) (s : ℝ) :=
  (W.D A).tilt (fun _ : Fin 1 => (anchor s : (W.η.ob A).Flag))

lemma shift_score {W : Coh} [W.Here] {A : W.C.Ob} {X : W.G.Cut}
    (r : W.Reg A X) (s t : ℝ) :
    (tilted W A s).score t X = W.deg A X + (s - t) * len X := by
  rw [tilted, Deg.score, Deg.deg_tilt, Fin.sum_univ_one, pair_anchor_left, Coh.D_deg]
  have e : len (indic ((W.η.ob A).full.bound X)) = len X := by
    rw [indic, len_ind]
    change len (X ⊓ (W.η.ob A).full) = len X
    rw [inf_eq_left.mpr r.le]
  rw [e]
  ring

lemma shift_mul {W : Coh} [W.Here] {A B : W.C.Ob}
    (a : W.Bundle A) (b : W.Bundle B) (s : ℝ) :
    (tilted W (A * B) (s + s)).slope = (tilted W A s).slope * (tilted W B s).slope := by
  unfold tilted
  rw [← Coh.TiltCompat.mul a b]
  simp only [anchor_mul]
  exact congrArg (fun T : W.G.Ob => ((W.D (A * B)).tilt
    (fun _ : Fin 1 => (anchor (s + s) : T.Flag))).slope) (ob_mul_eta A B)

lemma shift_call {W : Coh} [W.Here] {A : W.C.Ob} (a : W.Neutral A) (s t : ℝ) :
    (tilted W A s).slope.call t = W.r A * max (s - t) 0 := by
  have val (u : ℝ) : (tilted W A s).H u = W.r A * max (s - u) 0 := by
    have b := reg_bot a.bundle
    have f := reg_full a.bundle
    have bd : BddAbove ((tilted W A s).score u '' {X | W.Reg A X}) := by
      refine ⟨W.r A * max (s - u) 0, ?_⟩
      rintro _ ⟨X, hX, rfl⟩
      rw [shift_score hX]
      have h1 : W.deg A X ≤ 0 := (Coh.neutral_iff.mp a).2.2 X hX
      have h2 : (s - u) * len X ≤ max (s - u) 0 * W.r A := by
        calc (s - u) * len X
            ≤ max (s - u) 0 * len X :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Cut.len_nonneg X)
          _ ≤ max (s - u) 0 * W.r A :=
              mul_le_mul_of_nonneg_left (len_mono hX.le) (le_max_right _ _)
      linarith
    have hne : ((tilted W A s).score u '' {X | W.Reg A X}).Nonempty := ⟨_, ⊥, b, rfl⟩
    apply le_antisymm (csSup_le hne fun y hy => by
      rcases hy with ⟨X, hX, rfl⟩
      rw [shift_score hX]
      have h1 : W.deg A X ≤ 0 := (Coh.neutral_iff.mp a).2.2 X hX
      have h2 : (s - u) * len X ≤ max (s - u) 0 * W.r A := by
        calc (s - u) * len X
            ≤ max (s - u) 0 * len X :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Cut.len_nonneg X)
          _ ≤ max (s - u) 0 * W.r A :=
              mul_le_mul_of_nonneg_left (len_mono hX.le) (le_max_right _ _)
      linarith)
    by_cases hu : s ≤ u
    · rw [max_eq_right (sub_nonpos.mpr hu), mul_zero]
      have h0 := le_csSup bd (show (tilted W A s).score u ⊥ ∈ _ from ⟨⊥, b, rfl⟩)
      rw [shift_score b, deg_bot a.bundle, Cut.len_bot, mul_zero, add_zero] at h0
      exact h0
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ s - u)]
      have hf := le_csSup bd (show (tilted W A s).score u (W.η.ob A).full ∈ _ from ⟨_, f, rfl⟩)
      rw [shift_score f, deg_full a.bundle, a.eq, zero_add, Ob.len_full, mul_comm] at hf
      exact hf
  have ex : ∃ σ : SLaw, σ.call = (tilted W A s).H := by
    refine ⟨(SLaw.dirac s).scale (W.r A), funext fun u => ?_⟩
    rw [val, SLaw.call, SLaw.scale, SLaw.μ_smul, SLaw.μ_dirac, integral_smul_nnreal_measure,
      integral_dirac]
    change (W.r A).toNNReal • max (s - u) 0 = W.r A * max (s - u) 0
    rw [NNReal.smul_def, Real.coe_toNNReal (W.r A) (W.η.ob A).rk_nonneg]
    rfl
  exact (congrFun (Classical.epsilon_spec ex) t).trans (val t)

lemma neutral_mul {W : Coh} [W.Here] {A B : W.C.Ob}
    (a : W.Neutral A) (b : W.Neutral B) : W.Neutral (A * B) := by
  have ab := a.bundle.mul b.bundle
  refine Coh.neutral_iff.mpr ⟨ab, by rw [W.d_mul a.bundle, a.eq, b.eq, mul_zero, zero_mul, add_zero], ?_⟩
  intro X r
  by_contra! h
  have pos : 0 < len X := by
    refine lt_of_le_of_ne (Cut.len_nonneg X) ?_
    intro hz
    have hbot : X = ⊥ := Cut.len_eq_zero.mp hz.symm
    rw [hbot, deg_bot ab] at h
    exact lt_irrefl _ h
  have pr : 0 < W.r A * W.r B := by
    rw [← rank_mul]
    exact lt_of_lt_of_le pos (len_mono r.le)
  have high (s : ℝ) : 0 < (tilted W (A * B) s).H s := by
    obtain ⟨c, hc⟩ := Coh.Metric.bdd ab
    have bd : BddAbove ((tilted W (A * B) s).score s '' {Y | W.Reg (A * B) Y}) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨Y, hY, rfl⟩
      rw [shift_score hY, sub_self, zero_mul, add_zero]
      exact hc hY
    have le := le_csSup bd (show (tilted W (A * B) s).score s X ∈ _ from ⟨X, r, rfl⟩)
    rw [shift_score r, sub_self, zero_mul, add_zero] at le
    exact h.trans_le le
  have vanish (s : ℝ) : (tilted W (A * B) (s + s)).slope.call (s + s) = 0 := by
    rw [shift_mul a.bundle b.bundle, slaw_prod_zero]
    have ha := (slaw_zero_iff (tilted W A s).slope s).mp (by rw [shift_call a, sub_self, max_self, mul_zero])
    have hb := (slaw_zero_iff (tilted W B s).slope s).mp (by rw [shift_call b, sub_self, max_self, mul_zero])
    exact ha.mono fun x hx => hb.mono fun y hy => add_le_add hx hy
  have noLaw (s : ℝ) : (fun σ : SLaw => σ.call = (tilted W (A * B) (s + s)).H) = fun _ => False := by
    funext σ
    apply propext
    refine iff_false_intro fun he => ?_
    have ex : ∃ τ : SLaw, τ.call = (tilted W (A * B) (s + s)).H := ⟨σ, he⟩
    have eq : (tilted W (A * B) (s + s)).slope.call = (tilted W (A * B) (s + s)).H :=
      Classical.epsilon_spec ex
    exact (high (s + s)).ne ((vanish s).symm.trans (congrFun eq _))
  have same : (tilted W (A * B) (1 + 1)).slope = (tilted W (A * B) (0 + 0)).slope :=
    congrArg Classical.epsilon ((noLaw 1).trans (noLaw 0).symm)
  have v := vanish 0
  rw [← same, zero_add, shift_mul a.bundle b.bundle, slaw_prod_zero] at v
  have az : (tilted W A 1).slope.call 0 = 0 := by
    apply (slaw_zero_iff ..).mpr
    filter_upwards [v] with x hx
    by_contra! hx'
    have bz : (tilted W B 1).slope.call 0 = 0 :=
      (slaw_zero_iff ..).mpr (hx.mono fun y hy => by linarith)
    simp [shift_call b] at bz
    rw [bz, mul_zero] at pr
    exact lt_irrefl _ pr
  simp [shift_call a] at az
  rw [az, zero_mul] at pr
  exact lt_irrefl _ pr

lemma right_reg {W : Coh} [W.Strict] {X A : W.C.Ob} {K : W.G.Cut}
    (h : W.Reg X K) (hA : W.Bundle A) :
    W.Reg (X * A) (K * (W.η.ob A).full) := by
  obtain ⟨U, hU, hηU⟩ := h.lift
  refine ⟨⟨h.bundle.mul hA, ?_⟩, U * A.full, cut_mul_le_full hU le_rfl, ?_⟩
  · rw [ob_mul_eta, Rectangle.full_mul]
    exact cut_mul_mono_left h.le
  · rw [map_cut_mul W.η hU le_rfl, hηU, map_cut_full W.η A]

lemma right_sat {W : Coh} [W.Strict] {X A : W.C.Ob} {K : W.G.Cut}
    (h : W.Reg X K) (hA : W.Bundle A) :
    W.sat (X * A) (K * (W.η.ob A).full) = W.sat X K * A.full := by
  obtain ⟨b, eb⟩ := sat_spec h
  have hle : W.sat X K * A.full ≤ (X * A).full := cut_mul_le_full b.le le_rfl
  refine sat_eq_of_saturated (right_reg h hA) ⟨hle, ?_⟩
    (by rw [map_cut_mul W.η b.le le_rfl, eb, map_cut_full W.η A])
  let p := X.proj (W.sat X K)
  refine bundle_of_epi_ker hle (f := p * A.id)
    (by rw [Tensor.src_mul, Ob.src_proj, Ob.src_id])
    (by rw [ker_right p hA.flat, Ob.ker_proj b.le])
    (by rw [Tensor.tgt_mul, Ob.tgt_proj, Ob.tgt_id]; exact b.bundle.mul hA)

lemma right_deg {W : Coh} [W.Strict] {X A : W.C.Ob} {K : W.G.Cut}
    (h : W.Reg X K) (ha : W.Neutral A) :
    W.deg (X * A) (K * (W.η.ob A).full) = W.deg X K * W.r A := by
  obtain ⟨b, _⟩ := sat_spec h
  unfold Coh.deg
  rw [right_sat h ha.bundle]
  let p := X.proj (W.sat X K)
  have hepi : (p * A.id).Epi := RightExact.epi A (Ob.epi_proj X (W.sat X K))
  have hch := W.charge.map (p * A.id) le_rfl
  rw [show (p * A.id).map (p * A.id).src.full = (p * A.id).im from rfl, hepi.im,
    inf_eq_right.mpr (Arr.ker_le_full _), ker_right p ha.bundle.flat,
    Ob.ker_proj b.le, Tensor.src_mul, Ob.src_proj, Ob.src_id,
    Tensor.tgt_mul, Ob.tgt_proj, Ob.tgt_id] at hch
  change W.d (X.quot (W.sat X K) * A) + W.charge (W.sat X K * A.full) = W.d (X * A) at hch
  rw [d_right_neutral ha, d_right_neutral ha] at hch
  have hq := W.charge.obj_quot X (W.sat X K) b.le
  change W.d (X.quot (W.sat X K)) = W.d X - W.charge (W.sat X K) at hq
  have hqm := congrArg (· * W.r A) hq
  linarith

lemma indic_tilt_slope_call {W : Coh} [W.Here] {X : W.C.Ob} (hX : W.Bundle X)
    {K : W.G.Cut} (hK : K ≤ (W.η.ob X).full) (n : ℕ) :
    ((W.D X).tilt (fun _ : Fin n => indic ((W.η.ob X).full.bound K))).slope.call =
      ((W.D X).tilt (fun _ : Fin n => indic ((W.η.ob X).full.bound K))).H := by
  let U := (W.η.ob X).full
  let x : Fin n → U.Flag := fun _ => indic (U.bound K)
  let E := (W.D X).tilt x
  let R := len U
  have hreg_bot : E.Reg ⊥ := reg_bot hX
  have hreg_U : E.Reg U := reg_full hX
  have hpair : ∀ Y : W.G.Cut, Y ≤ U →
      ∑ i : Fin n, pair (x i) (indic (U.bound Y)) = (n : ℝ) * len (K ⊓ Y) := by
    intro Y hY
    have h1 : ∀ i : Fin n, pair (x i) (indic (U.bound Y)) = len (K ⊓ Y) := fun _ => by
      change pair (indic (U.bound K)) (indic (U.bound Y)) = len (K ⊓ Y)
      rw [indic, indic, pair_ind]
      change len ((K ⊓ U) ⊓ (Y ⊓ U)) = len (K ⊓ Y)
      rw [inf_eq_left.mpr hK, inf_eq_left.mpr hY]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hE_deg : ∀ ⦃Y⦄, E.Reg Y → E.deg Y = W.deg X Y + (n : ℝ) * len (K ⊓ Y) := fun Y hY => by
    change W.deg X Y + ∑ i : Fin n, pair (x i) (indic (U.bound Y)) = _
    rw [hpair Y hY.le]
  have hdeg_bot : E.deg ⊥ = 0 := by
    rw [hE_deg hreg_bot, deg_bot hX, inf_bot_eq, Cut.len_bot, mul_zero, add_zero]
  obtain ⟨B₀, hB₀⟩ := Coh.Metric.bdd hX
  let B := B₀ + (n : ℝ) * R
  have hB : ∀ ⦃Y⦄, E.Reg Y → E.deg Y ≤ B := fun Y hY => by
    rw [hE_deg hY]
    have h1 := hB₀ hY
    have h2 : len (K ⊓ Y) ≤ R := len_mono (inf_le_left.trans hK)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hbdd : ∀ t, BddAbove (E.score t '' {Y | E.Reg Y}) := fun t => by
    refine ⟨B + |t| * R, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    unfold Deg.score
    have h1 := hB hY
    have h2 : -t * len Y ≤ |t| * R := by
      calc -t * len Y ≤ |t| * len Y :=
            mul_le_mul_of_nonneg_right (neg_le_abs t) (Cut.len_nonneg Y)
        _ ≤ |t| * R := mul_le_mul_of_nonneg_left (len_mono hY.le) (abs_nonneg t)
    linarith
  have hne : ∀ t, (E.score t '' {Y | E.Reg Y}).Nonempty := fun t => ⟨E.score t ⊥, ⊥, hreg_bot, rfl⟩
  have hH_ge : ∀ t Y, E.Reg Y → E.score t Y ≤ E.H t := fun t Y hY =>
    le_csSup (hbdd t) ⟨Y, hY, rfl⟩
  have hH_le : ∀ t a, (∀ Y, E.Reg Y → E.score t Y ≤ a) → E.H t ≤ a := fun t a ha =>
    csSup_le (hne t) (by rintro _ ⟨Y, hY, rfl⟩; exact ha Y hY)
  let m := E.deg U
  have hp : PricePair E.H (fun t => E.H (-t) - (m + R * t)) R m :=
    { rate := Cut.len_nonneg U
      call_nonneg := fun t => by
        have h0 := hH_ge t ⊥ hreg_bot
        simpa [Deg.score, hdeg_bot] using h0
      put_nonneg := fun t => by
        change 0 ≤ E.H (-t) - (m + R * t)
        have h0 := hH_ge (-t) U hreg_U
        have : E.score (-t) U = m + R * t := by unfold Deg.score m R; ring
        linarith
      anti_call := fun s t hst => hH_le t (E.H s) fun Y hY => by
        have h1 : E.score t Y ≤ E.score s Y := by
          unfold Deg.score
          nlinarith [Cut.len_nonneg Y]
        exact h1.trans (hH_ge s Y hY)
      anti_put := fun s t hst => by
        have : E.H (-t) ≤ E.H (-s) + R * (t - s) := hH_le (-t) _ fun Y hY => by
          have h1 : E.score (-t) Y ≤ E.score (-s) Y + R * (t - s) := by
            unfold Deg.score
            nlinarith [len_mono hY.le]
          exact h1.trans (add_le_add (hH_ge (-s) Y hY) le_rfl)
        linarith
      parity := fun s => by ring
      cont := by
        refine (LipschitzWith.of_dist_le_mul (K := ⟨R, Cut.len_nonneg U⟩) fun s t => ?_).continuous
        change |E.H s - E.H t| ≤ R * |s - t|
        rw [abs_le]
        have step : ∀ a b, E.H a - E.H b ≤ R * |a - b| := fun a b => by
          have : E.H a ≤ E.H b + R * |a - b| := hH_le a _ fun Y hY => by
            have h1 : E.score a Y - E.score b Y ≤ R * |a - b| := by
              unfold Deg.score
              calc E.deg Y - a * len Y - (E.deg Y - b * len Y)
                  = (b - a) * len Y := by ring
                _ ≤ |b - a| * len Y := mul_le_mul_of_nonneg_right (le_abs_self _) (Cut.len_nonneg Y)
                _ = |a - b| * len Y := by rw [abs_sub_comm]
                _ ≤ |a - b| * R := mul_le_mul_of_nonneg_left (len_mono hY.le) (abs_nonneg _)
                _ = R * |a - b| := mul_comm _ _
            linarith [hH_ge b Y hY]
          linarith
        have hts := step t s
        rw [abs_sub_comm] at hts
        exact ⟨by linarith, step s t⟩
      convex := ⟨convex_univ, fun s _ t _ a b ha hb hab => by
        apply hH_le (a * s + b * t)
        intro Y hY
        have hs := hH_ge s Y hY
        have ht := hH_ge t Y hY
        have heq : E.score (a * s + b * t) Y = a * E.score s Y + b * E.score t Y := by
          unfold Deg.score
          calc E.deg Y - (a * s + b * t) * len Y
              = (a + b) * E.deg Y - (a * s + b * t) * len Y := by rw [hab, one_mul]
            _ = a * (E.deg Y - s * len Y) + b * (E.deg Y - t * len Y) := by ring
        rw [heq]
        exact add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)⟩
      call_tail := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hnot : (⊥, ε / 4) ∉ {p : W.G.Cut × ℝ | W.Reg X p.1 ∧ p.2 ≤ W.deg X p.1} := by
          rintro ⟨_, hle⟩; rw [deg_bot hX] at hle; linarith
        have hopen : IsOpen {p : W.G.Cut × ℝ | W.Reg X p.1 ∧ p.2 ≤ W.deg X p.1}ᶜ :=
          (Coh.Metric.closed hX).isOpen_compl
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen (⊥, ε / 4) hnot
        let δ := min δ₁ (ε / (4 * ((n : ℝ) + 1)))
        have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
        refine ⟨max 0 (B / δ), fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
          have := hH_ge t ⊥ hreg_bot; simpa [Deg.score, hdeg_bot] using this)]
        have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
        have htB : B / δ ≤ t := (le_max_right _ _).trans ht
        have hle_eps : E.H t ≤ ε / 2 := by
          apply hH_le t
          intro Y hY
          by_cases hlen : len Y < δ
          · have hdist : dist (Y, ε / 4) (⊥, ε / 4) < δ₁ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              dsimp only
              have hdY : dist Y ⊥ = len Y := by
                rw [Cut.dist_eq]; unfold d1 HeckeWeil.AR.gap; simp [Cut.len_bot]
              rw [hdY]
              exact hlen.trans_le (min_le_left _ _)
            have hWdeg : W.deg X Y < ε / 4 := by
              by_contra hge
              exact hball hdist ⟨hY, not_lt.mp hge⟩
            have hsum : (n : ℝ) * len (K ⊓ Y) ≤ ε / 4 := by
              have h1 : len (K ⊓ Y) ≤ len Y := len_mono inf_le_right
              have h2 : len Y ≤ ε / (4 * ((n : ℝ) + 1)) := hlen.le.trans (min_le_right _ _)
              have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              have h3 : (n : ℝ) * len (K ⊓ Y) ≤ ((n : ℝ) + 1) * (ε / (4 * ((n : ℝ) + 1))) := by
                calc (n : ℝ) * len (K ⊓ Y)
                    ≤ (n : ℝ) * (ε / (4 * ((n : ℝ) + 1))) :=
                      mul_le_mul_of_nonneg_left (h1.trans h2) hn0
                  _ ≤ ((n : ℝ) + 1) * (ε / (4 * ((n : ℝ) + 1))) :=
                      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by positivity))
              have h4 : ((n : ℝ) + 1) * (ε / (4 * ((n : ℝ) + 1))) = ε / 4 := by
                field_simp
              linarith
            have hE : E.deg Y < ε / 2 := by rw [hE_deg hY]; linarith
            unfold Deg.score
            nlinarith [Cut.len_nonneg Y]
          · have hlen' : δ ≤ len Y := not_lt.mp hlen
            have h1 : B ≤ t * len Y := by
              have := (div_le_iff₀ hδ).mp htB
              nlinarith
            have h2 := hB hY
            unfold Deg.score
            linarith
        linarith
      put_tail := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hnot : (U, W.deg X U + ε / 4) ∉ {p : W.G.Cut × ℝ | W.Reg X p.1 ∧ p.2 ≤ W.deg X p.1} := by
          rintro ⟨_, hle⟩; linarith
        have hopen : IsOpen {p : W.G.Cut × ℝ | W.Reg X p.1 ∧ p.2 ≤ W.deg X p.1}ᶜ :=
          (Coh.Metric.closed hX).isOpen_compl
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen (U, W.deg X U + ε / 4) hnot
        let δ := min δ₁ (ε / (4 * ((n : ℝ) + 1)))
        have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
        refine ⟨max 0 ((B - m) / δ), fun t ht => ?_⟩
        have hnn : 0 ≤ E.H (-t) - (m + R * t) := by
          have h0 := hH_ge (-t) U hreg_U
          have : E.score (-t) U = m + R * t := by unfold Deg.score m R; ring
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
        have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
        have htB : (B - m) / δ ≤ t := (le_max_right _ _).trans ht
        have hle_eps : E.H (-t) - (m + R * t) ≤ ε / 2 := by
          have : E.H (-t) ≤ m + R * t + ε / 2 := by
            apply hH_le (-t)
            intro Y hY
            by_cases hgap : R - len Y < δ
            · have hdYU : dist Y U = R - len Y := by
                rw [Cut.dist_eq]; unfold d1 HeckeWeil.AR.gap
                rw [inf_eq_left.mpr hY.le, inf_eq_right.mpr hY.le]; unfold R; ring
              have hdist1 : dist (Y, W.deg X U + ε / 4) (U, W.deg X U + ε / 4) < δ₁ := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, hdYU]
                exact hgap.trans_le (min_le_left _ _)
              have hWdeg : W.deg X Y < W.deg X U + ε / 4 := by
                by_contra hge
                exact hball hdist1 ⟨hY, not_lt.mp hge⟩
              have hE : E.deg Y < m + ε / 2 := by
                have hm : m = W.deg X U + (n : ℝ) * len (K ⊓ U) := hE_deg hreg_U
                have hle_inf : len (K ⊓ Y) ≤ len (K ⊓ U) := len_mono (inf_le_inf_left K hY.le)
                have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                rw [hE_deg hY, hm]
                nlinarith
              unfold Deg.score
              nlinarith [len_mono hY.le]
            · have hgap' : δ ≤ R - len Y := not_lt.mp hgap
              have h1 : B - m ≤ t * (R - len Y) := by
                have := (div_le_iff₀ hδ).mp htB
                nlinarith
              have h2 := hB hY
              unfold Deg.score
              linarith
          linarith
        linarith }
  let σ : SLaw := ⟨PricePair.law E.H R, hp.int⟩
  have hσ : σ.call = E.H := funext fun s => hp.call s
  exact Classical.epsilon_spec (p := fun τ : SLaw => τ.call = E.H) ⟨σ, hσ⟩

lemma slaw_mul_dirac0_scale (σ : SLaw) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    (σ * (SLaw.dirac 0).scale r).call s = r * σ.call s := by
  have heq : (σ * (SLaw.dirac 0).scale r).μ = r.toNNReal • σ.μ := by
    rw [SLaw.μ_mul, SLaw.scale, SLaw.μ_smul, SLaw.μ_dirac, Measure.conv]
    have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
    ext A hA
    rw [Measure.map_apply hadd hA, Measure.prod_apply (hA.preimage hadd), smul_apply]
    have hsec : ∀ x : ℝ, (r.toNNReal • Measure.dirac (0 : ℝ)) (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A)) =
        (r.toNNReal : ENNReal) * A.indicator 1 x := fun x => by
      rw [smul_apply, Measure.dirac_apply' _ ((hA.preimage hadd).preimage measurable_prodMk_left)]
      change (r.toNNReal : ENNReal) * (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A)).indicator 1 0 = _
      by_cases hx : x ∈ A
      · have hx' : (0 : ℝ) ∈ Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A) := by
          change x + 0 ∈ A; rwa [add_zero]
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · have hx' : (0 : ℝ) ∉ Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A) := by
          change x + 0 ∉ A; rwa [add_zero]
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    simp_rw [hsec]
    have hm_ind : Measurable (A.indicator (1 : ℝ → ENNReal)) := measurable_const.indicator hA
    rw [lintegral_const_mul _ hm_ind, lintegral_indicator_one hA]
    rfl
  rw [SLaw.call, heq, integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal r hr]
  rfl

lemma tensorFlag_indic_anchor0 {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Rectangle]
    (M N : C.Ob) {K : C.Cut} (hK : K ≤ M.full) :
    M.tensorFlag N (indic (M.full.bound K)) (anchor 0) =
      indic ((M * N).full.bound (K * N.full)) := by
  have hr : M.rFlag N (anchor 0) = anchor 0 := by
    refine Eq.trans ?_ (Cut.ofCuts_atCut (anchor 0 : (M * N).Flag))
    unfold Ob.rFlag Ob.ofCuts
    apply congrArg (M * N).full.ofCuts
    funext t
    by_cases h : t ≤ 0 <;> simp only [atCut, cut_anchor, h, ↓reduceIte]
    · exact (Rectangle.full_mul M N).symm
    · exact Rectangle.mul_bot M.full
  have hl : M.lFlag N (indic (M.full.bound K)) = indic ((M * N).full.bound (K * N.full)) := by
    refine Eq.trans ?_ (Cut.ofCuts_atCut (indic ((M * N).full.bound (K * N.full))))
    unfold Ob.lFlag Ob.ofCuts
    apply congrArg (M * N).full.ofCuts
    funext t
    simp only [atCut, indic, cut_ind]
    split_ifs with h1 h2
    · exact (Rectangle.full_mul M N).symm
    · change (K ⊓ M.full) * N.full = (K * N.full) ⊓ (M * N).full
      rw [inf_eq_left.mpr hK, inf_eq_left.mpr (cut_mul_le_full hK le_rfl)]
    · exact Rectangle.bot_mul N.full
  rw [Ob.tensorFlag, hl, hr, cadd_anchor, shift_zero]

lemma right_reg_of_mul {W : Coh} [W.Here] {X A : W.C.Ob} {K : W.G.Cut}
    (hX : W.Bundle X) (hK : K ≤ (W.η.ob X).full) (ha : W.Neutral A) (hp : 0 < W.r A)
    (hr : W.Reg (X * A) (K * (W.η.ob A).full)) :
    W.Reg X K := by
  let d₀ := W.deg (X * A) (K * (W.η.ob A).full) / W.r A
  have hH_eq : ∀ k : ℕ,
      ((W.D (X * A)).tilt (fun _ : Fin (2 * k) =>
        indic ((W.η.ob (X * A)).full.bound (K * (W.η.ob A).full)))).H (k : ℝ) =
      W.r A * ((W.D X).tilt (fun _ : Fin (2 * k) =>
        indic ((W.η.ob X).full.bound K))).H (k : ℝ) := by
    intro k
    let x : Fin (2 * k) → (W.η.ob X).Flag := fun _ => indic ((W.η.ob X).full.bound K)
    let y : Fin (2 * k) → (W.η.ob A).Flag := fun _ => anchor 0
    have hmul := Coh.TiltCompat.mul hX ha.bundle x y
    have htf : (fun i : Fin (2 * k) => (W.η.ob X).tensorFlag (W.η.ob A) (x i) (y i)) =
        fun _ : Fin (2 * k) => indic ((W.η.ob X * W.η.ob A).full.bound (K * (W.η.ob A).full)) := by
      funext i
      exact tensorFlag_indic_anchor0 (W.η.ob X) (W.η.ob A) hK
    rw [htf] at hmul
    have hmul' : ((W.D (X * A)).tilt (fun _ : Fin (2 * k) =>
        indic ((W.η.ob (X * A)).full.bound (K * (W.η.ob A).full)))).slope =
        ((W.D X).tilt x).slope * ((W.D A).tilt y).slope := by
      rw [← hmul]
      exact congrArg (fun T : W.G.Ob => ((W.D (X * A)).tilt
        (fun _ : Fin (2 * k) => indic (T.full.bound (K * (W.η.ob A).full)))).slope)
        (ob_mul_eta X A)
    have hy_slope : ((W.D A).tilt y).slope = (SLaw.dirac 0).scale (W.r A) := by
      have hdegA : (W.D A).tilt y = tilted W A 0 := by
        unfold tilted Deg.tilt Deg.plus
        congr 1
        funext Z
        simp only [y, pair_anchor_left, zero_mul, Finset.sum_const_zero]
      have hcall : ((W.D A).tilt y).slope.call = ((SLaw.dirac 0).scale (W.r A)).call := by
        rw [hdegA]
        funext s
        rw [shift_call ha 0 s, SLaw.call, SLaw.scale, SLaw.μ_smul, SLaw.μ_dirac,
          integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
          Real.coe_toNNReal _ hp.le]
        rfl
      exact SLaw.ext (Strike.ext ((W.D A).tilt y).slope.integrable
        ((SLaw.dirac 0).scale (W.r A)).integrable (congrFun hcall))
    have hKA_le : K * (W.η.ob A).full ≤ (W.η.ob (X * A)).full := by
      rw [ob_mul_eta]; exact cut_mul_le_full hK le_rfl
    have hL := indic_tilt_slope_call (hX.mul ha.bundle) hKA_le (2 * k)
    have hR := indic_tilt_slope_call hX hK (2 * k)
    rw [← congrFun hL (k : ℝ), ← congrFun hR (k : ℝ), hmul', hy_slope]
    exact slaw_mul_dirac0_scale _ hp.le (k : ℝ)
  have hpick : ∀ n : ℕ, ∃ Y : W.G.Cut, W.Reg X Y ∧
      d₀ - 1 ≤ W.deg X Y - ((n + 1 : ℕ) : ℝ) * dist Y K := by
    intro n
    let k := n + 1
    let x : Fin (2 * k) → (W.η.ob X).Flag := fun _ => indic ((W.η.ob X).full.bound K)
    let x' : Fin (2 * k) → (W.η.ob (X * A)).Flag :=
      fun _ => indic ((W.η.ob (X * A)).full.bound (K * (W.η.ob A).full))
    have hKA_le : K * (W.η.ob A).full ≤ (W.η.ob (X * A)).full := by
      rw [ob_mul_eta]; exact cut_mul_le_full hK le_rfl
    have hbdd' : BddAbove (((W.D (X * A)).tilt x').score (k : ℝ) '' {Z | W.Reg (X * A) Z}) := by
      obtain ⟨C, hC⟩ := Coh.Metric.bdd (hX.mul ha.bundle)
      refine ⟨C + (2 * k : ℝ) * len (W.η.ob (X * A)).full, ?_⟩
      rintro _ ⟨Z, hZ, rfl⟩
      unfold Deg.score
      change W.deg (X * A) Z + ∑ i : Fin (2 * k), pair (x' i) (indic ((W.η.ob (X * A)).full.bound Z)) -
          (k : ℝ) * len Z ≤ _
      have hpair_le : ∀ i : Fin (2 * k),
          pair (x' i) (indic ((W.η.ob (X * A)).full.bound Z)) ≤ len (W.η.ob (X * A)).full := fun _ => by
        change pair (indic ((W.η.ob (X * A)).full.bound (K * (W.η.ob A).full)))
          (indic ((W.η.ob (X * A)).full.bound Z)) ≤ _
        rw [indic, indic, pair_ind]
        change len (((K * (W.η.ob A).full) ⊓ (W.η.ob (X * A)).full) ⊓ (Z ⊓ (W.η.ob (X * A)).full)) ≤ _
        exact len_mono (inf_le_right.trans inf_le_right)
      have hsum : ∑ i : Fin (2 * k), pair (x' i) (indic ((W.η.ob (X * A)).full.bound Z)) ≤
          (2 * k : ℝ) * len (W.η.ob (X * A)).full := by
        calc ∑ i : Fin (2 * k), pair (x' i) (indic ((W.η.ob (X * A)).full.bound Z))
            ≤ ∑ _ : Fin (2 * k), len (W.η.ob (X * A)).full := Finset.sum_le_sum fun i _ => hpair_le i
          _ = (2 * k : ℝ) * len (W.η.ob (X * A)).full := by simp [Nat.cast_mul]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [hC hZ, Cut.len_nonneg Z]
    have hge' : W.deg (X * A) (K * (W.η.ob A).full) + (k : ℝ) * (len K * W.r A) ≤
        ((W.D (X * A)).tilt x').H (k : ℝ) := by
      have hle := le_csSup hbdd' (show ((W.D (X * A)).tilt x').score (k : ℝ) (K * (W.η.ob A).full) ∈ _ from
        ⟨_, hr, rfl⟩)
      have heq : ((W.D (X * A)).tilt x').score (k : ℝ) (K * (W.η.ob A).full) =
          W.deg (X * A) (K * (W.η.ob A).full) + (k : ℝ) * (len K * W.r A) := by
        unfold Deg.score
        change W.deg (X * A) (K * (W.η.ob A).full) +
          ∑ _ : Fin (2 * k), pair (indic ((W.η.ob (X * A)).full.bound (K * (W.η.ob A).full)))
            (indic ((W.η.ob (X * A)).full.bound (K * (W.η.ob A).full))) -
          (k : ℝ) * len (K * (W.η.ob A).full) = _
        have hlenKA : len (K * (W.η.ob A).full) = len K * W.r A := by
          rw [ProductLength.len_mul hK le_rfl, Ob.len_full]; rfl
        have h1 : pair (indic ((W.η.ob (X * A)).full.bound (K * (W.η.ob A).full)))
                 (indic ((W.η.ob (X * A)).full.bound (K * (W.η.ob A).full))) =
            len K * W.r A := by
          rw [indic, pair_ind]
          change len (((K * (W.η.ob A).full) ⊓ (W.η.ob (X * A)).full) ⊓
            ((K * (W.η.ob A).full) ⊓ (W.η.ob (X * A)).full)) = _
          rw [inf_idem, inf_eq_left.mpr hKA_le, hlenKA]
        rw [h1, hlenKA]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_ofNat]
        ring
      rwa [heq] at hle
    have hge : d₀ + (k : ℝ) * len K ≤ ((W.D X).tilt x).H (k : ℝ) := by
      have h1 := hH_eq k
      rw [h1] at hge'
      have h2 : W.r A * (d₀ + (k : ℝ) * len K) ≤ W.r A * ((W.D X).tilt x).H (k : ℝ) := by
        have hd0 : W.r A * d₀ = W.deg (X * A) (K * (W.η.ob A).full) := mul_div_cancel₀ _ hp.ne'
        linarith
      exact le_of_mul_le_mul_left h2 hp
    have hne : (((W.D X).tilt x).score (k : ℝ) '' {Y | W.Reg X Y}).Nonempty :=
      ⟨_, ⊥, reg_bot hX, rfl⟩
    have hlt_H : d₀ + (k : ℝ) * len K - 1 < ((W.D X).tilt x).H (k : ℝ) := by linarith
    obtain ⟨_, ⟨Y, hY, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt_H
    refine ⟨Y, hY, ?_⟩
    have heq : ((W.D X).tilt x).score (k : ℝ) Y = W.deg X Y + (k : ℝ) * len K - (k : ℝ) * dist Y K := by
      unfold Deg.score
      change W.deg X Y + ∑ _ : Fin (2 * k), pair (indic ((W.η.ob X).full.bound K))
          (indic ((W.η.ob X).full.bound Y)) - (k : ℝ) * len Y = _
      have h1 : pair (indic ((W.η.ob X).full.bound K)) (indic ((W.η.ob X).full.bound Y)) = len (K ⊓ Y) := by
        rw [indic, indic, pair_ind]
        change len ((K ⊓ (W.η.ob X).full) ⊓ (Y ⊓ (W.η.ob X).full)) = _
        rw [inf_eq_left.mpr hK, inf_eq_left.mpr hY.le]
      have hdist : dist Y K = len Y - len (Y ⊓ K) + (len K - len (K ⊓ Y)) := rfl
      rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat]
      rw [hdist, inf_comm Y K]
      ring
    rw [heq] at hgt
    linarith
  choose Y hYreg hYineq using hpick
  obtain ⟨C, hC⟩ := Coh.Metric.bdd hX
  have hYdeg : ∀ n, d₀ - 1 ≤ W.deg X (Y n) := fun n => by
    have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * dist (Y n) K := mul_nonneg (by positivity) dist_nonneg
    linarith [hYineq n]
  have hYdist : ∀ n, dist (Y n) K ≤ (C - (d₀ - 1)) / ((n + 1 : ℕ) : ℝ) := fun n => by
    have h1 : ((n + 1 : ℕ) : ℝ) * dist (Y n) K ≤ C - (d₀ - 1) := by
      linarith [hYineq n, hC (hYreg n)]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr (by linarith)
  have hYt : Tendsto Y atTop (𝓝 K) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((C - (d₀ - 1)) / ε))
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (max 0 ((C - (d₀ - 1)) / ε)) < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have h2 : (C - (d₀ - 1)) / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      have h3 := lt_of_le_of_lt (le_max_right _ _) hn'
      rw [div_lt_iff₀ hε] at h3
      linarith
    exact (hYdist n).trans_lt h2
  have hprod : Tendsto (fun n => (Y n, d₀ - 1)) atTop (𝓝 (K, d₀ - 1)) :=
    hYt.prodMk_nhds tendsto_const_nhds
  exact ((Coh.Metric.closed hX).mem_of_tendsto hprod
    (Eventually.of_forall fun n => ⟨hYreg n, hYdeg n⟩)).1

lemma right_reg_iff {W : Coh} [W.Here] {X A : W.C.Ob} {K : W.G.Cut}
    (hX : W.Bundle X) (hK : K ≤ (W.η.ob X).full) (ha : W.Neutral A) (hp : 0 < W.r A) :
    W.Reg (X * A) (K * (W.η.ob A).full) ↔ W.Reg X K :=
  ⟨right_reg_of_mul hX hK ha hp, fun h => right_reg h ha.bundle⟩

end CohProps

end Conjectures.Bsd.ClosureP06PushThm.P06Push
