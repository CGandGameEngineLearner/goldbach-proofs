import Mathlib
import Conjectures.Bsd.MegaSatPageCompactness.UP

/- SPDX-License-Identifier: Apache-2.0
Helper lemmas on `RadcomC09C10.UPLink`, `SLaw.UI.const`, `DegRelax`,
and `SpectBound.limit`, adapted from
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(`Cat/UP/{LinkOps,LinkCut,LinkArr,LinkTensor}.lean`, `C03/Slope/LawUI.lean`,
`C09/Relax/Transform.lean`, and `Hub/Spect/Limit.lean`) for
`Conjectures.Bsd.MegaSatPageCompactness`.
-/

noncomputable section
namespace Conjectures.Bsd.MegaSatPageCompactness.Links

open Filter Topology MeasureTheory
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC09C10
open Conjectures.Bsd.MegaSatPageCompactness.SheetAux
open Conjectures.Bsd.MegaSatPageCompactness.UPAux

/-! ## `SLaw.UI.const` -/

lemma slaw_call_tail (a : SLaw) : Tendsto a.call atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂a.μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖x‖) ?_ ?_ a.integrable.norm ?_
  · exact .of_forall fun t => (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (sub_le_self x ht) (le_abs_self x)) (abs_nonneg x)
  · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x] with t ht
    simp [sub_nonpos.mpr ht]

lemma slaw_put_tail (a : SLaw) : Tendsto (fun t : ℝ => a.put (-t)) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂a.μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖x‖) ?_ ?_ a.integrable.norm ?_
  · exact .of_forall fun t => (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (by linarith : -t - x ≤ -x) (neg_le_abs x)) (abs_nonneg x)
  · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (-x)] with t ht
    simp [show -t - x ≤ 0 by linarith]

lemma slaw_ui_const {ι : Type*} (a : SLaw) (l : Filter ι) : SLaw.UI (fun _ => a) l := by
  refine ⟨⟨a.mass, .of_forall fun _ => le_rfl⟩, fun ε hε => ?_⟩
  have hc := (slaw_call_tail a).eventually (gt_mem_nhds hε)
  have hp := (slaw_put_tail a).eventually (gt_mem_nhds hε)
  obtain ⟨t, ht1, ht2⟩ := (hc.and hp).exists
  exact ⟨t, .of_forall fun _ => ⟨ht1.le, ht2.le⟩⟩

lemma slaw_ui_congr {ι : Type*} {l : Filter ι} {f g : ι → SLaw}
    (h : SLaw.UI f l) (he : f =ᶠ[l] g) : SLaw.UI g l := by
  obtain ⟨⟨M, hM⟩, ht⟩ := h
  refine ⟨⟨M, (he.and hM).mono fun _ ⟨e, m⟩ => e ▸ m⟩, fun ε hε => ?_⟩
  obtain ⟨t, htm⟩ := ht ε hε
  exact ⟨t, (he.and htm).mono fun _ ⟨e, m⟩ => e ▸ m⟩

/-! ## `Sheet.Map` helpers -/

section MapHelpers
variable {C D : Sheet} (F : C.Map D)

lemma map_arr_id {X : C.Ob} (hx : F.Dom X) : F.arr X.id = (F.ob X).id := F.arr_id' X hx
lemma map_arr_add {f g : C.Arr} (hp : f.Par g) (hs : F.Dom f.src) (ht : F.Dom f.tgt) :
    F.arr (f + g) = F.arr f + F.arr g := F.arr_add' f g hp hs ht
lemma map_arr_comp {g f : C.Arr} (h : f.tgt = g.src) (hs : F.Dom f.src) (hm : F.Dom f.tgt)
    (ht : F.Dom g.tgt) : F.arr (Arr.comp g f) = Arr.comp (F.arr g) (F.arr f) :=
  F.arr_comp' g f h hs hm ht

lemma map_arr_zero {X Y : C.Ob} (hx : F.Dom X) (hy : F.Dom Y) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  have hadd : F.arr (X.zero Y) + F.arr (X.zero Y) = F.arr (X.zero Y) := by
    rw [← map_arr_add F (arr_par_refl _) hx hy, add_zero_arr]
  apply arr_ext (F.src_arr _) (F.tgt_arr _)
  intro v
  have e := arr_congr_apply hadd v
  rw [arr_add_apply (f := F.arr (X.zero Y)) (g := F.arr (X.zero Y)) (arr_par_refl _)] at e
  exact add_left_cancel (e.trans (add_zero (F.arr (X.zero Y) v)).symm)

lemma map_arr_neg {f : C.Arr} (hs : F.Dom f.src) (ht : F.Dom f.tgt) :
    F.arr (-f) = -F.arr f := by
  have hadd : F.arr f + F.arr (-f) = (F.arr f).src.zero (F.arr f).tgt := by
    rw [← map_arr_add F (g := -f) ⟨(src_neg f).symm, (tgt_neg f).symm⟩ hs ht,
        arr_add_neg, F.src_arr, F.tgt_arr, map_arr_zero F hs ht]
  apply arr_ext
    (by rw [src_neg, F.src_arr, F.src_arr, src_neg])
    (by rw [tgt_neg, F.tgt_arr, F.tgt_arr, tgt_neg])
  intro v
  have e := arr_congr_apply hadd v
  rw [arr_add_apply (f := F.arr f) (g := F.arr (-f))
        ⟨by rw [F.src_arr, F.src_arr, src_neg], by rw [F.tgt_arr, F.tgt_arr, tgt_neg]⟩,
      SheetAux.zero_apply] at e
  exact add_left_cancel (e.trans (add_neg_cancel (F.arr f v)).symm)

lemma map_arr_iso {f : C.Arr} (hi : f.Iso) (hs : F.Dom f.src) (ht : F.Dom f.tgt) :
    (F.arr f).Iso := by
  have e1 : Arr.comp (F.arr (inv f)) (F.arr f) = (F.ob f.src).id := by
    rw [← map_arr_comp F (by rw [src_inv f]) hs ht (by rw [tgt_inv f]; exact hs),
        iso_inv_comp hi, map_arr_id F hs]
  have e2 : Arr.comp (F.arr f) (F.arr (inv f)) = (F.ob f.tgt).id := by
    rw [← map_arr_comp F (by rw [tgt_inv f]) (by rw [src_inv f]; exact ht) (by rw [tgt_inv f]; exact hs) ht,
        iso_comp_inv hi, map_arr_id F ht]
  exact ⟨mono_iff.mpr fun x hx h0 => by
      have e := arr_congr_apply e1 x
      rw [comp_apply, h0, map_zero, id_apply (X := F.ob f.src) (F.src_arr f ▸ hx)] at e
      exact e.symm,
    epi_iff.mpr fun y hy => by
      have e := arr_congr_apply e2 y
      rw [comp_apply, id_apply (X := F.ob f.tgt) (F.tgt_arr f ▸ hy)] at e
      exact ⟨F.arr (inv f) y, by
        have h0 := D.tgt_rule (F.arr (inv f)).good y
        change (F.arr (inv f)) y ∈ (F.arr (inv f)).tgt.full at h0
        rwa [F.tgt_arr, tgt_inv f, ← F.src_arr f] at h0, e⟩⟩

lemma pp_bot [F.PP] : F.cut ⊥ = ⊥ := Map.PP.bot
lemma pp_sup [F.PP] (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V := Map.PP.sup U V
lemma pp_full [F.PP] (X : C.Ob) (h : F.Dom X) : F.cut X.full = (F.ob X).full := Map.PP.full X h
lemma pp_inf [F.PP] {X : C.Ob} (U V : C.Cut) (h : F.Dom X) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := Map.PP.inf U V h hu hv
lemma pp_map [F.PP] (f : C.Arr) (U : C.Cut) (hs : F.Dom f.src) (ht : F.Dom f.tgt) (hu : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) := Map.PP.map f U hs ht hu
lemma pp_comap [F.PP] (f : C.Arr) (U : C.Cut) (hs : F.Dom f.src) (ht : F.Dom f.tgt) (hu : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) := Map.PP.comap f U hs ht hu

lemma map_cut_mono [F.PP] {U V : C.Cut} (h : U ≤ V) : F.cut U ≤ F.cut V := by
  have e : F.cut V = F.cut U ⊔ F.cut V := by
    rw [← pp_sup F, sup_eq_right.mpr h]
  rw [e]; exact le_sup_left

lemma map_cut_le_full [F.PP] {X : C.Ob} {U : C.Cut} (hx : F.Dom X) (h : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full := by
  rw [← pp_full F X hx]; exact map_cut_mono F h

lemma link_cut_le_full [F.PP] (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := by
  unfold Map.Link.cut
  rw [← l.iso_on.tgt]
  exact map_le_full _ _

lemma link_cut_inf_src [F.PP] (l : F.Link) (U : C.Cut) :
    l.cut (U ⊓ l.src.full) = l.cut U := by
  unfold Map.Link.cut; rw [inf_assoc, inf_idem]

lemma link_cut_eq_of_le [F.PP] (l : F.Link) {U : C.Cut} (h : U ≤ l.src.full) :
    l.cut U = l.iso.map (F.cut U) := by
  unfold Map.Link.cut; rw [inf_eq_left.mpr h]

lemma link_arr_iso [F.PP] (l m : F.Link) {f : C.Arr} (hf : f.src = l.src) (ht : f.tgt = m.src) :
    Arr.comp (Arr.comp m.iso (Arr.comp (F.arr f) (inv l.iso))) l.iso =
      Arr.comp m.iso (F.arr f) := by
  rw [comp_assoc, comp_assoc, iso_inv_comp l.isIso, comp_id (by rw [F.src_arr, hf, l.iso_on.src])]

lemma map_arr_on_of_on {f : C.Arr} {X Y : C.Ob} (h : Arr.On f X Y) :
    Arr.On (F.arr f) (F.ob X) (F.ob Y) :=
  ⟨by rw [F.src_arr, h.src], by rw [F.tgt_arr, h.tgt]⟩

end MapHelpers

/-! ## `RadcomC09C10.UPLink` API -/

section UPLinkAPI
variable {ι : Type 1} {U : Ultrafilter ι} {C : ι → Sheet}
variable [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
variable [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength]
variable {up : UPBundle U C} {E : Sheet} {F : up.D.Map E} [F.Total] [F.PP]

private abbrev larr (l m : UPLink up F) (f : up.D.Arr) : E.Arr :=
  Arr.comp m.iso (Arr.comp (F.arr f) (inv l.iso))

lemma arr_inv_eq {C : Sheet} {f : C.Arr} (h : f.Iso) : f.inv = inv f := by
  have hu : ∃! g, g.On f.tgt f.src ∧ Arr.comp f g = f.tgt.id :=
    ⟨inv f, ⟨⟨src_inv f, tgt_inv f⟩, iso_comp_inv h⟩, fun g ⟨⟨_, ht⟩, hg⟩ => by
      have e1 : Arr.comp (inv f) (Arr.comp f g) = Arr.comp (inv f) f.tgt.id :=
        congrArg (Arr.comp (inv f)) hg
      rw [← comp_assoc, iso_inv_comp h, id_comp ht, comp_id (src_inv f)] at e1
      exact e1⟩
  have hcomp : Arr.comp f f.inv = f.tgt.id := Arr.pick_spec hu
  have e1 : Arr.comp (inv f) (Arr.comp f f.inv) = Arr.comp (inv f) f.tgt.id :=
    congrArg (Arr.comp (inv f)) hcomp
  rw [← comp_assoc, iso_inv_comp h, id_comp (Arr.tgt_inv f), comp_id (src_inv f)] at e1
  exact e1

lemma up_link_src_arr (l m : UPLink up F) (f : ∀ i, (C i).Arr) :
    (l.arr m f).src = l.tgt := by
  unfold UPLink.arr
  change l.iso.inv.src = l.tgt
  rw [Arr.src_inv, l.iso_on.tgt]

lemma up_link_tgt_arr (l m : UPLink up F) (f : ∀ i, (C i).Arr) :
    (l.arr m f).tgt = m.tgt := m.iso_on.tgt

lemma up_link_arr_congr (l m : UPLink up F) {f g : ∀ i, (C i).Arr}
    (he : ∀ᶠ i in (U : Filter ι), f i = g i) : l.arr m f = l.arr m g := by
  unfold UPLink.arr; rw [up.data.arr_congr he]

lemma up_link_arr_fits {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    (h : l.Arr m f a) : FitsArr U f :=
  fitsArr_of_on l.fits m.fits h.host

lemma up_link_arr_src {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    (h : l.Arr m f a) : a.src = l.tgt := by rw [← h.eq]; exact up_link_src_arr l m f

lemma up_link_arr_tgt {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    (h : l.Arr m f a) : a.tgt = m.tgt := by rw [← h.eq]; exact up_link_tgt_arr l m f

lemma up_link_arr_on_iff {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    (h : l.Arr m f a) : Arr.On a l.tgt m.tgt := ⟨up_link_arr_src h, up_link_arr_tgt h⟩

lemma up_link_arr_square {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    (h : l.Arr m f a) : Arr.comp a l.iso = Arr.comp m.iso (F.arr (up.data.arr f)) := by
  rw [← h.eq]; unfold UPLink.arr; rw [arr_inv_eq l.isIso]
  exact link_arr_iso F l.toLink m.toLink
    (d_arr_src up.data (h.host.mono fun _ hi => hi.src))
    (d_arr_tgt up.data (h.host.mono fun _ hi => hi.tgt))

lemma up_link_arr_of_square {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    (h : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (l.src i) (m.src i))
    (hs : a.src = l.tgt)
    (he : Arr.comp a l.iso = Arr.comp m.iso (F.arr (up.data.arr f))) :
    l.Arr m f a := by
  refine ⟨h, ?_⟩
  have h1 : Arr.comp (l.arr m f) l.iso = Arr.comp m.iso (F.arr (up.data.arr f)) := by
    unfold UPLink.arr; rw [arr_inv_eq l.isIso]
    exact link_arr_iso F l.toLink m.toLink
      (d_arr_src up.data (h.mono fun _ hi => hi.src))
      (d_arr_tgt up.data (h.mono fun _ hi => hi.tgt))
  apply l.isIso.2.cancel
  · rw [l.iso_on.tgt, up_link_src_arr]
  · rw [l.iso_on.tgt, hs]
  · exact h1.trans he.symm

lemma up_link_arr_id (l : UPLink up F) :
    l.Arr l (fun i => (l.src i).id) l.tgt.id := by
  refine up_link_arr_of_square (.of_forall fun _ => arr_on_id _) rfl ?_
  rw [id_comp l.iso_on.tgt, up.data.arr_id l.fits, map_arr_id F l.dom, comp_id l.iso_on.src]

lemma up_link_arr_zero (l m : UPLink up F) :
    l.Arr m (fun i => (l.src i).zero (m.src i)) (l.tgt.zero m.tgt) := by
  refine up_link_arr_of_square (.of_forall fun _ => arr_on_zero _ _) rfl ?_
  rw [zero_comp, d_arr_zero up.data l.fits m.fits, map_arr_zero F l.dom m.dom, comp_zero, l.iso_on.src, m.iso_on.tgt]

lemma up_link_arr_add {l m : UPLink up F} {f g : ∀ i, (C i).Arr} {a b : E.Arr}
    (h : l.Arr m f a) (k : l.Arr m g b) : l.Arr m (fun i => f i + g i) (a + b) := by
  have hp : (up.data.arr f).Par (up.data.arr g) :=
    ⟨by rw [d_arr_src up.data (h.host.mono fun _ hi => hi.src),
            d_arr_src up.data (k.host.mono fun _ hi => hi.src)],
     by rw [d_arr_tgt up.data (h.host.mono fun _ hi => hi.tgt),
            d_arr_tgt up.data (k.host.mono fun _ hi => hi.tgt)]⟩
  have hpa : a.Par b := ⟨(up_link_arr_src h).trans (up_link_arr_src k).symm,
    (up_link_arr_tgt h).trans (up_link_arr_tgt k).symm⟩
  refine up_link_arr_of_square ((h.host.and k.host).mono fun _ ⟨hf, _⟩ =>
    ⟨hf.src, hf.tgt⟩) (by change a.src = l.tgt; exact up_link_arr_src h) ?_
  rw [arr_add_comp hpa, up_link_arr_square h, up_link_arr_square k,
      up.data.arr_add (up_link_arr_fits h) (up_link_arr_fits k),
      map_arr_add F hp (Map.Total.all _) (Map.Total.all _),
      comp_add m.iso ⟨by rw [F.src_arr, F.src_arr, hp.src], by rw [F.tgt_arr, F.tgt_arr, hp.tgt]⟩]

lemma up_link_arr_neg {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    (h : l.Arr m f a) : l.Arr m (fun i => -f i) (-a) := by
  refine up_link_arr_of_square (h.host.mono fun _ hf => ⟨hf.src, hf.tgt⟩)
    (by change a.src = l.tgt; exact up_link_arr_src h) ?_
  rw [neg_comp, up_link_arr_square h, d_arr_neg up.data (up_link_arr_fits h),
      map_arr_neg F (Map.Total.all _) (Map.Total.all _), comp_neg]

lemma up_link_arr_comp {l m n : UPLink up F} {f g : ∀ i, (C i).Arr} {a b : E.Arr}
    (h : m.Arr n f a) (k : l.Arr m g b) :
    l.Arr n (fun i => Arr.comp (f i) (g i)) (Arr.comp a b) := by
  refine up_link_arr_of_square ((h.host.and k.host).mono fun _ ⟨hf, hg⟩ => ⟨hg.src, hf.tgt⟩)
    (by change b.src = l.tgt; exact up_link_arr_src k) ?_
  rw [comp_assoc, up_link_arr_square k, ← comp_assoc, up_link_arr_square h, comp_assoc,
      up.data.arr_comp (up_link_arr_fits h) (up_link_arr_fits k),
      map_arr_comp F (by rw [d_arr_tgt up.data (k.host.mono fun _ hi => hi.tgt),
                              d_arr_src up.data (h.host.mono fun _ hi => hi.src)])
        (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)]

end UPLinkAPI

section UPLinkCons
variable {ι : Type 1} {U : Ultrafilter ι} {C : ι → Sheet}
variable [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
variable [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength]

/-- Canonical zero `UPLink` (using `LengthPreserving` + `Ranked` cleanly). -/
def upLinkZeroLP {E : Sheet} [E.Length] [E.Ranked]
    (up : UPBundle U C) (F : up.D.Map E) [F.Total] [F.PP] [F.LengthPreserving] : UPLink up F where
  src _ := 0
  tgt := 0
  fits := up.fits_zero
  dom := Map.Total.all _
  iso := (F.ob (up.data.ob (fun _ => 0))).zero 0
  iso_on := ⟨rfl, rfl⟩
  isIso := by
    have h0 : (F.ob (up.data.ob (fun _ => 0))).full = ⊥ := by
      have hrk : (up.data.ob (fun _ => 0)).rk = 0 :=
        tendsto_nhds_unique (d_ob_rk up.data up.fits_zero)
          (tendsto_const_nhds.congr fun _ => by rw [Ob.rk, cut_full_zero, Cut.len_bot])
      have hflen : len (F.ob (up.data.ob (fun _ => 0))).full = 0 := by
        rw [← pp_full F _ (Map.Total.all _),
            Map.LengthPreserving.len_cut (F := F) (Map.Total.all _) le_rfl]
        exact hrk
      exact eq_of_len_eq bot_le (Cut.len_bot.trans hflen.symm) |>.symm
    refine ⟨mono_iff.mpr fun x hx _ => mem_bot_iff.mp (h0 ▸ hx),
      epi_iff.mpr fun y hy => ⟨0, zero_mem_cut _, (mem_bot_iff.mp (cut_full_zero ▸ hy)).symm⟩⟩

lemma upLinkZeroLP_isZero {E : Sheet} [E.Length] [E.Ranked]
    {up : UPBundle U C} {F : up.D.Map E} [F.Total] [F.PP] [F.LengthPreserving] :
    (upLinkZeroLP up F).IsZero := ⟨rfl, rfl⟩

/-- Canonical unit `UPLink`. -/
def upLinkOne {E : Sheet} [E.Tensor]
    (up : UPBundle U C) (F : up.D.Map E) [F.Total] [F.PP] [F.Sym] : UPLink up F where
  src _ := 1
  tgt := 1
  fits := up.fits_one
  dom := Map.Total.all _
  iso := F.unit
  iso_on := by rw [up.ob_one]; exact F.splits.unit_on
  isIso := F.splits.unit_iso

lemma upLinkOne_isOne {E : Sheet} [E.Tensor]
    {up : UPBundle U C} {F : up.D.Map E} [F.Total] [F.PP] [F.Sym] :
    (upLinkOne up F).IsOne := ⟨rfl, rfl, rfl⟩

end UPLinkCons

section UPLinkAPI
variable {ι : Type 1} {U : Ultrafilter ι} {C : ι → Sheet}
variable [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
variable [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength]
variable {up : UPBundle U C} {E : Sheet} {F : up.D.Map E} [F.Total] [F.PP]

/-- Direct sum of two `UPLink`s. -/
def upLinkPlus (l m : UPLink up F) : UPLink up F where
  src i := Ob.plus (l.src i) (m.src i)
  tgt := Ob.plus l.tgt m.tgt
  fits := up.fits_plus l.fits m.fits
  dom := Map.Total.all _
  iso := Arr.comp (HasPlus.plus l.iso m.iso)
    (Arr.pair (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i))))
              (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))))
  iso_on := by
    refine ⟨?_, ?_⟩
    · change (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).src =
        F.ob (up.data.ob (fun i => Ob.plus (l.src i) (m.src i)))
      rw [F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
    · change HasPlus.plus l.iso.tgt m.iso.tgt = HasPlus.plus l.tgt m.tgt
      rw [l.iso_on.tgt, m.iso_on.tgt]
  isIso := by
    let pf := F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))
    let pg := F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))
    let qf := F.arr (up.data.arr (fun i => (l.src i).inl (m.src i)))
    let qg := F.arr (up.data.arr (fun i => (l.src i).inr (m.src i)))
    let X := up.data.ob (fun i => Ob.plus (l.src i) (m.src i))
    have hpf : Arr.On pf (F.ob X) (F.ob (up.data.ob l.src)) :=
      ⟨by rw [F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)],
       by rw [F.tgt_arr, d_arr_tgt up.data (X := l.src) (.of_forall fun _ => rfl)]⟩
    have hpg : Arr.On pg (F.ob X) (F.ob (up.data.ob m.src)) :=
      ⟨by rw [F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)],
       by rw [F.tgt_arr, d_arr_tgt up.data (X := m.src) (.of_forall fun _ => rfl)]⟩
    have hqf : Arr.On qf (F.ob (up.data.ob l.src)) (F.ob X) :=
      ⟨by rw [F.src_arr, d_arr_src up.data (X := l.src) (.of_forall fun _ => rfl)],
       by rw [F.tgt_arr, d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]⟩
    have hqg : Arr.On qg (F.ob (up.data.ob m.src)) (F.ob X) :=
      ⟨by rw [F.src_arr, d_arr_src up.data (X := m.src) (.of_forall fun _ => rfl)],
       by rw [F.tgt_arr, d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]⟩
    have hs_eq : (up.data.arr (fun i => (l.src i).inl (m.src i))).tgt =
        (up.data.arr (fun i => (l.src i).fst (m.src i))).src := by
      rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
          d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
    have hs_eq2 : (up.data.arr (fun i => (l.src i).inl (m.src i))).tgt =
        (up.data.arr (fun i => (l.src i).snd (m.src i))).src := by
      rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
          d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
    have hs_eq3 : (up.data.arr (fun i => (l.src i).inr (m.src i))).tgt =
        (up.data.arr (fun i => (l.src i).fst (m.src i))).src := by
      rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
          d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
    have hs_eq4 : (up.data.arr (fun i => (l.src i).inr (m.src i))).tgt =
        (up.data.arr (fun i => (l.src i).snd (m.src i))).src := by
      rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
          d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
    have hs_eq5 : (up.data.arr (fun i => (l.src i).fst (m.src i))).tgt =
        (up.data.arr (fun i => (l.src i).inl (m.src i))).src := by
      rw [d_arr_tgt up.data (X := l.src) (.of_forall fun _ => rfl),
          d_arr_src up.data (X := l.src) (.of_forall fun _ => rfl)]
    have hs_eq6 : (up.data.arr (fun i => (l.src i).snd (m.src i))).tgt =
        (up.data.arr (fun i => (l.src i).inr (m.src i))).src := by
      rw [d_arr_tgt up.data (X := m.src) (.of_forall fun _ => rfl),
          d_arr_src up.data (X := m.src) (.of_forall fun _ => rfl)]
    have e1 : Arr.comp pf qf = (F.ob (up.data.ob l.src)).id := by
      rw [← map_arr_comp F hs_eq (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
          ← up.data.arr_comp (fits_fst l.fits m.fits) (fits_inl l.fits m.fits),
          show (fun i => Arr.comp ((l.src i).fst (m.src i)) ((l.src i).inl (m.src i))) =
            fun i => (l.src i).id from funext fun _ => fst_inl _ _,
          up.data.arr_id l.fits, map_arr_id F (Map.Total.all _)]
    have e2 : Arr.comp pg qf = (F.ob (up.data.ob l.src)).zero (F.ob (up.data.ob m.src)) := by
      rw [← map_arr_comp F hs_eq2 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
          ← up.data.arr_comp (fits_snd l.fits m.fits) (fits_inl l.fits m.fits),
          show (fun i => Arr.comp ((l.src i).snd (m.src i)) ((l.src i).inl (m.src i))) =
            fun i => (l.src i).zero (m.src i) from funext fun _ => snd_inl _ _,
          d_arr_zero up.data l.fits m.fits, map_arr_zero F (Map.Total.all _) (Map.Total.all _)]
    have e3 : Arr.comp pf qg = (F.ob (up.data.ob m.src)).zero (F.ob (up.data.ob l.src)) := by
      rw [← map_arr_comp F hs_eq3 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
          ← up.data.arr_comp (fits_fst l.fits m.fits) (fits_inr l.fits m.fits),
          show (fun i => Arr.comp ((l.src i).fst (m.src i)) ((l.src i).inr (m.src i))) =
            fun i => (m.src i).zero (l.src i) from funext fun _ => fst_inr _ _,
          d_arr_zero up.data m.fits l.fits, map_arr_zero F (Map.Total.all _) (Map.Total.all _)]
    have e4 : Arr.comp pg qg = (F.ob (up.data.ob m.src)).id := by
      rw [← map_arr_comp F hs_eq4 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
          ← up.data.arr_comp (fits_snd l.fits m.fits) (fits_inr l.fits m.fits),
          show (fun i => Arr.comp ((l.src i).snd (m.src i)) ((l.src i).inr (m.src i))) =
            fun i => (m.src i).id from funext fun _ => snd_inr _ _,
          up.data.arr_id m.fits, map_arr_id F (Map.Total.all _)]
    have esum : Arr.comp qf pf + Arr.comp qg pg = (F.ob X).id := by
      rw [← map_arr_comp F hs_eq5 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
          ← map_arr_comp F hs_eq6 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
          ← up.data.arr_comp (fits_inl l.fits m.fits) (fits_fst l.fits m.fits),
          ← up.data.arr_comp (fits_inr l.fits m.fits) (fits_snd l.fits m.fits),
          ← map_arr_add F ⟨by rw [d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
                                  d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)],
                           by rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
                                  d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]⟩
            (Map.Total.all _) (Map.Total.all _),
          ← up.data.arr_add (fitsArr_comp (fits_inl l.fits m.fits) (fits_fst l.fits m.fits))
            (fitsArr_comp (fits_inr l.fits m.fits) (fits_snd l.fits m.fits)),
          show (fun i => Arr.comp ((l.src i).inl (m.src i)) ((l.src i).fst (m.src i)) +
              Arr.comp ((l.src i).inr (m.src i)) ((l.src i).snd (m.src i))) =
            fun i => (Ob.plus (l.src i) (m.src i)).id from funext fun _ => inl_fst_add_inr_snd _ _,
          up.data.arr_id (up.fits_plus l.fits m.fits), map_arr_id F (Map.Total.all _)]
    have hp_iso : (Arr.pair pf pg).Iso := by
      have hi1 : Arr.comp (Arr.copair qf qg) (Arr.pair pf pg) = (F.ob X).id := by
        apply arr_ext hpf.src hqf.tgt
        intro z
        rw [comp_apply, copair_apply (hqf.tgt.trans hqg.tgt.symm),
            pair_apply (hpf.src.trans hpg.src.symm)]
        have hp1 : (qf.src.fst qg.src) ((pf.tgt.inl pg.tgt) (pf z) + (pf.tgt.inr pg.tgt) (pg z)) = pf z := by
          rw [hqf.src, hqg.src, ← hpf.tgt, ← hpg.tgt]
          exact (Sheet.fst_pair E pf.tgt pg.tgt (pf z) (pg z)).trans (E.pr_self pf.tgt (E.tgt_rule pf.good z))
        have hp2 : (qf.src.snd qg.src) ((pf.tgt.inl pg.tgt) (pf z) + (pf.tgt.inr pg.tgt) (pg z)) = pg z := by
          rw [hqf.src, hqg.src, ← hpf.tgt, ← hpg.tgt]
          exact (Sheet.snd_pair E pf.tgt pg.tgt (pf z) (pg z)).trans (E.pr_self pg.tgt (E.tgt_rule pg.good z))
        rw [hp1, hp2]
        have he := arr_congr_apply esum z
        rw [arr_add_apply (f := Arr.comp qf pf) (g := Arr.comp qg pg) ⟨hpf.src.trans hpg.src.symm, hqf.tgt.trans hqg.tgt.symm⟩] at he
        simpa only [comp_apply] using he
      have hi2 : Arr.comp (Arr.pair pf pg) (Arr.copair qf qg) = (HasPlus.plus pf.tgt pg.tgt).id := by
        have hsrc_cp : (Arr.copair qf qg).src = HasPlus.plus pf.tgt pg.tgt := by
          change HasPlus.plus qf.src qg.src = HasPlus.plus pf.tgt pg.tgt
          rw [hqf.src, hqg.src, hpf.tgt, hpg.tgt]
        refine tgt_plus_ext (X := pf.tgt) (Y := pg.tgt) hsrc_cp rfl rfl ?_ ?_
        · rw [← comp_assoc, SheetAux.fst_pair (hpf.src.trans hpg.src.symm),
              comp_id (f := pf.tgt.fst pg.tgt) (X := HasPlus.plus pf.tgt pg.tgt) rfl]
          refine src_plus_ext (X := pf.tgt) (Y := pg.tgt) (by rw [src_comp]; exact hsrc_cp) rfl rfl ?_ ?_
          · rw [comp_assoc, hpf.tgt, hpg.tgt, ← hqf.src, ← hqg.src,
                copair_inl (hqf.tgt.trans hqg.tgt.symm), e1, fst_inl, hqf.src]
          · rw [comp_assoc, hpf.tgt, hpg.tgt, ← hqf.src, ← hqg.src,
                copair_inr (hqf.tgt.trans hqg.tgt.symm), e3, fst_inr, hqf.src, hqg.src]
        · rw [← comp_assoc, SheetAux.snd_pair (hpf.src.trans hpg.src.symm),
              comp_id (f := pf.tgt.snd pg.tgt) (X := HasPlus.plus pf.tgt pg.tgt) rfl]
          refine src_plus_ext (X := pf.tgt) (Y := pg.tgt) (by rw [src_comp]; exact hsrc_cp) rfl rfl ?_ ?_
          · rw [comp_assoc, hpf.tgt, hpg.tgt, ← hqf.src, ← hqg.src,
                copair_inl (hqf.tgt.trans hqg.tgt.symm), e2, snd_inl, hqf.src, hqg.src]
          · rw [comp_assoc, hpf.tgt, hpg.tgt, ← hqf.src, ← hqg.src,
                copair_inr (hqf.tgt.trans hqg.tgt.symm), e4, snd_inr, hqg.src]
      exact ⟨mono_iff.mpr fun x hx h0 => by
          have e := arr_congr_apply hi1 x
          rw [comp_apply, h0, map_zero, id_apply (X := F.ob X) (hpf.src ▸ hx)] at e
          exact e.symm,
        epi_iff.mpr fun y hy => by
          have e := arr_congr_apply hi2 y
          rw [comp_apply, id_apply (X := HasPlus.plus pf.tgt pg.tgt) hy] at e
          exact ⟨(Arr.copair qf qg) y, by
            have h0 := E.tgt_rule (Arr.copair qf qg).good y
            change (Arr.copair qf qg) y ∈ qf.tgt.full at h0
            rwa [hqf.tgt, ← hpf.src] at h0, e⟩⟩
    have hplus_iso : (HasPlus.plus l.iso m.iso).Iso := by
      have hi1 : Arr.comp (HasPlus.plus (inv l.iso) (inv m.iso)) (HasPlus.plus l.iso m.iso) =
          (HasPlus.plus l.iso.src m.iso.src).id := by
        refine tgt_plus_ext (X := l.iso.src) (Y := m.iso.src) rfl (by
          change HasPlus.plus (inv l.iso).tgt (inv m.iso).tgt = _
          rw [tgt_inv l.iso, tgt_inv m.iso]) rfl ?_ ?_
        · rw [← comp_assoc,
              show l.iso.src.fst m.iso.src = (inv l.iso).tgt.fst (inv m.iso).tgt by rw [tgt_inv, tgt_inv],
              fst_plus (inv l.iso) (inv m.iso),
              show (inv l.iso).src.fst (inv m.iso).src = l.iso.tgt.fst m.iso.tgt by rw [src_inv, src_inv],
              comp_assoc, fst_plus l.iso m.iso, ← comp_assoc,
              iso_inv_comp l.isIso,
              id_comp (f := l.iso.src.fst m.iso.src) (X := l.iso.src) rfl,
              comp_id (f := (inv l.iso).tgt.fst (inv m.iso).tgt) (X := HasPlus.plus l.iso.src m.iso.src)
                (by change HasPlus.plus (inv l.iso).tgt (inv m.iso).tgt = _; rw [tgt_inv, tgt_inv]),
              tgt_inv l.iso, tgt_inv m.iso]
        · rw [← comp_assoc,
              show l.iso.src.snd m.iso.src = (inv l.iso).tgt.snd (inv m.iso).tgt by rw [tgt_inv, tgt_inv],
              snd_plus (inv l.iso) (inv m.iso),
              show (inv l.iso).src.snd (inv m.iso).src = l.iso.tgt.snd m.iso.tgt by rw [src_inv, src_inv],
              comp_assoc, snd_plus l.iso m.iso, ← comp_assoc,
              iso_inv_comp m.isIso,
              id_comp (f := l.iso.src.snd m.iso.src) (X := m.iso.src) rfl,
              comp_id (f := (inv l.iso).tgt.snd (inv m.iso).tgt) (X := HasPlus.plus l.iso.src m.iso.src)
                (by change HasPlus.plus (inv l.iso).tgt (inv m.iso).tgt = _; rw [tgt_inv, tgt_inv]),
              tgt_inv l.iso, tgt_inv m.iso]
      have hi2 : Arr.comp (HasPlus.plus l.iso m.iso) (HasPlus.plus (inv l.iso) (inv m.iso)) =
          (HasPlus.plus l.iso.tgt m.iso.tgt).id := by
        refine tgt_plus_ext (X := l.iso.tgt) (Y := m.iso.tgt) (by
          change HasPlus.plus (inv l.iso).src (inv m.iso).src = HasPlus.plus l.iso.tgt m.iso.tgt
          rw [src_inv l.iso, src_inv m.iso]) (by rfl) rfl ?_ ?_
        · rw [← comp_assoc, fst_plus l.iso m.iso, comp_assoc,
              show l.iso.src.fst m.iso.src = (inv l.iso).tgt.fst (inv m.iso).tgt by rw [tgt_inv, tgt_inv],
              fst_plus (inv l.iso) (inv m.iso), ← comp_assoc,
              iso_comp_inv l.isIso,
              id_comp (f := (inv l.iso).src.fst (inv m.iso).src) (X := l.iso.tgt) (src_inv l.iso),
              comp_id (f := l.iso.tgt.fst m.iso.tgt) (X := HasPlus.plus l.iso.tgt m.iso.tgt) rfl,
              src_inv l.iso, src_inv m.iso]
        · rw [← comp_assoc, snd_plus l.iso m.iso, comp_assoc,
              show l.iso.src.snd m.iso.src = (inv l.iso).tgt.snd (inv m.iso).tgt by rw [tgt_inv, tgt_inv],
              snd_plus (inv l.iso) (inv m.iso), ← comp_assoc,
              iso_comp_inv m.isIso,
              id_comp (f := (inv l.iso).src.snd (inv m.iso).src) (X := m.iso.tgt) (src_inv m.iso),
              comp_id (f := l.iso.tgt.snd m.iso.tgt) (X := HasPlus.plus l.iso.tgt m.iso.tgt) rfl,
              src_inv l.iso, src_inv m.iso]
      exact ⟨mono_iff.mpr fun x hx h0 => by
          have e := arr_congr_apply hi1 x
          rw [comp_apply, h0, map_zero, id_apply (X := HasPlus.plus l.iso.src m.iso.src) hx] at e
          exact e.symm,
        epi_iff.mpr fun y hy => by
          have e := arr_congr_apply hi2 y
          rw [comp_apply, id_apply (X := HasPlus.plus l.iso.tgt m.iso.tgt) hy] at e
          exact ⟨(HasPlus.plus (inv l.iso) (inv m.iso)) y, by
            have h0 := E.tgt_rule (HasPlus.plus (inv l.iso) (inv m.iso)).good y
            change _ ∈ (HasPlus.plus (inv l.iso).tgt (inv m.iso).tgt).full at h0
            rwa [tgt_inv l.iso, tgt_inv m.iso] at h0, e⟩⟩
    exact hplus_iso.comp hp_iso (by change HasPlus.plus pf.tgt pg.tgt = HasPlus.plus l.iso.src m.iso.src; rw [hpf.tgt, hpg.tgt, l.iso_on.src, m.iso_on.src])

lemma upLinkPlus_isPlus (l m : UPLink up F) : l.IsPlus m (upLinkPlus l m) := ⟨rfl, rfl, rfl⟩

/-- Tensor product of two `UPLink`s. -/
def upLinkMul [E.Tensor] [F.Sym] (l m : UPLink up F) : UPLink up F where
  src i := l.src i * m.src i
  tgt := l.tgt * m.tgt
  fits := up.fits_mul l.fits m.fits
  dom := Map.Total.all _
  iso := Arr.comp (l.iso * m.iso) (F.split (up.data.ob l.src) (up.data.ob m.src))
  iso_on := by
    refine ⟨by change (F.splits.split (up.data.ob l.src) (up.data.ob m.src)).src = _
               rw [(F.splits.split_on _ _).src, up.ob_mul l.fits m.fits],
      by change (l.iso * m.iso).tgt = _; rw [Tensor.tgt_mul, l.iso_on.tgt, m.iso_on.tgt]⟩
  isIso := by
    have hmul_iso : (l.iso * m.iso).Iso := by
      have hi1 : Arr.comp (inv l.iso * inv m.iso) (l.iso * m.iso) = (l.iso.src * m.iso.src).id := by
        rw [← Tensor.comp_mul_comp (by rw [src_inv l.iso]) (by rw [src_inv m.iso]),
            iso_inv_comp l.isIso, iso_inv_comp m.isIso, Tensor.id_mul]
      have hi2 : Arr.comp (l.iso * m.iso) (inv l.iso * inv m.iso) = (l.iso.tgt * m.iso.tgt).id := by
        rw [← Tensor.comp_mul_comp (by rw [tgt_inv l.iso]) (by rw [tgt_inv m.iso]),
            iso_comp_inv l.isIso, iso_comp_inv m.isIso, Tensor.id_mul]
      exact ⟨mono_iff.mpr fun x hx h0 => by
          have e := arr_congr_apply hi1 x
          have hx' : x ∈ (l.iso.src * m.iso.src).full := by rwa [← Tensor.src_mul (C := E)]
          rw [comp_apply, h0, map_zero, id_apply (X := l.iso.src * m.iso.src) hx'] at e
          exact e.symm,
        epi_iff.mpr fun y hy => by
          have e := arr_congr_apply hi2 y
          have hy' : y ∈ (l.iso.tgt * m.iso.tgt).full := by rwa [← Tensor.tgt_mul (C := E)]
          rw [comp_apply, id_apply (X := l.iso.tgt * m.iso.tgt) hy'] at e
          exact ⟨(inv l.iso * inv m.iso) y, by
            have h0 := E.tgt_rule (inv l.iso * inv m.iso).good y
            change _ ∈ (inv l.iso * inv m.iso).tgt.full at h0
            rwa [Tensor.tgt_mul, tgt_inv l.iso, tgt_inv m.iso, ← Tensor.src_mul] at h0, e⟩⟩
    exact hmul_iso.comp (F.splits.split_iso _ _ l.dom m.dom)
      (by change (F.splits.split (up.data.ob l.src) (up.data.ob m.src)).tgt = (l.iso * m.iso).src
          rw [(F.splits.split_on _ _).tgt, Tensor.src_mul, l.iso_on.src, m.iso_on.src])

lemma upLinkMul_isMul [E.Tensor] [F.Sym] (l m : UPLink up F) :
    l.IsMul m (upLinkMul l m) := ⟨rfl, rfl, rfl⟩

lemma up_link_arr_fst (l m : UPLink up F) :
    (upLinkPlus l m).Arr l (fun i => (l.src i).fst (m.src i)) (l.tgt.fst m.tgt) := by
  refine up_link_arr_of_square (.of_forall fun _ => arr_on_fst _ _) rfl ?_
  dsimp only [upLinkPlus]
  have htf : (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).tgt = F.ob (up.data.ob l.src) := by
    rw [F.tgt_arr, d_arr_tgt up.data (X := l.src) (.of_forall fun _ => rfl)]
  have htg : (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))).tgt = F.ob (up.data.ob m.src) := by
    rw [F.tgt_arr, d_arr_tgt up.data (X := m.src) (.of_forall fun _ => rfl)]
  have hsf : (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).src =
      (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))).src := by
    rw [F.src_arr, F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
        d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  rw [← comp_assoc, ← l.iso_on.tgt, ← m.iso_on.tgt, fst_plus, comp_assoc,
      l.iso_on.src, m.iso_on.src, ← htf, ← htg, SheetAux.fst_pair hsf]

lemma up_link_arr_snd (l m : UPLink up F) :
    (upLinkPlus l m).Arr m (fun i => (l.src i).snd (m.src i)) (l.tgt.snd m.tgt) := by
  refine up_link_arr_of_square (.of_forall fun _ => arr_on_snd _ _) rfl ?_
  dsimp only [upLinkPlus]
  have htf : (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).tgt = F.ob (up.data.ob l.src) := by
    rw [F.tgt_arr, d_arr_tgt up.data (X := l.src) (.of_forall fun _ => rfl)]
  have htg : (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))).tgt = F.ob (up.data.ob m.src) := by
    rw [F.tgt_arr, d_arr_tgt up.data (X := m.src) (.of_forall fun _ => rfl)]
  have hsf : (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).src =
      (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))).src := by
    rw [F.src_arr, F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
        d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  rw [← comp_assoc, ← l.iso_on.tgt, ← m.iso_on.tgt, snd_plus, comp_assoc,
      l.iso_on.src, m.iso_on.src, ← htf, ← htg, SheetAux.snd_pair hsf]

lemma up_link_arr_inl (l m : UPLink up F) :
    l.Arr (upLinkPlus l m) (fun i => (l.src i).inl (m.src i)) (l.tgt.inl m.tgt) := by
  refine up_link_arr_of_square (.of_forall fun _ => arr_on_inl _ _) rfl ?_
  dsimp only [upLinkPlus]
  have hsf : (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).src =
      F.ob (up.data.ob (fun i => Ob.plus (l.src i) (m.src i))) := by
    rw [F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  have hsg : (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))).src =
      F.ob (up.data.ob (fun i => Ob.plus (l.src i) (m.src i))) := by
    rw [F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  have htf : (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).tgt = F.ob (up.data.ob l.src) := by
    rw [F.tgt_arr, d_arr_tgt up.data (X := l.src) (.of_forall fun _ => rfl)]
  have htg : (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))).tgt = F.ob (up.data.ob m.src) := by
    rw [F.tgt_arr, d_arr_tgt up.data (X := m.src) (.of_forall fun _ => rfl)]
  have hc1 : (up.data.arr (fun i => (l.src i).inl (m.src i))).tgt =
      (up.data.arr (fun i => (l.src i).fst (m.src i))).src := by
    rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
        d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  have hc2 : (up.data.arr (fun i => (l.src i).inl (m.src i))).tgt =
      (up.data.arr (fun i => (l.src i).snd (m.src i))).src := by
    rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
        d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  refine tgt_plus_ext (X := l.tgt) (Y := m.tgt) (by
      rw [src_comp, src_comp, l.iso_on.src, F.src_arr, d_arr_src up.data (X := l.src) (.of_forall fun _ => rfl)])
    rfl (by change HasPlus.plus l.iso.tgt m.iso.tgt = _; rw [l.iso_on.tgt, m.iso_on.tgt]) ?_ ?_
  · rw [← comp_assoc, fst_inl, id_comp l.iso_on.tgt,
        ← comp_assoc, ← comp_assoc, ← l.iso_on.tgt, ← m.iso_on.tgt, fst_plus,
        comp_assoc l.iso, l.iso_on.src, m.iso_on.src, ← htf, ← htg, SheetAux.fst_pair (hsf.trans hsg.symm),
        comp_assoc, ← map_arr_comp F hc1 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
        ← up.data.arr_comp (fits_fst l.fits m.fits) (fits_inl l.fits m.fits),
        show (fun i => Arr.comp ((l.src i).fst (m.src i)) ((l.src i).inl (m.src i))) =
          fun i => (l.src i).id from funext fun _ => fst_inl _ _,
        up.data.arr_id l.fits, map_arr_id F l.dom, comp_id l.iso_on.src]
  · rw [← comp_assoc, snd_inl, zero_comp,
        ← comp_assoc, ← comp_assoc, ← l.iso_on.tgt, ← m.iso_on.tgt, snd_plus,
        comp_assoc m.iso, l.iso_on.src, m.iso_on.src, ← htf, ← htg, SheetAux.snd_pair (hsf.trans hsg.symm),
        comp_assoc, ← map_arr_comp F hc2 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
        ← up.data.arr_comp (fits_snd l.fits m.fits) (fits_inl l.fits m.fits),
        show (fun i => Arr.comp ((l.src i).snd (m.src i)) ((l.src i).inl (m.src i))) =
          fun i => (l.src i).zero (m.src i) from funext fun _ => snd_inl _ _,
        d_arr_zero up.data l.fits m.fits, map_arr_zero F l.dom m.dom, comp_zero, htf, m.iso_on.tgt]

lemma up_link_arr_inr (l m : UPLink up F) :
    m.Arr (upLinkPlus l m) (fun i => (l.src i).inr (m.src i)) (l.tgt.inr m.tgt) := by
  refine up_link_arr_of_square (.of_forall fun _ => arr_on_inr _ _) rfl ?_
  dsimp only [upLinkPlus]
  have hsf : (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).src =
      F.ob (up.data.ob (fun i => Ob.plus (l.src i) (m.src i))) := by
    rw [F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  have hsg : (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))).src =
      F.ob (up.data.ob (fun i => Ob.plus (l.src i) (m.src i))) := by
    rw [F.src_arr, d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  have htf : (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))).tgt = F.ob (up.data.ob l.src) := by
    rw [F.tgt_arr, d_arr_tgt up.data (X := l.src) (.of_forall fun _ => rfl)]
  have htg : (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))).tgt = F.ob (up.data.ob m.src) := by
    rw [F.tgt_arr, d_arr_tgt up.data (X := m.src) (.of_forall fun _ => rfl)]
  have hc1 : (up.data.arr (fun i => (l.src i).inr (m.src i))).tgt =
      (up.data.arr (fun i => (l.src i).fst (m.src i))).src := by
    rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
        d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  have hc2 : (up.data.arr (fun i => (l.src i).inr (m.src i))).tgt =
      (up.data.arr (fun i => (l.src i).snd (m.src i))).src := by
    rw [d_arr_tgt up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl),
        d_arr_src up.data (X := fun i => Ob.plus (l.src i) (m.src i)) (.of_forall fun _ => rfl)]
  refine tgt_plus_ext (X := l.tgt) (Y := m.tgt) (by
      rw [src_comp, src_comp, m.iso_on.src, F.src_arr, d_arr_src up.data (X := m.src) (.of_forall fun _ => rfl)])
    rfl (by change HasPlus.plus l.iso.tgt m.iso.tgt = _; rw [l.iso_on.tgt, m.iso_on.tgt]) ?_ ?_
  · rw [← comp_assoc, fst_inr, zero_comp,
        ← comp_assoc, ← comp_assoc, ← l.iso_on.tgt, ← m.iso_on.tgt, fst_plus,
        comp_assoc l.iso, l.iso_on.src, m.iso_on.src, ← htf, ← htg, SheetAux.fst_pair (hsf.trans hsg.symm),
        comp_assoc, ← map_arr_comp F hc1 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
        ← up.data.arr_comp (fits_fst l.fits m.fits) (fits_inr l.fits m.fits),
        show (fun i => Arr.comp ((l.src i).fst (m.src i)) ((l.src i).inr (m.src i))) =
          fun i => (m.src i).zero (l.src i) from funext fun _ => fst_inr _ _,
        d_arr_zero up.data m.fits l.fits, map_arr_zero F m.dom l.dom, comp_zero, htg, l.iso_on.tgt]
  · rw [← comp_assoc, snd_inr, id_comp m.iso_on.tgt,
        ← comp_assoc, ← comp_assoc, ← l.iso_on.tgt, ← m.iso_on.tgt, snd_plus,
        comp_assoc m.iso, l.iso_on.src, m.iso_on.src, ← htf, ← htg, SheetAux.snd_pair (hsf.trans hsg.symm),
        comp_assoc, ← map_arr_comp F hc2 (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
        ← up.data.arr_comp (fits_snd l.fits m.fits) (fits_inr l.fits m.fits),
        show (fun i => Arr.comp ((l.src i).snd (m.src i)) ((l.src i).inr (m.src i))) =
          fun i => (m.src i).id from funext fun _ => snd_inr _ _,
        up.data.arr_id m.fits, map_arr_id F m.dom, comp_id m.iso_on.src]

lemma up_link_arr_mul [E.Tensor] [F.Sym] {l m n p : UPLink up F}
    {f g : ∀ i, (C i).Arr} {a b : E.Arr}
    (h : l.Arr n f a) (k : m.Arr p g b) :
    (upLinkMul l m).Arr (upLinkMul n p) (fun i => f i * g i) (a * b) := by
  refine up_link_arr_of_square ((h.host.and k.host).mono fun i ⟨hf, hg⟩ =>
    ⟨by change (f i * g i).src = _; rw [Tensor.src_mul, hf.src, hg.src]; rfl,
     by change (f i * g i).tgt = _; rw [Tensor.tgt_mul, hf.tgt, hg.tgt]; rfl⟩)
    (by change (a * b).src = _; rw [Tensor.src_mul, up_link_arr_src h, up_link_arr_src k]; rfl) ?_
  dsimp only [upLinkMul]
  have hnat := Map.Sym.natural (F := F) (up.data.arr f) (up.data.arr g)
    (Map.Total.all _) (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)
  rw [d_arr_src up.data (h.host.mono fun _ hi => hi.src),
      d_arr_src up.data (k.host.mono fun _ hi => hi.src),
      d_arr_tgt up.data (h.host.mono fun _ hi => hi.tgt),
      d_arr_tgt up.data (k.host.mono fun _ hi => hi.tgt)] at hnat
  rw [← comp_assoc, ← Tensor.comp_mul_comp (l.iso_on.tgt.trans (up_link_arr_src h).symm)
                                            (m.iso_on.tgt.trans (up_link_arr_src k).symm),
      up_link_arr_square h, up_link_arr_square k,
      Tensor.comp_mul_comp (by rw [F.tgt_arr, d_arr_tgt up.data (h.host.mono fun _ hi => hi.tgt), n.iso_on.src])
                           (by rw [F.tgt_arr, d_arr_tgt up.data (k.host.mono fun _ hi => hi.tgt), p.iso_on.src]),
      comp_assoc (n.iso * p.iso),
      show Arr.comp (F.arr (up.data.arr f) * F.arr (up.data.arr g)) (F.split (up.data.ob l.src) (up.data.ob m.src)) =
        Arr.comp (F.split (up.data.ob n.src) (up.data.ob p.src)) (F.arr (up.data.arr f * up.data.arr g)) from hnat,
      ← up.arr_mul (up_link_arr_fits h) (up_link_arr_fits k), ← comp_assoc]

lemma up_link_arr_swap [E.Tensor] [F.Sym]
    (hswap : ∀ X Y : ∀ i, (C i).Ob, Fits U X → Fits U Y →
      up.data.arr (fun i => (X i).swap (Y i)) = (up.data.ob X).swap (up.data.ob Y))
    (l m : UPLink up F) :
    (upLinkMul l m).Arr (upLinkMul m l) (fun i => (l.src i).swap (m.src i)) (l.tgt.swap m.tgt) := by
  refine up_link_arr_of_square (.of_forall fun _ => Tensor.braid_on _ _) (Tensor.braid_on _ _).src ?_
  dsimp only [upLinkMul]
  have hsw := Map.Sym.swap (F := F) (up.data.ob l.src) (up.data.ob m.src) l.dom m.dom
  rw [← comp_assoc, ← l.iso_on.tgt, ← m.iso_on.tgt,
      show l.iso.tgt.swap m.iso.tgt = Tensor.braid l.iso.tgt m.iso.tgt from rfl,
      Tensor.braid_nat l.iso m.iso,
      comp_assoc (m.iso * l.iso), l.iso_on.src, m.iso_on.src,
      show Arr.comp (Tensor.braid (F.ob (up.data.ob l.src)) (F.ob (up.data.ob m.src)))
        (F.split (up.data.ob l.src) (up.data.ob m.src)) =
        Arr.comp (F.split (up.data.ob m.src) (up.data.ob l.src))
          (F.arr ((up.data.ob l.src).swap (up.data.ob m.src))) from hsw,
      hswap l.src m.src l.fits m.fits, ← comp_assoc]

/-! ## `UPLink.Cut` API -/

lemma up_link_cut_self (l : UPLink up F) {A : ∀ i, (C i).Cut}
    (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full) : l.Cut A (l.cut A) := ⟨ha, rfl⟩

lemma up_link_cut_unique {l : UPLink up F} {A : ∀ i, (C i).Cut} {u v : E.Cut}
    (h : l.Cut A u) (k : l.Cut A v) : u = v := h.eq.symm.trans k.eq

lemma up_link_cut_congr {l : UPLink up F} {A B : ∀ i, (C i).Cut} {u : E.Cut}
    (h : l.Cut A u) (he : ∀ᶠ i in (U : Filter ι), A i = B i) : l.Cut B u :=
  ⟨(h.host.and he).mono fun _ ⟨ha, e⟩ => e ▸ ha, by
    rw [← h.eq]; unfold UPLink.cut
    exact congrArg _ (up.data.cut_congr (he.mono fun _ e => by rw [e]))⟩

lemma up_link_cut_le_full {l : UPLink up F} {A : ∀ i, (C i).Cut} {u : E.Cut}
    (h : l.Cut A u) : u ≤ l.tgt.full := h.eq ▸ link_cut_le_full F l.toLink _

lemma up_link_cut_eq_transport {l : UPLink up F} {A : ∀ i, (C i).Cut} {u : E.Cut}
    (h : l.Cut A u) : l.toLink.cut (up.data.cut A) = u := by
  rw [← h.eq]; unfold UPLink.cut
  have ha : FitsCut U A := fits_cut l.fits h.host
  rw [up.data.cut_inf ha (fits_full l.fits), up.data.cut_full l.fits]
  exact (link_cut_inf_src F l.toLink _).symm

lemma up_link_cut_of {l : UPLink up F} {A : ∀ i, (C i).Cut} {u : E.Cut}
    (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full)
    (he : l.toLink.cut (up.data.cut A) = u) : l.Cut A u := by
  refine ⟨ha, ?_⟩
  unfold UPLink.cut
  have hfa : FitsCut U A := fits_cut l.fits ha
  rw [up.data.cut_inf hfa (fits_full l.fits), up.data.cut_full l.fits]
  exact (link_cut_inf_src F l.toLink _).trans he

lemma up_link_cut_full (l : UPLink up F) :
    l.Cut (fun i => (l.src i).full) l.tgt.full :=
  up_link_cut_of (.of_forall fun _ => le_rfl) (by
    rw [up.data.cut_full l.fits, link_cut_eq_of_le F l.toLink (show (up.data.ob l.src).full ≤ l.toLink.src.full from le_rfl)]
    dsimp only [UPLink.toLink]
    rw [pp_full F _ l.dom, ← l.iso_on.src, show l.iso.map l.iso.src.full = l.iso.im from rfl,
        l.isIso.2.im, l.iso_on.tgt])

lemma up_link_cut_bot (l : UPLink up F) : l.Cut (fun _ => ⊥) ⊥ :=
  up_link_cut_of (.of_forall fun _ => bot_le) (by
    rw [up.data.cut_bot, link_cut_eq_of_le F l.toLink bot_le, pp_bot F, SheetAux.map_bot])

lemma up_link_cut_sup {l : UPLink up F} {A B : ∀ i, (C i).Cut} {u v : E.Cut}
    (h : l.Cut A u) (k : l.Cut B v) : l.Cut (fun i => A i ⊔ B i) (u ⊔ v) :=
  up_link_cut_of ((h.host.and k.host).mono fun _ ⟨h1, h2⟩ => sup_le h1 h2) (by
    have h1 : up.data.cut A ≤ (up.data.ob l.src).full := d_cut_le up.data l.fits h.host
    have h2 : up.data.cut B ≤ (up.data.ob l.src).full := d_cut_le up.data l.fits k.host
    have eu : l.iso.map (F.cut (up.data.cut A)) = u :=
      (link_cut_eq_of_le F l.toLink h1).symm.trans (up_link_cut_eq_transport h)
    have ev : l.iso.map (F.cut (up.data.cut B)) = v :=
      (link_cut_eq_of_le F l.toLink h2).symm.trans (up_link_cut_eq_transport k)
    rw [up.data.cut_sup (fits_cut l.fits h.host) (fits_cut l.fits k.host),
        link_cut_eq_of_le F l.toLink (sup_le h1 h2)]
    dsimp only [UPLink.toLink]
    rw [pp_sup F, SheetAux.map_sup, eu, ev])

lemma up_link_cut_inf {l : UPLink up F} {A B : ∀ i, (C i).Cut} {u v : E.Cut}
    (h : l.Cut A u) (k : l.Cut B v) : l.Cut (fun i => A i ⊓ B i) (u ⊓ v) :=
  up_link_cut_of (h.host.mono fun _ h1 => inf_le_left.trans h1) (by
    have h1 : up.data.cut A ≤ (up.data.ob l.src).full := d_cut_le up.data l.fits h.host
    have h2 : up.data.cut B ≤ (up.data.ob l.src).full := d_cut_le up.data l.fits k.host
    have eu : l.iso.map (F.cut (up.data.cut A)) = u :=
      (link_cut_eq_of_le F l.toLink h1).symm.trans (up_link_cut_eq_transport h)
    have ev : l.iso.map (F.cut (up.data.cut B)) = v :=
      (link_cut_eq_of_le F l.toLink h2).symm.trans (up_link_cut_eq_transport k)
    rw [up.data.cut_inf (fits_cut l.fits h.host) (fits_cut l.fits k.host),
        link_cut_eq_of_le F l.toLink (inf_le_left.trans h1)]
    dsimp only [UPLink.toLink]
    rw [pp_inf F _ _ l.dom h1 h2, l.isIso.1.map_inf, eu, ev])

lemma up_link_arr_map {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    {A : ∀ i, (C i).Cut} {u : E.Cut} (p : l.Arr m f a) (h : l.Cut A u) :
    m.Cut (fun i => (f i).map (A i)) (a.map u) :=
  up_link_cut_of (p.host.mono fun _ hf => by rw [← hf.tgt]; exact map_le_full _ _) (by
    have hA : up.data.cut A ≤ (up.data.ob l.src).full := d_cut_le up.data l.fits h.host
    have hs : (up.data.arr f).src = up.data.ob l.src := d_arr_src up.data (p.host.mono fun _ hf => hf.src)
    have ht : (up.data.arr f).tgt = up.data.ob m.src := d_arr_tgt up.data (p.host.mono fun _ hf => hf.tgt)
    have eu : l.iso.map (F.cut (up.data.cut A)) = u :=
      (link_cut_eq_of_le F l.toLink hA).symm.trans (up_link_cut_eq_transport h)
    rw [up.data.cut_map (up_link_arr_fits p) (fits_cut l.fits h.host),
        link_cut_eq_of_le F m.toLink (show (up.data.arr f).map (up.data.cut A) ≤ (up.data.ob m.src).full by
          rw [← ht]; exact map_le_full _ _)]
    dsimp only [UPLink.toLink]
    rw [pp_map F _ _ (Map.Total.all _) (Map.Total.all _) (by rw [hs]; exact hA),
        ← map_comp, ← up_link_arr_square p, map_comp, eu])

lemma up_link_arr_comap {l m : UPLink up F} {f : ∀ i, (C i).Arr} {a : E.Arr}
    {A : ∀ i, (C i).Cut} {u : E.Cut} (p : l.Arr m f a) (h : m.Cut A u) :
    l.Cut (fun i => (f i).comap (A i)) (a.comap u) :=
  up_link_cut_of (p.host.mono fun _ hf => by rw [← hf.src]; exact comap_le_full _ _) (by
    have hA : up.data.cut A ≤ (up.data.ob m.src).full := d_cut_le up.data m.fits h.host
    have hs : (up.data.arr f).src = up.data.ob l.src := d_arr_src up.data (p.host.mono fun _ hf => hf.src)
    have ht : (up.data.arr f).tgt = up.data.ob m.src := d_arr_tgt up.data (p.host.mono fun _ hf => hf.tgt)
    have eu : m.iso.map (F.cut (up.data.cut A)) = u :=
      (link_cut_eq_of_le F m.toLink hA).symm.trans (up_link_cut_eq_transport h)
    rw [up.data.cut_comap (up_link_arr_fits p) (fits_cut m.fits h.host),
        link_cut_eq_of_le F l.toLink (show (up.data.arr f).comap (up.data.cut A) ≤ (up.data.ob l.src).full by
          rw [← hs]; exact comap_le_full _ _)]
    dsimp only [UPLink.toLink]
    rw [pp_comap F _ _ (Map.Total.all _) (Map.Total.all _) (by rw [ht]; exact hA),
        ← iso_comap_inv_eq_map l.isIso, ← comap_comp (by rw [tgt_inv l.iso, l.iso_on.src, ← hs, ← F.src_arr])]
    rw [show Arr.comp (F.arr (up.data.arr f)) (inv l.iso) = Arr.comp (inv m.iso) a by
      rw [← p.eq]; unfold UPLink.arr; rw [arr_inv_eq l.isIso, ← comp_assoc, iso_inv_comp m.isIso,
          id_comp (by change (F.arr (up.data.arr f)).tgt = m.iso.src; rw [F.tgt_arr, ht, m.iso_on.src])]]
    rw [comap_comp (by rw [src_inv m.iso, m.iso_on.tgt, ← up_link_arr_tgt p]),
        iso_comap_inv_eq_map m.isIso, eu])

lemma up_link_cut_mul [E.Tensor] [E.Rectangle] [F.Sym] [F.Rect]
    {l m : UPLink up F} {A B : ∀ i, (C i).Cut} {u v : E.Cut}
    (h : l.Cut A u) (k : m.Cut B v) :
    (upLinkMul l m).Cut (fun i => A i * B i) (u * v) :=
  up_link_cut_of ((h.host.and k.host).mono fun _ ⟨h1, h2⟩ => cut_mul_le_full h1 h2) (by
    have hA : up.data.cut A ≤ (up.data.ob l.src).full := d_cut_le up.data l.fits h.host
    have hB : up.data.cut B ≤ (up.data.ob m.src).full := d_cut_le up.data m.fits k.host
    have hAB : up.data.cut A * up.data.cut B ≤ (up.data.ob l.src * up.data.ob m.src).full :=
      cut_mul_le_full hA hB
    rw [up.cut_mul (fits_cut l.fits h.host) (fits_cut m.fits k.host),
        link_cut_eq_of_le F (upLinkMul l m).toLink (by
          change _ ≤ (up.data.ob (fun i => l.src i * m.src i)).full
          rw [up.ob_mul l.fits m.fits]; exact hAB)]
    change (Arr.comp (l.iso * m.iso) (F.split _ _)).map (F.cut (up.data.cut A * up.data.cut B)) = u * v
    rw [map_comp, Map.Rect.split_cut (F := F) _ _ l.dom m.dom _ _ hA hB,
        Rectangle.map_mul (by rw [l.iso_on.src]; exact map_cut_le_full F l.dom hA)
                          (by rw [m.iso_on.src]; exact map_cut_le_full F m.dom hB),
        ← up_link_cut_eq_transport h, ← up_link_cut_eq_transport k,
        link_cut_eq_of_le F l.toLink hA, link_cut_eq_of_le F m.toLink hB]; rfl)

lemma up_link_cut_surj_all [F.CutSurj] (l : UPLink up F) {u : E.Cut} (hu : u ≤ l.tgt.full) :
    ∃ A, (∀ i, A i ≤ (l.src i).full) ∧ l.Cut A u := by
  have hv : (inv l.iso).map u ≤ (F.ob (up.data.ob l.src)).full := by
    rw [← l.iso_on.src, ← tgt_inv l.iso]; exact map_le_full _ _
  obtain ⟨q, hq, eq⟩ := Map.CutSurj.cut_surj (F := F) (up.data.ob l.src) l.dom _ hv
  obtain ⟨A, hA, rfl⟩ := d_cut_lift_on up.data l.fits hq
  refine ⟨A, hA, up_link_cut_of (.of_forall hA) ?_⟩
  rw [link_cut_eq_of_le F l.toLink hq, eq]
  dsimp only [UPLink.toLink]
  rw [iso_map_inv_eq_comap l.isIso, Arr.map_comap, l.isIso.2.im,
      inf_eq_right.mpr (l.iso_on.tgt.symm ▸ hu)]

lemma up_link_tgt_surjective [F.EssSurj] (Y : E.Ob) : ∃ l : UPLink up F, l.tgt = Y := by
  obtain ⟨lk, hlk⟩ := Map.EssSurj.ess_surj (F := F) Y
  obtain ⟨X, hx, hX⟩ := up.data.ob_lift lk.src
  exact ⟨⟨X, lk.tgt, hx, hX ▸ lk.dom, lk.iso, hX ▸ lk.iso_on, lk.isIso⟩, hlk⟩

variable [E.Length] [F.LengthPreserving]

lemma up_link_cut_len {l : UPLink up F} {A : ∀ i, (C i).Cut} {u : E.Cut} (h : l.Cut A u) :
    Tendsto (fun i => len (A i)) U (𝓝 (len u)) := by
  have hA : up.data.cut A ≤ (up.data.ob l.src).full := d_cut_le up.data l.fits h.host
  have hlen : len u = len (up.data.cut A) := by
    rw [← up_link_cut_eq_transport h, link_cut_eq_of_le F l.toLink hA]
    dsimp only [UPLink.toLink]
    rw [Arr.Mono.len_map l.isIso.1 (by rw [l.iso_on.src]; exact map_cut_le_full F l.dom hA),
        Map.LengthPreserving.len_cut (F := F) l.dom hA]
  rw [hlen]
  exact up.data.cut_len (fits_cut l.fits h.host)

lemma up_link_cut_gap {l : UPLink up F} {A B : ∀ i, (C i).Cut} {u v : E.Cut}
    (h : l.Cut A u) (k : l.Cut B v) :
    Tendsto (fun i => len (A i ⊔ B i) - len (B i)) U (𝓝 (len (u ⊔ v) - len v)) :=
  (up_link_cut_len (up_link_cut_sup h k)).sub (up_link_cut_len k)

lemma up_link_rk (l : UPLink up F) : Tendsto (fun i => (l.src i).rk) U (𝓝 l.tgt.rk) :=
  up_link_cut_len (up_link_cut_full l)

/-! ## `SpectBound.limit` -/

lemma spectCut_limit [E.Tensor] [E.Rectangle] [F.Sym] [F.Rect] {n : ℕ}
    {D : ∀ i, (C i).Cut} {K : ∀ i, Fin n → (C i).Cut} {d : E.Cut} {k : Fin n → E.Cut}
    (t p x : UPLink up F)
    (hd : (upLinkMul t p).Cut D d) (hk : ∀ j, t.Cut (fun i => K i j) (k j))
    {M : ∀ i, (C i).Cut} {Z : ∀ i, Fin n → (C i).Cut} {m : E.Cut} {z : Fin n → E.Cut}
    (hm : (upLinkMul p x).Cut M m) (hz : ∀ j, (upLinkMul p x).Cut (fun i => Z i j) (z j)) :
    (upLinkMul (upLinkMul t p) x).Cut
      (fun i => Spect.spectCut (t.src i) (p.src i) (D i) (K i) (x.src i) (M i) (Z i))
      (Spect.spectCut t.tgt p.tgt d k x.tgt m z) := by
  have tF := up_link_cut_full t
  unfold Spect.spectCut
  have hmul_eq : ∀ {A : ∀ i, (C i).Cut} {u : E.Cut},
      (upLinkMul t (upLinkMul p x)).Cut A u → (upLinkMul (upLinkMul t p) x).Cut A u := by
    intro A u h
    refine ⟨h.host.mono fun i hi => by
      change A i ≤ (t.src i * p.src i * x.src i).full; rwa [mul_assoc], ?_⟩
    have he := up_link_cut_eq_transport h
    refine (up_link_cut_of (h.host.mono fun i hi => by
      change A i ≤ (t.src i * p.src i * x.src i).full; rwa [mul_assoc]) ?_).eq
    have ht1 : up.data.cut A ≤ ((up.data.ob t.src * up.data.ob p.src) * up.data.ob x.src).full := by
      have h0 : up.data.cut A ≤ (up.data.ob (fun i => t.src i * (p.src i * x.src i))).full :=
        d_cut_le up.data (upLinkMul t (upLinkMul p x)).fits h.host
      rw [show (fun i => t.src i * (p.src i * x.src i)) = fun i => t.src i * (upLinkMul p x).src i from rfl,
          up.ob_mul t.fits (upLinkMul p x).fits,
          show (upLinkMul p x).src = fun i => p.src i * x.src i from rfl,
          up.ob_mul p.fits x.fits, ← mul_assoc] at h0
      exact h0
    have ht1' : up.data.cut A ≤ (up.data.ob t.src * (up.data.ob p.src * up.data.ob x.src)).full := by
      rwa [← mul_assoc]
    have hsplit : Arr.comp (F.split (up.data.ob t.src) (up.data.ob p.src) * (F.ob (up.data.ob x.src)).id)
        (F.split (up.data.ob t.src * up.data.ob p.src) (up.data.ob x.src)) =
      Arr.comp ((F.ob (up.data.ob t.src)).id * F.split (up.data.ob p.src) (up.data.ob x.src))
        (F.split (up.data.ob t.src) (up.data.ob p.src * up.data.ob x.src)) :=
      F.splits.split_assoc _ _ _ t.dom p.dom x.dom
    have hlink_eq : (upLinkMul (upLinkMul t p) x).iso =
        (upLinkMul t (upLinkMul p x)).iso := by
      dsimp only [upLinkMul]
      rw [up.ob_mul t.fits p.fits, up.ob_mul p.fits x.fits]
      rw [show Arr.comp (Arr.comp (t.iso * p.iso) (F.split (up.data.ob t.src) (up.data.ob p.src)) * x.iso)
            (F.split (up.data.ob t.src * up.data.ob p.src) (up.data.ob x.src)) =
          Arr.comp ((t.iso * p.iso * x.iso))
            (Arr.comp (F.split (up.data.ob t.src) (up.data.ob p.src) * (F.ob (up.data.ob x.src)).id)
              (F.split (up.data.ob t.src * up.data.ob p.src) (up.data.ob x.src))) by
        rw [← comp_assoc, ← Tensor.comp_mul_comp
              (by change (F.splits.split _ _).tgt = (t.iso * p.iso).src
                  rw [(F.splits.split_on _ _).tgt, Tensor.src_mul, t.iso_on.src, p.iso_on.src])
              (show (F.ob (up.data.ob x.src)).id.tgt = x.iso.src from x.iso_on.src.symm),
            comp_id x.iso_on.src]]
      rw [hsplit, mul_assoc t.iso p.iso x.iso, ← comp_assoc (t.iso * (p.iso * x.iso)),
          ← Tensor.comp_mul_comp
            (show (F.ob (up.data.ob t.src)).id.tgt = t.iso.src from t.iso_on.src.symm)
            (by change (F.splits.split _ _).tgt = (p.iso * x.iso).src
                rw [(F.splits.split_on _ _).tgt, Tensor.src_mul, p.iso_on.src, x.iso_on.src]),
          comp_id t.iso_on.src]
    rw [← he]
    exact by
      rw [link_cut_eq_of_le F (upLinkMul (upLinkMul t p) x).toLink (by
            change _ ≤ (up.data.ob (fun i => t.src i * p.src i * x.src i)).full
            rw [show (fun i => t.src i * p.src i * x.src i) = fun i => (upLinkMul t p).src i * x.src i from rfl,
                up.ob_mul (upLinkMul t p).fits x.fits,
                show (upLinkMul t p).src = fun i => t.src i * p.src i from rfl,
                up.ob_mul t.fits p.fits]; exact ht1),
          link_cut_eq_of_le F (upLinkMul t (upLinkMul p x)).toLink (by
            change _ ≤ (up.data.ob (fun i => t.src i * (p.src i * x.src i))).full
            rw [show (fun i => t.src i * (p.src i * x.src i)) = fun i => t.src i * (upLinkMul p x).src i from rfl,
                up.ob_mul t.fits (upLinkMul p x).fits,
                show (upLinkMul p x).src = fun i => p.src i * x.src i from rfl,
                up.ob_mul p.fits x.fits]; exact ht1')]
      dsimp only [UPLink.toLink]
      rw [hlink_eq]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.fold_empty]
    exact up_link_cut_inf (up_link_cut_mul hd (up_link_cut_full x)) (hmul_eq (up_link_cut_mul tF hm))
  | cons j _ _ ih =>
    simp only [Finset.fold_cons]
    refine up_link_cut_inf ?_ ih
    exact up_link_cut_sup
      (up_link_cut_mul (hk j) (up_link_cut_full (upLinkMul p x)) |> hmul_eq)
      (hmul_eq (up_link_cut_mul tF (hz j)))

lemma spectBound_limit [E.Tensor] [E.Rectangle] [F.Sym] [F.Rect] [F.CutSurj] [F.EssSurj] {n : ℕ}
    {D : ∀ i, (C i).Cut} {K K' : ∀ i, Fin n → (C i).Cut}
    {d : E.Cut} {k k' : Fin n → E.Cut}
    (t p : UPLink up F)
    (hd : (upLinkMul t p).Cut D d)
    (hk : ∀ j, t.Cut (fun i => K i j) (k j))
    (hk' : ∀ j, t.Cut (fun i => K' i j) (k' j))
    {R : ι → ℝ} {r : ℝ} (hr : Tendsto R (U : Filter ι) (𝓝 r))
    (h : ∀ᶠ i in (U : Filter ι),
      Spect.SpectBound (t.src i) (p.src i) (D i) (K i) (K' i) (R i)) :
    Spect.SpectBound t.tgt p.tgt d k k' r := by
  refine ⟨up_link_cut_le_full hd, fun j => up_link_cut_le_full (hk j),
    fun j => up_link_cut_le_full (hk' j), fun X => ?_⟩
  obtain ⟨x, rfl⟩ := up_link_tgt_surjective (up := up) (F := F) X
  intro m z mle zle
  obtain ⟨M, Mle, hm⟩ := up_link_cut_surj_all (upLinkMul p x) mle
  choose Z Zle hz using fun j => up_link_cut_surj_all (upLinkMul p x) (zle j)
  let ZZ := fun i j => Z j i
  have h1 := up_link_cut_len (spectCut_limit t p x (Z := ZZ) hd hk hm hz)
  have h2 := up_link_cut_len (spectCut_limit t p x (Z := ZZ) hd hk' hm hz)
  exact le_of_tendsto_of_tendsto (h1.sub h2).abs (hr.mul (up_link_rk x)) (h.mono fun i hi =>
    hi.bound (x.src i) (M i) (ZZ i) (Mle i) (fun j => Zle j i))

/-! ## `DegRelax` convergence helpers -/

lemma degRelax_tendsto_H [E.Length] [F.LengthPreserving]
    {l : UPLink up F} {d : ∀ i, Deg (C i).Cut ℝ} {D : Deg E.Cut ℝ}
    (hrel : DegRelax U l.Cut d D)
    (hD_ne : ∃ x, D.Reg x)
    (hD_bdd : ∃ c, ∀ x, D.Reg x → D.deg x ≤ c)
    (hD_le : ∀ x, D.Reg x → x ≤ l.tgt.full)
    (hd_le : ∀ᶠ i in (U : Filter ι), ∀ x, (d i).Reg x → x ≤ (l.src i).full)
    {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).H (ts i)) U (𝓝 (D.H t)) := by
  have hrank : Tendsto (fun i => (l.src i).rk) U (𝓝 l.tgt.rk) := up_link_rk l
  have hD_bdd_score : BddAbove (D.score t '' {x | D.Reg x}) := by
    obtain ⟨c, hc⟩ := hD_bdd
    refine ⟨c + |t| * l.tgt.rk, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hlen : 0 ≤ len x ∧ len x ≤ l.tgt.rk := ⟨Cut.len_nonneg x, len_mono (hD_le x hx)⟩
    have hmul : -t * len x ≤ |t| * l.tgt.rk :=
      (mul_le_mul_of_nonneg_right (neg_le_abs t) hlen.1).trans
        (mul_le_mul_of_nonneg_left hlen.2 (abs_nonneg t))
    unfold Deg.score; linarith [hc x hx]
  have hd_feas : ∀ᶠ i in (U : Filter ι),
      (∃ x, (d i).Reg x) ∧ BddAbove ((d i).score (ts i) '' {x | (d i).Reg x}) := by
    obtain ⟨x₀, hx₀⟩ := hD_ne
    obtain ⟨xs₀, hxs₀⟩ := hrel.upper hx₀
    obtain ⟨C0, hC0⟩ := hrel.bdd
    filter_upwards [hxs₀.ev, hC0, hd_le] with i hxi hci hlei
    refine ⟨⟨xs₀ i, hxi⟩, ⟨C0 + |ts i| * (l.src i).rk, ?_⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    have hlen : 0 ≤ len x ∧ len x ≤ (l.src i).rk := ⟨Cut.len_nonneg x, len_mono (hlei x hx)⟩
    have hmul : -ts i * len x ≤ |ts i| * (l.src i).rk :=
      (mul_le_mul_of_nonneg_right (neg_le_abs _) hlen.1).trans
        (mul_le_mul_of_nonneg_left hlen.2 (abs_nonneg _))
    unfold Deg.score; linarith [hci hx]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨x₀, hx₀⟩ := hD_ne
    obtain ⟨_, ⟨x, hx, rfl⟩, hbx⟩ := (lt_csSup_iff hD_bdd_score ⟨D.score t x₀, x₀, hx₀, rfl⟩).mp hb
    obtain ⟨xs, hxs⟩ := hrel.upper hx
    have hsc : Tendsto (fun i => (d i).score (ts i) (xs i)) U (𝓝 (D.score t x)) :=
      hxs.lim.sub (ht.mul (up_link_cut_len hxs.rep))
    filter_upwards [hsc.eventually (lt_mem_nhds hbx), hxs.ev, hd_feas] with i hlt hreg ⟨_, hbdd⟩
    exact hlt.trans_le (le_csSup hbdd ⟨xs i, hreg, rfl⟩)
  · intro c hc
    obtain ⟨b, hDb, hbc⟩ := exists_between hc
    by_contra hnot
    have hge : ∀ᶠ i in (U : Filter ι), c ≤ (d i).H (ts i) :=
      (Ultrafilter.eventually_not.mpr hnot).mono fun _ h => not_lt.mp h
    have hex : ∀ᶠ i in (U : Filter ι), ∃ x, (d i).Reg x ∧ b < (d i).score (ts i) x := by
      filter_upwards [hd_feas, hge] with i ⟨⟨x₀, hx₀⟩, hbdd⟩ hci
      obtain ⟨_, ⟨x, hx, rfl⟩, hbx⟩ :=
        (lt_csSup_iff hbdd ⟨(d i).score (ts i) x₀, x₀, hx₀, rfl⟩).mp (hbc.trans_le hci)
      exact ⟨x, hx, hbx⟩
    let xs (i : ι) := Classical.epsilon fun x => (d i).Reg x ∧ b < (d i).score (ts i) x
    have hxs : ∀ᶠ i in (U : Filter ι), (d i).Reg (xs i) ∧ b < (d i).score (ts i) (xs i) :=
      hex.mono fun _ hi => Classical.epsilon_spec hi
    have hcut : l.Cut xs (l.cut xs) :=
      up_link_cut_self l ((hd_le.and hxs).mono fun _ ⟨hl, hx, _⟩ => hl _ hx)
    have hlen_lim : Tendsto (fun i => len (xs i)) U (𝓝 (len (l.cut xs))) := up_link_cut_len hcut
    obtain ⟨C0, hC0⟩ := hrel.bdd
    let lo := b - |t| * l.tgt.rk - 1
    have hmem : ∀ᶠ i in (U : Filter ι), (d i).deg (xs i) ∈ Set.Icc lo C0 := by
      have htb : Tendsto (fun i => ts i * len (xs i)) U (𝓝 (t * len (l.cut xs))) := ht.mul hlen_lim
      have hlb : lo < b + t * len (l.cut xs) := by
        have hlen0 := Cut.len_nonneg (l.cut xs)
        have hlen1 := len_mono (up_link_cut_le_full hcut)
        have h1 : |t| * len (l.cut xs) ≤ |t| * l.tgt.rk :=
          mul_le_mul_of_nonneg_left hlen1 (abs_nonneg t)
        have h2 : -|t| * len (l.cut xs) ≤ t * len (l.cut xs) :=
          mul_le_mul_of_nonneg_right (neg_abs_le t) hlen0
        dsimp only [lo]; linarith
      filter_upwards [hC0, hxs, htb.eventually (lt_mem_nhds (show lo - b < t * len (l.cut xs) by linarith))] with i hc ⟨hr, hsc⟩ htl
      refine ⟨?_, hc hr⟩
      unfold Deg.score at hsc; linarith
    obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := lo) (b := C0)).ultrafilter_le_nhds
      (U.map fun i => (d i).deg (xs i)) (le_principal_iff.mpr hmem)
    have hs' : Tendsto (fun i => (d i).deg (xs i)) U (𝓝 s) := hs
    obtain ⟨hregx, hsle⟩ := hrel.lower hcut (hxs.mono fun _ hi => hi.1) hs'
    have hble : b ≤ s - t * len (l.cut xs) :=
      ge_of_tendsto (hs'.sub (ht.mul hlen_lim)) (hxs.mono fun _ hi => hi.2.le)
    have hscle : D.score t (l.cut xs) ≤ D.H t := le_csSup hD_bdd_score ⟨l.cut xs, hregx, rfl⟩
    unfold Deg.score at hscle
    linarith

lemma degRelax_tendsto_P [E.Length] [F.LengthPreserving] {n : ℕ}
    {l : UPLink up F} {d : ∀ i, Deg (C i).Cut ℝ} {D : Deg E.Cut ℝ}
    (hrel : DegRelax U l.Cut d D)
    (hD_ne : ∃ x, D.Reg x)
    (hD_bdd : ∃ c, ∀ x, D.Reg x → D.deg x ≤ c)
    (hD_le : ∀ x, D.Reg x → x ≤ l.tgt.full)
    (hd_le : ∀ᶠ i in (U : Filter ι), ∀ x, (d i).Reg x → x ≤ (l.src i).full)
    {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    {K : ∀ i, Fin n → (C i).Cut} {k : Fin n → E.Cut}
    (hK : ∀ j, l.Cut (fun i => K i j) (k j))
    {ts : ι → ℝ} {t : ℝ} (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).P ⟨w, K i⟩ (ts i)) U (𝓝 (D.P ⟨w, k⟩ t)) := by
  have hloss_lim : ∀ {xs x}, l.Cut xs x →
      Tendsto (fun i => (⟨w, K i⟩ : Pens (Fin n) (C i).Cut).loss (xs i)) U
        (𝓝 ((⟨w, k⟩ : Pens (Fin n) E.Cut).loss x)) := by
    intro xs x hx
    unfold Pens.loss
    have hsum : ∀ (s : Finset (Fin n)),
        Tendsto (fun i => ∑ j ∈ s, w j * (len (xs i) - len (xs i ⊓ K i j))) U
          (𝓝 (∑ j ∈ s, w j * (len x - len (x ⊓ k j)))) := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp [tendsto_const_nhds]
      | cons j s hj ih =>
        simpa only [Finset.sum_cons] using
          (tendsto_const_nhds.mul ((up_link_cut_len hx).sub (up_link_cut_len (up_link_cut_inf hx (hK j))))).add ih
    exact hsum Finset.univ
  have hloss_nonneg : ∀ i x, 0 ≤ (⟨w, K i⟩ : Pens (Fin n) (C i).Cut).loss x := fun i x =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (len_mono inf_le_left))
  have hrel' : DegRelax U l.Cut (fun i => (d i).penalize ⟨w, K i⟩) (D.penalize ⟨w, k⟩) := {
    bdd := by
      obtain ⟨C0, hC0⟩ := hrel.bdd
      exact ⟨C0, hC0.mono fun i hi x hx => (sub_le_self _ (hloss_nonneg i x)).trans (hi hx)⟩
    lower := fun {xs x s} hx hev hlim => by
      have hdeg : Tendsto (fun i => (d i).deg (xs i)) U
          (𝓝 (s + (⟨w, k⟩ : Pens (Fin n) E.Cut).loss x)) := by
        simpa [Deg.penalize] using hlim.add (hloss_lim hx)
      obtain ⟨hreg, hle⟩ := hrel.lower hx hev hdeg
      exact ⟨hreg, by change s ≤ D.deg x - _; linarith⟩
    upper := fun {x} hx => by
      obtain ⟨xs, hxs⟩ := hrel.upper hx
      exact ⟨xs, hxs.rep, hxs.reg, hxs.ev, hxs.lim.sub (hloss_lim hxs.rep)⟩
  }
  have hD_bdd' : ∃ c, ∀ x, (D.penalize ⟨w, k⟩).Reg x → (D.penalize ⟨w, k⟩).deg x ≤ c := by
    obtain ⟨c, hc⟩ := hD_bdd
    refine ⟨c, fun x hx => (sub_le_self _ ?_).trans (hc x hx)⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (len_mono inf_le_left))
  exact degRelax_tendsto_H hrel' hD_ne hD_bdd' hD_le hd_le ht.neg

lemma degRelax_tendsto_pinCost [E.Length] [F.LengthPreserving]
    {l : UPLink up F} {d : ∀ i, Deg (C i).Cut ℝ} {D : Deg E.Cut ℝ}
    (hrel : DegRelax U l.Cut d D)
    (hD_ne : ∃ x, D.Reg x)
    (hD_bdd : ∃ c, ∀ x, D.Reg x → D.deg x ≤ c)
    (hD_le : ∀ x, D.Reg x → x ≤ l.tgt.full)
    (hd_le : ∀ᶠ i in (U : Filter ι), ∀ x, (d i).Reg x → x ≤ (l.src i).full)
    {xs : ∀ i, (C i).Cut} {x : E.Cut} (hx : l.Cut xs x)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => (d i).pinCost (xs i) t t) U (𝓝 (D.pinCost x t t)) := by
  have hP : Tendsto (fun i => (d i).P (Pens.single (t + t) (xs i)) t) U
      (𝓝 (D.P (Pens.single (t + t) x) t)) := by
    have heq_i (i : ι) : (d i).P (Pens.single (t + t) (xs i)) t =
        (d i).P ⟨fun _ : Fin 1 => t + t, fun _ => xs i⟩ t := by
      unfold Deg.P Deg.penalize Deg.H Deg.score Pens.loss
      rfl
    have heq_d : D.P (Pens.single (t + t) x) t =
        D.P ⟨fun _ : Fin 1 => t + t, fun _ => x⟩ t := by
      unfold Deg.P Deg.penalize Deg.H Deg.score Pens.loss
      rfl
    simp_rw [heq_i, heq_d]
    exact degRelax_tendsto_P hrel hD_ne hD_bdd hD_le hd_le (fun _ => by linarith)
      (fun _ => hx) tendsto_const_nhds
  exact (tendsto_const_nhds.mul (up_link_cut_len hx)).sub hP

end UPLinkAPI

end Conjectures.Bsd.MegaSatPageCompactness.Links
