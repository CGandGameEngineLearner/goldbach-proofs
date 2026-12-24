import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step7

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- Cat.Maps.Trans
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map.Trans

open Ob Arr
variable {C D E : Sheet}
variable {F G H : C.Map D} {η : F.Trans G} {θ : G.Trans H}
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

section
variable (η : F.Trans G)

theorem ext {α β : F.Trans G} (h : ∀ X, α.app X = β.app X) : α = β := by
  have := funext h
  cases α; cases β; congr

@[simp] theorem src_app (X) : (η.app X).src = F.ob X := (η.on X).src
@[simp] theorem tgt_app (X) : (η.app X).tgt = G.ob X := (η.on X).tgt

theorem natural (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (Arr.comp (G.arr f)  (η.app f.src)) = (Arr.comp (η.app f.tgt)  (F.arr f)) := η.natural' f d e

theorem natural_on (h : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp (G.arr f)  (η.app X)) = (Arr.comp (η.app Y)  (F.arr f)) := by
  (focus (rewrite [← h.src, ← h.tgt, natural]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff h))) d; exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff h))) e; with_reducible rfl))

theorem natural_src (h : f.src = X) (d : F.Dom X) (e : F.Dom f.tgt) :
    (Arr.comp (G.arr f)  (η.app X)) = (Arr.comp (η.app f.tgt)  (F.arr f)) := by subst X; (focus (rewrite [natural]; rotate_left; exact d; exact e; with_reducible rfl))

theorem natural_tgt (h : f.tgt = Y) (d : F.Dom f.src) (e : F.Dom Y) :
    (Arr.comp (G.arr f)  (η.app f.src)) = (Arr.comp (η.app Y)  (F.arr f)) := by subst Y; (focus (rewrite [natural]; rotate_left; exact d; exact e; with_reducible rfl))

theorem addator_app (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp (G.addator X Y)  (η.app ((HasPlus.plus (X)  (Y))))) =
      (Arr.comp (((HasPlus.plus (η.app X)  (η.app Y))))  (F.addator X Y)) := by
  apply tgt_plus_ext (X := G.ob X) (Y := G.ob Y) (by exact Eq.trans (tgt_comp (addator G X Y) (app η (HasPlus.plus X Y))) (tgt_addator G X Y)) (by exact Eq.trans (tgt_comp (HasPlus.plus (app η X) (app η Y)) (addator F X Y)) (Eq.trans (tgt_plus (app η X) (app η Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt (app η Y))) (tgt_app η X)) (congrArg (fun x => HasPlus.plus (ob G X) x) (tgt_app η Y)))))
  · (focus (rewrite [← comp_assoc, fst_addator, η.natural_on (by exact Iff.mpr on_iff ⟨src_fst X Y, tgt_fst X Y⟩ : (Arr.On (X.fst Y)  (_)  (X))),
      ← comp_assoc ((G.ob X).fst _), fst_plus, comp_assoc, src_app, src_app, fst_addator]; rotate_left; exact tgt_app η X; exact tgt_app η Y; exact dom_plus F d e; exact d; with_reducible rfl))
  · (focus (rewrite [← comp_assoc, snd_addator, η.natural_on (by exact Iff.mpr on_iff ⟨src_snd X Y, tgt_snd X Y⟩ : (Arr.On (X.snd Y)  (_)  (Y))),
      ← comp_assoc ((G.ob X).snd _), snd_plus, comp_assoc, src_app, src_app, snd_addator]; rotate_left; exact tgt_app η X; exact tgt_app η Y; exact dom_plus F d e; exact e; with_reducible rfl))

def IsId : Prop := ∀ X, F.Dom X → η.app X = (F.ob X).id

def Respects [F.PP] [G.PP] : Prop :=
  ∀ X, F.Dom X → ∀ U, U ≤ X.full → (η.app X).map (F.cut U) = G.cut U
end

theorem IsIso.iso_app (h : η.IsIso) (d : F.Dom X) : (η.app X).Iso := h X d

section
variable [F.PP] [G.PP]

theorem Pres.map_cut_le (h : η.Pres) (d : F.Dom X) (u : U ≤ X.full) :
    (η.app X).map (F.cut U) ≤ G.cut U := h X d U u
theorem Respects.map_cut (h : η.Respects) (d : F.Dom X) (u : U ≤ X.full) :
    (η.app X).map (F.cut U) = G.cut U := h X d U u
theorem Respects.pres (h : η.Respects) : η.Pres := fun X d U u => (h X d U u).le

variable [C.Reg] [F.ClosedSub]

theorem pres (η : F.Trans G) : η.Pres := by
  intro X d U u
  have e := η.dom d
  have k := η.dom (F.dom_sub d U)
  (focus (rewrite [← im_incl u, cut_im, cut_im, ← im_comp, ← natural_tgt]; rotate_left; (focus (rename_i auxH1 _; exact tgt_incl X U)); (focus (rename_i auxH1 auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); exact d; (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (src_incl X U)) k)); (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_incl X U)) e)); (focus (rename_i auxH1 auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d))))
  exact im_comp_le_im ..

theorem respects (epi : ∀ X, F.Dom X → (η.app X).Epi) : η.Respects := by
  intro X d U u
  have e := η.dom d
  have k := η.dom (F.dom_sub d U)
  (focus (rewrite [← im_incl u, cut_im, cut_im, ← im_comp, ← natural_tgt, (epi _ _).im_comp]; rotate_left; (focus (rename_i auxH1 _; exact Eq.trans (Eq.trans (tgt_app η (src (Ob.incl X U))) (congrArg (fun x => G.5 x) (src_incl X U))) (Eq.symm (Eq.trans (src_arr G (Ob.incl X U)) (congrArg (fun x => G.5 x) (src_incl X U)))))); (focus (rename_i auxH1 auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); (focus (rename_i auxH1 _; exact tgt_incl X U)); (focus (rename_i auxH1 auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); exact d; (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (src_incl X U)) k)); (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_incl X U)) e)); (focus (rename_i auxH1 auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)); with_reducible rfl))

theorem IsIso.respects (h : η.IsIso) : η.Respects :=
  Trans.respects (fun X d => (h X d).epi)

end

section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] [F.StrictMul] [G.StrictMul]

theorem Monoidal.app_one (h : η.Monoidal) : η.app 1 = 1 := by
  have := h.unit
  rwa [unit_eq_one, unit_eq_one, ← id_one, id_comp (by (focus (rename_i auxH5 auxH4 _ auxH2 _ auxH0; exact Eq.trans (tgt_app η 1) (ob_one G)))), id_one] at this

theorem Monoidal.app_mul (h : η.Monoidal) (d : F.Dom X) (e : F.Dom Y) :
    η.app (X * Y) = η.app X * η.app Y := by
  have k := h.split X Y d e
  have := η.dom d
  have := η.dom e
  (focus (rewrite [split_id, split_id, id_comp, comp_id] at k; rotate_left; (focus (rename_i auxH5 _ _ _ _ _; exact Eq.trans (src_mul (app η X) (app η Y)) (Eq.trans (congrArg (fun x => x * src (app η Y)) (src_app η X)) (congrArg (fun x => ob F X * x) (src_app η Y))))); (focus (rename_i auxH6 auxH5 _ auxH3 _ auxH1 auxH0; exact Eq.trans (tgt_app η (X * Y)) (ob_mul G auxH0 this))); exact d; exact e; (focus (rename_i auxH0; exact auxH0)); exact this))
  exact k

theorem monoidal_of_strict (one : η.app 1 = 1)
    (mul : ∀ X Y, F.Dom X → F.Dom Y → η.app (X * Y) = η.app X * η.app Y) :
    η.Monoidal where
  unit := by (focus (rewrite [unit_eq_one, unit_eq_one, one, ← id_one, id_comp]; rotate_left; (focus (rename_i auxH4 _ _ _ _; exact tgt_id 1)); with_reducible rfl))
  split X Y d e := by
    have := η.dom d
    have := η.dom e
    (focus (rewrite [split_id, split_id, id_comp, comp_id, mul]; rotate_left; exact d; exact e; (focus (rename_i auxH5 _ _ _ _ _; exact Eq.trans (src_mul (app η X) (app η Y)) (Eq.trans (congrArg (fun x => x * src (app η Y)) (src_app η X)) (congrArg (fun x => ob F X * x) (src_app η Y))))); (focus (rename_i auxH6 auxH5 _ auxH3 _ auxH1 auxH0; exact Eq.trans (tgt_app η (X * Y)) (ob_mul G auxH0 this))); exact d; exact e; (focus (rename_i auxH0; exact auxH0)); exact this; with_reducible rfl))

end

namespace IsId

theorem app (h : η.IsId) (d : F.Dom X) : η.app X = (F.ob X).id := h X d

theorem ob (h : η.IsId) (d : F.Dom X) : F.ob X = G.ob X := by
  rw [← tgt_app η, h.app d, tgt_id]

theorem app' (h : η.IsId) (d : F.Dom X) : η.app X = (G.ob X).id := by
  rw [h.app d, h.ob d]

theorem isIso (h : η.IsId) : η.IsIso := fun X d => by rw [h.app d]; exact iso_id (Map.ob F X)

theorem arr (h : η.IsId) (d : F.Dom f.src) (e : F.Dom f.tgt) : F.arr f = G.arr f := by
  have w := η.natural d e
  (focus (rewrite [h.app' d, h.app e, comp_id, id_comp] at w; rotate_left; exact tgt_arr F f; exact src_arr G f))
  exact w.symm

section
variable [F.PP] [G.PP]

theorem respects (h : η.IsId)
    (cut : ∀ X, F.Dom X → ∀ U, U ≤ X.full → F.cut U = G.cut U) : η.Respects :=
  fun X d U u => by (focus (rewrite [h.app, Ob.map_id, inf_eq_left.mpr, cut X]; rotate_left; exact d; exact u; (focus (rename_i auxH1 _; exact cut_le_full F d u)); exact d; with_reducible rfl))

theorem cut (h : η.IsId) (r : η.Respects) (d : F.Dom X) (u : U ≤ X.full) :
    F.cut U = G.cut U := by
  (focus (rewrite [← r.map_cut d u, h.app, Ob.map_id, inf_eq_left.mpr]; rotate_left; (focus (rename_i auxH1 _; exact cut_le_full F d u)); exact d; with_reducible rfl))
end

section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym]

theorem monoidal (h : η.IsId) (unit : F.unit = G.unit)
    (split : ∀ X Y, F.Dom X → F.Dom Y → F.split X Y = G.split X Y) : η.Monoidal where
  unit := by (focus (rewrite [h.app', comp_id, unit]; rotate_left; (focus (rename_i auxH3 auxH2 _ auxH0; exact src_unit G)); (focus (rename_i auxH3 auxH2 auxH1 _; exact dom_one F)); with_reducible rfl))
  split _ _ _ _ := by (focus (rewrite [h.app', h.app, h.app, comp_id, ← Ob.id_mul, id_comp, split]; rotate_left; (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH7 auxH6 auxH5 _ auxH3 auxH2 _ _; exact tgt_split F auxH3 auxH2)); (focus (rename_i auxH7 auxH6 _ auxH4 auxH3 auxH2 _ _; exact src_split G auxH3 auxH2)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH7 auxH6 auxH5 _ auxH3 auxH2 auxH1 auxH0; exact dom_mul F auxH1 auxH0)); with_reducible rfl))

theorem monoidal_strict [F.StrictMul] [G.StrictMul] (h : η.IsId) : η.Monoidal :=
  monoidal_of_strict (by (focus (rewrite [h.app, ob_one, id_one]; rotate_left; (focus (rename_i auxH5 auxH4 auxH3 _ _ _; exact dom_one F)); with_reducible rfl)))
    (by intros; (focus (rewrite [h.app, h.app, h.app, ob_mul, Ob.id_mul]; rotate_left; (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH9 auxH8 auxH7 _ _ _ auxH3 auxH2 auxH1 auxH0; exact dom_mul F auxH1 auxH0)); with_reducible rfl)))

theorem unit (h : η.IsId) (m : η.Monoidal) : F.unit = G.unit := by
  (focus (rewrite [← m.unit, h.app', comp_id]; rotate_left; (focus (rename_i auxH3 auxH2 _ auxH0; exact src_unit G)); (focus (rename_i auxH3 auxH2 auxH1 _; exact dom_one F)); with_reducible rfl))
theorem split (h : η.IsId) (m : η.Monoidal) (d : F.Dom X) (e : F.Dom Y) :
    F.split X Y = G.split X Y := by
  have k := m.split X Y d e
  (focus (rewrite [h.app', h.app, h.app, comp_id, ← Ob.id_mul, id_comp] at k; rotate_left; (focus (rename_i auxH3 auxH2 auxH1 _; exact tgt_split F X Y)); (focus (rename_i auxH3 auxH2 _ auxH0; exact src_split G X Y)); exact e; exact d; (focus (rename_i auxH3 auxH2 auxH1 _; exact dom_mul F d e))))
  exact k.symm
end
end IsId

def refl (F : C.Map D) : F.Trans F where
  dom := id
  app X := (F.ob X).id
  on _ := by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_id (ob F auxH0), tgt_id (ob F auxH0)⟩))
  natural' _ _ _ := by (focus (rewrite [comp_id, id_comp]; rotate_left; (focus (rename_i auxH2 _ _; exact tgt_arr F auxH2)); (focus (rename_i auxH2 _ _; exact src_arr F auxH2)); with_reducible rfl))

section
variable (F : C.Map D)

@[simp] theorem refl_app (X) : (refl F).app X = (F.ob X).id := rfl
theorem isId_refl : (refl F).IsId := fun _ _ => rfl
theorem respects_refl [F.PP] : (refl F).Respects :=
  (isId_refl F).respects (by intros; rfl)
theorem monoidal_refl [C.Tensor] [D.Tensor] [F.Sym] : (refl F).Monoidal :=
  (isId_refl F).monoidal rfl (by intros; rfl)
end

open Classical in

def ofApp (dom : ∀ X, F.Dom X → G.Dom X)
    (app : C.Ob → D.Arr) (on : ∀ X, F.Dom X → (Arr.On (app X)  (F.ob X)  (G.ob X)))
    (nat : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt →
      (Arr.comp (G.arr f)  (app f.src)) = (Arr.comp (app f.tgt)  (F.arr f))) : F.Trans G where
  dom := dom _
  app X := if F.Dom X then app X else (F.ob X).zero (G.ob X)
  on X := by split; exact on X ‹_›; exact Iff.mpr on_iff ⟨src_zero (ob F X) (ob G X), tgt_zero (ob F X) (ob G X)⟩
  natural' f d e := by rw [ite_eq_left d, ite_eq_left e, nat f d e]

theorem ofApp_app (dom app on nat) (d : F.Dom X) :
    (ofApp (F := F) (G := G) dom app on nat).app X = app X := by simp [ofApp, d]

section
variable (dom : ∀ X, F.Dom X → G.Dom X)
variable (ob : ∀ X, F.Dom X → F.ob X = G.ob X)
variable (arr : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → F.arr f = G.arr f)

def ofEq : F.Trans G :=
  ofApp dom (fun X => (F.ob X).id) (by intro X d; rw [ob X d]; exact Iff.mpr on_iff ⟨src_id (Map.ob G X), tgt_id (Map.ob G X)⟩)
    (fun f d e => by (focus (rewrite [ob _ d, comp_id, id_comp, arr]; rotate_left; exact d; exact e; exact Eq.trans (Eq.trans (tgt_arr F f) (ob (tgt f) e)) (Eq.symm (ob (tgt f) e)); exact src_arr G f; with_reducible rfl)))

theorem isId_ofEq : (ofEq dom ob arr).IsId := by
  intro X d
  rw [ofEq, ofApp_app _ _ _ _ d]
end

def comp (θ : G.Trans H) (η : F.Trans G) : F.Trans H where
  dom d := θ.dom (η.dom d)
  app X := (Arr.comp (θ.app X)  (η.app X))
  on _ := by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (app θ auxH0) (app η auxH0)) (src_app η auxH0), Eq.trans (tgt_comp (app θ auxH0) (app η auxH0)) (tgt_app θ auxH0)⟩))
  natural' f d e := by
    rw [← comp_assoc, θ.natural (η.dom d) (η.dom e), comp_assoc, η.natural d e, comp_assoc]

@[simp] theorem comp_app (θ : G.Trans H) (η : F.Trans G) (X) :
    (θ.comp η).app X = (Arr.comp (θ.app X)  (η.app X)) := rfl

theorem IsId.comp (t : θ.IsId) (h : η.IsId) : (θ.comp η).IsId := by
  intro X d
  (focus (rewrite [comp_app, t.app (η.dom d), id_comp, h.app]; rotate_left; exact d; exact tgt_app η X; with_reducible rfl))

theorem IsIso.comp (t : θ.IsIso) (h : η.IsIso) : (θ.comp η).IsIso := by
  intro X d
  rw [comp_app]
  exact (t X (η.dom d)).comp (h X d) (by exact Eq.trans (tgt_app η X) (Eq.symm (src_app θ X)))

section
variable [F.PP] [G.PP] [H.PP]

theorem Respects.comp (t : θ.Respects) (h : η.Respects) : (θ.comp η).Respects := by
  intro X d U u
  (focus (rewrite [comp_app, map_comp, h.map_cut, t.map_cut (η.dom d)]; rotate_left; exact u; exact d; exact u; with_reducible rfl))

theorem Pres.comp (t : θ.Pres) (h : η.Pres) : (θ.comp η).Pres := by
  intro X d U u
  rw [comp_app, map_comp]
  exact ((θ.app X).map_mono (h X d U u)).trans (t X (η.dom d) U u)
end

theorem Monoidal.comp [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] [H.Sym]
    (t : θ.Monoidal) (h : η.Monoidal) : (θ.comp η).Monoidal where
  unit := by rw [comp_app, ← comp_assoc, t.unit, h.unit]
  split X Y d e := by
    (focus (rewrite [comp_app, ← comp_assoc, t.split X Y (η.dom d) (η.dom e),
      comp_assoc, h.split, comp_app, comp_app, comp_mul_comp,
      comp_assoc (θ.app X * θ.app Y) (η.app X * η.app Y)]; rotate_left; exact Eq.trans (tgt_app η X) (Eq.symm (src_app θ X)); exact Eq.trans (tgt_app η Y) (Eq.symm (src_app θ Y)); exact d; exact e; with_reducible rfl))

section

variable (i : η.IsIso) (dom : ∀ X, G.Dom X → F.Dom X)

def inv (η : F.Trans G) (i : η.IsIso) (dom : ∀ X, G.Dom X → F.Dom X) : G.Trans F where
  dom := dom _
  app X := (η.app X).inv
  on _ := by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_inv (app η auxH0)) (tgt_app η auxH0), Eq.trans (tgt_inv (app η auxH0)) (src_app η auxH0)⟩))
  natural' f d e := by
    have := dom _ d
    have := dom _ e
    apply (i.iso_app (dom _ e)).mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp (arr F f) (Arr.inv (app η (src f)))) (tgt_arr F f)) (Eq.symm (src_app η (tgt f)))) (by exact Eq.trans (Eq.trans (tgt_comp (Arr.inv (app η (tgt f))) (arr G f)) (Eq.trans (tgt_inv (app η (tgt f))) (src_app η (tgt f)))) (Eq.symm (src_app η (tgt f))))
    (focus (rewrite [← comp_assoc, ← η.natural, comp_assoc, Iso.comp_inv, comp_id,
      ← comp_assoc, Iso.comp_inv, id_comp]; rotate_left; exact Eq.trans (tgt_arr G f) (Eq.symm (tgt_app η (tgt f))); exact IsIso.iso_app i this; exact Eq.trans (src_arr G f) (Eq.symm (tgt_app η (src f))); (focus (rename_i auxH0; exact IsIso.iso_app i auxH0)); (focus (rename_i auxH0; exact auxH0)); exact this; with_reducible rfl))

@[simp] theorem inv_app (X) : (η.inv i dom).app X = (η.app X).inv := rfl

theorem isIso_inv : (η.inv i dom).IsIso :=
  fun X d => (i X (dom X d)).inv

theorem Respects.inv [F.PP] [G.PP] (r : η.Respects) :
    (η.inv i dom).Respects := by
  intro X d U u
  have := dom _ d
  (focus (rewrite [← r.map_cut this, inv_app, ← map_comp, Iso.inv_comp,
    Ob.map_id, inf_eq_left.mpr]; rotate_left; (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => cut F U ≤ full x) (src_app η X)) (cut_le_full F this u))); exact IsIso.iso_app i this; exact u; with_reducible rfl))

theorem Monoidal.inv [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] (m : η.Monoidal) :
    (η.inv i dom).Monoidal where
  unit := by (focus (rewrite [inv_app, ← m.unit, comp_assoc, Iso.comp_inv, comp_id]; rotate_left; (focus (rename_i auxH3 auxH2 _ auxH0; exact Eq.trans (src_unit G) (Eq.symm (tgt_app η 1)))); (focus (rename_i auxH3 auxH2 _ auxH0; exact IsIso.iso_app i (dom 1 (dom_one G)))); with_reducible rfl))
  split X Y d e := by
    have := dom _ d
    have := dom _ e
    rw [inv_app, inv_app, inv_app]
    apply (i (X * Y) (by (focus (rename_i auxH4 auxH3 _ auxH1 _; exact dom (X * Y) (dom_mul G d e))))).epi.cancel (by (focus (rename_i auxH4 auxH3 auxH2 _ _; exact Eq.trans (tgt_app η (X * Y)) (Eq.symm (Eq.trans (src_comp (Map.split F X Y) (Arr.inv (app η (X * Y)))) (Eq.trans (src_inv (app η (X * Y))) (tgt_app η (X * Y)))))))) (by (focus (rename_i auxH4 auxH3 _ auxH1 _; exact Eq.trans (tgt_app η (X * Y)) (Eq.symm (Eq.trans (src_comp (Arr.inv (app η X) * Arr.inv (app η Y)) (Map.split G X Y)) (src_split G X Y))))))
    (focus (rewrite [comp_assoc, Iso.inv_comp, comp_id, comp_assoc, m.split,
      ← comp_assoc, ← comp_mul_comp, Iso.inv_comp, Iso.inv_comp,
      ← Ob.id_mul, id_comp]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 _ _; exact Eq.trans (tgt_split F X Y) (Eq.symm (Eq.trans (congrArg (fun x => x * src (app η Y)) (src_app η X)) (congrArg (fun x => ob F X * x) (src_app η Y)))))); exact IsIso.iso_app i this; (focus (rename_i auxH0; exact IsIso.iso_app i auxH0)); exact Eq.trans (tgt_app η X) (Eq.symm (Eq.trans (src_inv (app η X)) (tgt_app η X))); exact Eq.trans (tgt_app η Y) (Eq.symm (Eq.trans (src_inv (app η Y)) (tgt_app η Y))); (focus (rename_i auxH0; exact auxH0)); exact this; (focus (rename_i auxH4 auxH3 auxH2 _ _; exact Eq.trans (src_split F X Y) (Eq.symm (src_app η (X * Y))))); (focus (rename_i auxH4 auxH3 _ auxH1 _; exact IsIso.iso_app i (dom (X * Y) (dom_mul G d e)))); with_reducible rfl))

end

section

variable (K : E.Map C)

def pre (η : F.Trans G) (K : E.Map C) : (F.comp K).Trans (G.comp K) where
  dom d := ⟨d.1, η.dom d.2⟩
  app X := η.app (K.ob X)
  on X := η.on _
  natural' f d e := η.natural_on (by exact Iff.mpr on_iff ⟨src_arr K f, tgt_arr K f⟩) d.2 e.2

@[simp] theorem pre_app (η : F.Trans G) (K : E.Map C) (X) :
    (η.pre K).app X = η.app (K.ob X) := rfl

theorem IsId.pre (h : η.IsId) : (η.pre K).IsId :=
  fun _ d => h _ d.2

theorem IsIso.pre (h : η.IsIso) : (η.pre K).IsIso :=
  fun _ d => h _ d.2

section
variable [F.PP] [G.PP] [K.PP]

theorem Respects.pre (h : η.Respects) : (η.pre K).Respects :=
  fun _ d _ _ => h _ d.2 _ (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact cut_le_full K (And.left (Iff.mp (comp_dom F K auxH2) d)) auxH0)))

theorem Pres.pre (h : η.Pres) : (η.pre K).Pres :=
  fun _ d _ _ => h _ d.2 _ (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact cut_le_full K (And.left (Iff.mp (comp_dom F K auxH2) d)) auxH0)))
end

theorem Monoidal.pre [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] [K.Sym]
    (m : η.Monoidal) : (η.pre K).Monoidal where
  unit := by
    have := (F.comp K).dom_one
    (focus (rewrite [pre_app, comp_unit, comp_unit, comp_assoc, η.natural_on K.unit_on,
      ← comp_assoc, m.unit]; rotate_left; (focus (rename_i auxH3 _ _ _; exact And.right (Iff.mp (comp_dom F K 1) this))); (focus (rename_i auxH5 auxH4 _ auxH2 _ _; exact dom_one F)); with_reducible rfl))
  split X Y d e := by
    have := (F.comp K).dom_mul d e
    (focus (rewrite [pre_app, comp_split, comp_assoc, η.natural_on (K.split_on X Y),
      ← comp_assoc, m.split, comp_assoc, pre_app, pre_app, comp_split]; rotate_left; exact And.right (Iff.mp (comp_dom F K X) d); exact And.right (Iff.mp (comp_dom F K Y) e); (focus (rename_i auxH3 _ _ _; exact And.right (Iff.mp (comp_dom F K (X * Y)) this))); (focus (rename_i auxH5 auxH4 _ auxH2 _ _; exact dom_mul F (And.right (Iff.mp (comp_dom F K X) d)) (And.right (Iff.mp (comp_dom F K Y) e)))); with_reducible rfl))

end

def post (η : F.Trans G) (K : D.Map E)
    (w : ∀ X, (K.comp F).Dom X → K.Dom (G.ob X)) :
    (K.comp F).Trans (K.comp G) where
  dom d := ⟨η.dom d.1, w _ d⟩
  app X := K.arr (η.app X)
  on _ := by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr K (app η auxH0)) (congrArg (fun x => K.5 x) (src_app η auxH0))) (Eq.symm (comp_ob K F auxH0)), Eq.trans (Eq.trans (tgt_arr K (app η auxH0)) (congrArg (fun x => K.5 x) (tgt_app η auxH0))) (Eq.symm (comp_ob K G auxH0))⟩))
  natural' f d e := by
    have := w _ d
    have := w _ e
    (focus (rewrite [comp_arr, ← K.arr_comp, η.natural, K.arr_comp, comp_arr]; rotate_left; exact Eq.trans (tgt_arr F f) (Eq.symm (src_app η (tgt f))); exact Eq.mpr (congrArg (fun x => K.1 x) (src_arr F f)) (And.right (Iff.mp (comp_dom K F (src f)) d)); exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F f)) (And.right (Iff.mp (comp_dom K F (tgt f)) e)); exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η (tgt f))) this; exact And.left (Iff.mp (comp_dom K F (src f)) d); exact And.left (Iff.mp (comp_dom K F (tgt f)) e); exact Eq.trans (tgt_app η (src f)) (Eq.symm (src_arr G f)); exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η (src f))) (And.right (Iff.mp (comp_dom K F (src f)) d)); (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η (src f))) auxH0)); exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr G f)) this; with_reducible rfl))

@[simp] theorem post_app (η : F.Trans G) (K : D.Map E) (w) (X) :
    (η.post K w).app X = K.arr (η.app X) := rfl

section
variable (K : D.Map E)

theorem IsIso.postDom (i : η.IsIso) :
    ∀ X, (K.comp F).Dom X → K.Dom (G.ob X) := by
  intro X d
  rw [← η.tgt_app]
  exact K.dom_iso (by exact iso_app i (And.left (Iff.mp (comp_dom K F X) d))) (by exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η X)) (And.right (Iff.mp (comp_dom K F X) d)))

variable (w : ∀ X, (K.comp F).Dom X → K.Dom (G.ob X))

theorem IsId.post (h : η.IsId) : (η.post K w).IsId := by
  intro X d
  (focus (rewrite [post_app, h.app, arr_id, comp_ob]; rotate_left; exact And.right (Iff.mp (comp_dom K F X) d); exact And.left (Iff.mp (comp_dom K F X) d); with_reducible rfl))

theorem IsIso.post (h : η.IsIso) : (η.post K w).IsIso := by
  intro X d
  rw [post_app]
  exact iso_arr K (iso_app h (And.left (Iff.mp (comp_dom K F X) d))) (Eq.mpr (congrArg (fun x => K.1 x) (src_app η X)) (And.right (Iff.mp (comp_dom K F X) d)))

section
variable [F.PP] [G.PP] [K.PP]

theorem Respects.post (h : η.Respects) : (η.post K w).Respects := by
  intro X d U u
  have := w _ d
  (focus (rewrite [post_app, comp_cut, ← cut_map, h.map_cut, comp_cut]; rotate_left; exact And.left (Iff.mp (comp_dom K F X) d); exact u; exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η X)) (And.right (Iff.mp (comp_dom K F X) d)); exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η X)) this; (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => cut F U ≤ full x) (src_app η X)) (cut_le_full F (And.left (Iff.mp (comp_dom K F X) d)) u))); with_reducible rfl))

theorem Pres.post (h : η.Pres) : (η.post K w).Pres := by
  intro X d U u
  have := w _ d
  (focus (rewrite [post_app, comp_cut, ← cut_map, comp_cut]; rotate_left; exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η X)) (And.right (Iff.mp (comp_dom K F X) d)); exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η X)) this; (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => cut F U ≤ full x) (src_app η X)) (cut_le_full F (And.left (Iff.mp (comp_dom K F X) d)) u)))))
  exact K.cut_mono (h _ d.1 _ u)
end

theorem Monoidal.post [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] [K.Sym]
    (m : η.Monoidal) : (η.post K w).Monoidal where
  unit := by
    have := (K.comp F).dom_one
    have := w _ this
    (focus (rewrite [post_app, comp_unit, comp_unit, comp_assoc, ← K.arr_comp, m.unit]; rotate_left; (focus (rename_i auxH6 auxH5 _ _ auxH2 _ _; exact Eq.trans (tgt_app η 1) (Eq.symm (src_unit G)))); (focus (rename_i auxH6 _ _ _ _ _ auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η 1)) (And.right (Iff.mp (comp_dom K F 1) auxH0)))); (focus (rename_i auxH6 _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η 1)) this)); (focus (rename_i auxH6 auxH5 auxH4 _ auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_unit G)) (dom_one K))); with_reducible rfl))
  split X Y d e := by
    have := (K.comp F).dom_mul d e
    have := w _ this
    have := w _ d
    have := w _ e
    (focus (rewrite [post_app, comp_split, comp_assoc, ← K.arr_comp, m.split,
      K.arr_comp, ← comp_assoc, ← K.split_nat_on (η.on X) (η.on Y),
      comp_assoc, post_app, post_app, comp_split]; rotate_left; exact And.right (Iff.mp (comp_dom K F X) d); (focus (rename_i auxH0; exact auxH0)); exact And.right (Iff.mp (comp_dom K F Y) e); exact this; (focus (rename_i auxH8 auxH7 _ auxH5 _ _ _ _ _; exact Eq.trans (tgt_split F X Y) (Eq.symm (Eq.trans (src_mul (app η X) (app η Y)) (Eq.trans (congrArg (fun x => x * src (app η Y)) (src_app η X)) (congrArg (fun x => ob F X * x) (src_app η Y))))))); (focus (rename_i auxH8 auxH7 _ auxH5 _ _ auxH2 _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (src_split F X Y)) (And.right (Iff.mp (comp_dom K F (X * Y)) auxH2)))); (focus (rename_i auxH8 auxH7 auxH6 auxH5 _ auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_split F X Y)) (dom_mul K (And.right (Iff.mp (comp_dom K F X) d)) (And.right (Iff.mp (comp_dom K F Y) e))))); (focus (rename_i auxH7 auxH6 _ _ auxH3 _ _ auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (Eq.trans (tgt_mul (app η X) (app η Y)) (Eq.trans (congrArg (fun x => x * tgt (app η Y)) (tgt_app η X)) (congrArg (fun x => ob G X * x) (tgt_app η Y))))) (dom_mul K auxH0 this))); exact And.left (Iff.mp (comp_dom K F X) d); exact And.left (Iff.mp (comp_dom K F Y) e); (focus (rename_i auxH8 auxH7 _ _ auxH4 _ _ _ _; exact Eq.trans (tgt_app η (X * Y)) (Eq.symm (src_split G X Y)))); (focus (rename_i auxH8 _ _ _ _ _ auxH2 _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (src_app η (X * Y))) (And.right (Iff.mp (comp_dom K F (X * Y)) auxH2)))); (focus (rename_i auxH8 _ _ _ _ _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_app η (X * Y))) auxH1)); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 auxH3 _ _ auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_split G X Y)) (dom_mul K auxH0 this))); with_reducible rfl))
end

end Conjectures.Bsd.SeedC03.Sheet.Map.Trans
end
-- Cat.Maps.TransLink
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map.Trans

open Ob Arr

variable {C D : Sheet} {F G H : C.Map D}
variable {η : F.Trans G} {θ : G.Trans H}
variable {l l' : F.Link} {m m' : G.Link} {n : H.Link}
variable {f : C.Arr} {U : C.Cut}

section
variable (η : F.Trans G)

def cmp (l : F.Link) (m : G.Link) : D.Arr :=
  (Arr.comp (m.iso)  ((Arr.comp (η.app l.src)  (l.iso.inv))))

@[simp] theorem src_cmp (l m) : (η.cmp l m).src = l.tgt := by simp [cmp]
@[simp] theorem tgt_cmp (l m) : (η.cmp l m).tgt = m.tgt := by simp [cmp]

theorem cmp_iso (l m) : (Arr.comp (η.cmp l m)  (l.iso)) = (Arr.comp (m.iso)  (η.app l.src)) := by
  (focus (rewrite [cmp, comp_assoc, comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (src_app η (Link.src l)) (Eq.symm (Link.src_iso l)); exact Link.isIso l; with_reducible rfl))

theorem cmp_eq {a : D.Arr} (t : a.src = l.tgt)
    (e : (Arr.comp (a)  (l.iso)) = (Arr.comp (m.iso)  (η.app l.src))) : η.cmp l m = a := by
  apply l.isIso.epi.cancel (by exact Eq.trans (Link.tgt_iso l) (Eq.symm (src_cmp η l m))) (by exact Eq.trans (Link.tgt_iso l) (Eq.symm t))
  rw [cmp_iso, e]

theorem iso_cmp (h : l.src = m.src) (i : (η.app l.src).Iso) : (η.cmp l m).Iso := by
  rw [cmp]
  exact Iso.comp (Link.isIso m) (Iso.comp i (Iso.inv (Link.isIso l)) (Eq.trans (Eq.trans (tgt_inv (Link.iso l)) (Eq.trans (Link.src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (Eq.trans (src_app η (Link.src l)) (congrArg (fun x => F.5 x) h))))) (Eq.trans (Eq.trans (tgt_comp (app η (Link.src l)) (Arr.inv (Link.iso l))) (Eq.trans (tgt_app η (Link.src l)) (congrArg (fun x => G.5 x) h))) (Eq.symm (Link.src_iso m)))

theorem cmp_natural (h : l.src = m.src) (_h' : l'.src = m'.src)
    (t : (Arr.On (f)  (l.src)  (l'.src))) :
    (Arr.comp (m.arr m' f)  (η.cmp l m)) = (Arr.comp (η.cmp l' m')  (l.arr l' f)) := by
  apply l.isIso.epi.cancel (by exact Eq.trans (Link.tgt_iso l) (Eq.symm (Eq.trans (src_comp (Link.arr m m' f) (cmp η l m)) (src_cmp η l m)))) (by exact Eq.trans (Link.tgt_iso l) (Eq.symm (Eq.trans (src_comp (cmp η l' m') (Link.arr l l' f)) (Link.src_arr l l' f))))
  (focus (rewrite [comp_assoc, cmp_iso, ← comp_assoc, Link.arr_iso, comp_assoc,
    η.natural_on t l.dom l'.dom,
    comp_assoc (η.cmp l' m'), Link.arr_iso, ← comp_assoc (η.cmp l' m'),
    cmp_iso, comp_assoc]; rotate_left; exact Eq.trans (Eq.trans (And.left (Iff.mp on_iff t)) h) (Eq.symm h); exact Eq.trans (And.left (Iff.mp on_iff t)) h; with_reducible rfl))

theorem cmp_link {X} (d : F.Dom X) : η.cmp (F.link X) (G.link X) = η.app X := by
  have := η.dom d
  apply cmp_eq _ (by exact Eq.trans (src_app η X) (Eq.symm (tgt_link F d)))
  (focus (rewrite [iso_link, comp_id, iso_link, id_comp, src_link]; rotate_left; exact d; exact Eq.trans (tgt_app η (Link.src (link F X))) (congrArg (fun x => G.5 x) (src_link F d)); exact this; exact src_app η X; exact d; with_reducible rfl))

theorem cmp_plus (h : l.src = m.src) (h' : l'.src = m'.src) :
    η.cmp ((HasPlus.plus (l)  (l'))) ((HasPlus.plus (m)  (m'))) = (HasPlus.plus (η.cmp l m)  (η.cmp l' m')) := by
  have e : ((HasPlus.plus (l)  (l'))).src = ((HasPlus.plus (m)  (m'))).src := by exact Eq.trans (Eq.trans (Link.src_plus l l') (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src l')) h) (congrArg (fun x => HasPlus.plus (Link.src m) x) h'))) (Eq.symm (Link.src_plus m m'))
  apply tgt_plus_ext (X := m.tgt) (Y := m'.tgt) (by exact Eq.trans (tgt_cmp η (HasPlus.plus l l') (HasPlus.plus m m')) (Link.tgt_plus m m')) (by exact Eq.trans (tgt_plus (cmp η l m) (cmp η l' m')) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt (cmp η l' m'))) (tgt_cmp η l m)) (congrArg (fun x => HasPlus.plus (Link.tgt m) x) (tgt_cmp η l' m'))))
  · (focus (rewrite [fst_plus, src_cmp, src_cmp, ← Link.arr_fst m m', cmp_natural _ e h,
      Link.arr_fst_of]; rotate_left; exact Eq.symm h; exact Eq.symm h'; exact Iff.mpr on_iff ⟨Eq.trans (src_fst (Link.src m) (Link.src m')) (Eq.symm (Eq.trans (Link.src_plus l l') (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src l')) h) (congrArg (fun x => HasPlus.plus (Link.src m) x) h')))), Eq.trans (tgt_fst (Link.src m) (Link.src m')) (Eq.symm h)⟩; exact tgt_cmp η l m; exact tgt_cmp η l' m'; with_reducible rfl))
  · (focus (rewrite [snd_plus, src_cmp, src_cmp, ← Link.arr_snd m m', cmp_natural _ e h',
      Link.arr_snd_of]; rotate_left; exact Eq.symm h; exact Eq.symm h'; exact Iff.mpr on_iff ⟨Eq.trans (src_snd (Link.src m) (Link.src m')) (Eq.symm (Eq.trans (Link.src_plus l l') (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src l')) h) (congrArg (fun x => HasPlus.plus (Link.src m) x) h')))), Eq.trans (tgt_snd (Link.src m) (Link.src m')) (Eq.symm h')⟩; exact tgt_cmp η l m; exact tgt_cmp η l' m'; with_reducible rfl))

end

theorem refl_cmp (l l' : F.Link) : (refl F).cmp l l' = l.cmp l' := by
  (focus (rewrite [cmp, refl_app, id_comp, Link.cmp]; rotate_left; exact Eq.trans (tgt_inv (Link.iso l)) (Link.src_iso l); with_reducible rfl))

theorem comp_cmp (θ : G.Trans H) (η : F.Trans G) (h : l.src = m.src) (n : H.Link) :
    (θ.comp η).cmp l n = (Arr.comp (θ.cmp m n)  (η.cmp l m)) := by
  apply cmp_eq _ (by exact Eq.trans (src_comp (cmp θ m n) (cmp η l m)) (src_cmp η l m))
  rw [comp_assoc, cmp_iso, ← comp_assoc, cmp_iso, comp_app, h, comp_assoc]

section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym]

theorem Monoidal.cmp_one (k : η.Monoidal) : η.cmp 1 1 = 1 := by
  apply cmp_eq _ (by (focus (rename_i auxH3 auxH2 auxH1 _; exact Eq.trans src_one (Eq.symm (Link.tgt_one F)))))
  (focus (rewrite [Link.iso_one, Link.iso_one, Link.src_one, k.unit, ← id_one, id_comp]; rotate_left; (focus (rename_i auxH3 auxH2 auxH1 _; exact tgt_unit F)); with_reducible rfl))

theorem Monoidal.cmp_mul (k : η.Monoidal) (h : l.src = m.src) (h' : l'.src = m'.src) :
    η.cmp (l * l') (m * m') = η.cmp l m * η.cmp l' m' := by
  apply cmp_eq _ (by (focus (rename_i auxH3 auxH2 auxH1 _; exact Eq.trans (Eq.trans (src_mul (cmp η l m) (cmp η l' m')) (Eq.trans (congrArg (fun x => x * src (cmp η l' m')) (src_cmp η l m)) (congrArg (fun x => Link.tgt l * x) (src_cmp η l' m')))) (Eq.symm (Link.tgt_mul l l')))))
  (focus (rewrite [Link.iso_mul, ← comp_assoc, ← comp_mul_comp, cmp_iso, cmp_iso,
    comp_mul_comp, comp_assoc, ← k.split _ _ l.dom l'.dom,
    Link.iso_mul, comp_assoc, Link.src_mul, h, h']; rotate_left; exact Eq.trans (Eq.trans (tgt_app η (Link.src l)) (congrArg (fun x => G.5 x) h)) (Eq.symm (Link.src_iso m)); exact Eq.trans (Eq.trans (tgt_app η (Link.src l')) (congrArg (fun x => G.5 x) h')) (Eq.symm (Link.src_iso m')); exact Eq.trans (Link.tgt_iso l) (Eq.symm (src_cmp η l m)); exact Eq.trans (Link.tgt_iso l') (Eq.symm (src_cmp η l' m')); with_reducible rfl))
end

section
variable [F.PP] [G.PP]

theorem Pres.cmp_cut (p : η.Pres) (h : l.src = m.src) (U : C.Cut) :
    (η.cmp l m).map (l.cut U) ≤ m.cut U := by
  rw [Link.cut, Link.cut, ← map_comp, cmp_iso, map_comp, ← h]
  exact m.iso.map_mono (p _ l.dom _ inf_le_right)

theorem Respects.cmp_cut (p : η.Respects) (h : l.src = m.src) (U : C.Cut) :
    (η.cmp l m).map (l.cut U) = m.cut U := by
  rw [Link.cut, Link.cut, ← map_comp, cmp_iso, map_comp, ← h,
    p.map_cut l.dom inf_le_right]

theorem cmp_sub [C.Reg] [D.Reg] (η : F.Trans G)
    (h : l.src = m.src) (d : F.Dom (l.src.sub U)) :
    η.cmp (l.sub U) (m.sub U) = (η.cmp l m).subMap (l.cut U) (m.cut U) := by
  have d' : F.Dom (m.src.sub U) := h ▸ d
  have := η.dom d'
  have e : (l.sub U).src = (m.sub U).src := by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.src_sub l d) (congrArg (fun x => sub x U) h)) (Eq.symm (Link.src_sub m this))))
  symm
  apply subMap_eq (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_cmp η (Link.sub l U) (Link.sub m U)) (Link.tgt_sub m this)) (Eq.symm (congrArg (fun x => sub x (Link.cut m U)) (tgt_cmp η l m))))))
  (focus (rewrite [src_cmp, tgt_cmp, ← m.arr_incl, cmp_natural _ e h,
    Link.arr_incl_of]; rotate_left; exact Eq.symm h; exact d'; (focus (rename_i auxH3 _ auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Link.src m) U) (Eq.symm (Eq.trans (Link.src_sub l d) (congrArg (fun x => sub x U) h))), Eq.trans (tgt_incl (Link.src m) U) (Eq.symm h)⟩)); exact this; with_reducible rfl))

theorem cmp_quot [C.Coker] [D.Coker] (η : F.Trans G)
    (h : l.src = m.src) (d : F.Dom (l.src.quot U)) :
    η.cmp (l.quot U) (m.quot U) = (η.cmp l m).quotMap (l.cut U) (m.cut U) := by
  have d' : F.Dom (m.src.quot U) := h ▸ d
  have := η.dom d'
  have e : (l.quot U).src = (m.quot U).src := by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.src_quot l d) (congrArg (fun x => quot x U) h)) (Eq.symm (Link.src_quot m this))))
  symm
  apply quotMap_eq (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (src_cmp η (Link.quot l U) (Link.quot m U)) (Link.tgt_quot l d)) (Eq.symm (congrArg (fun x => quot x (Link.cut l U)) (src_cmp η l m))))))
  (focus (rewrite [src_cmp, tgt_cmp, ← m.arr_proj, cmp_natural _ h e,
    Link.arr_proj_of]; rotate_left; exact Eq.symm h; exact d'; (focus (rename_i auxH3 _ auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_proj (Link.src m) U) (Eq.symm h), Eq.trans (tgt_proj (Link.src m) U) (Eq.symm (Eq.trans (Link.src_quot l d) (congrArg (fun x => quot x U) h)))⟩)); exact this; with_reducible rfl))
end

structure Rel (η : F.Trans G) (l : F.Link) (m : G.Link) : Prop where
  src : l.src = m.src
  iso : l.iso = (Arr.comp (m.iso)  (η.app l.src))

theorem rel_of_cmp (h : l.src = m.src) (e : η.cmp l m = l.tgt.id) :
    η.Rel l m := by
  refine ⟨h, ?_⟩
  (focus (rewrite [← cmp_iso, e, id_comp]; rotate_left; exact Link.tgt_iso l; with_reducible rfl))

namespace Rel

section
variable (p : η.Rel l m)
include p

theorem tgt : l.tgt = m.tgt := by
  rw [← Link.tgt_iso, p.iso, tgt_comp, Link.tgt_iso]

theorem cmp : η.cmp l m = l.tgt.id := by
  apply cmp_eq _ (by exact src_id (Link.tgt l))
  (focus (rewrite [id_comp]; rotate_left; exact Link.tgt_iso l))
  exact p.iso

theorem app : η.app l.src = (Arr.comp (m.iso.inv)  (l.iso)) := by
  have := p.src
  (focus (rewrite [p.iso, ← comp_assoc, Iso.inv_comp, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_app η (Link.src l)) (congrArg (fun x => G.5 x) this)) (Eq.symm (Link.src_iso m)); exact Link.isIso m; with_reducible rfl))

theorem iso_app : (η.app l.src).Iso := by
  have := p.tgt
  rw [p.app]
  exact Iso.comp (Iso.inv (Link.isIso m)) (Link.isIso l) (Eq.trans (Eq.trans (Link.tgt_iso l) this) (Eq.symm (Eq.trans (src_inv (Link.iso m)) (Link.tgt_iso m))))

theorem left (p' : η.Rel l' m) : l = l' :=
  Link.ext (p.src.trans p'.src.symm) (by rw [p.iso, p'.iso, p.src, p'.src])

theorem right (p' : η.Rel l m') : m = m' := by
  apply Link.ext (p.src.symm.trans p'.src)
  exact p.iso_app.epi.cancel (by rw [tgt_app, Link.src_iso, p.src])
    (by rw [tgt_app, Link.src_iso, p'.src])
    (p.iso.symm.trans p'.iso)

theorem arr (p' : η.Rel l' m') (t : (Arr.On (f)  (l.src)  (l'.src))) :
    l.arr l' f = m.arr m' f := by
  have := p.tgt
  have e := η.cmp_natural p.src p'.src t
  (focus (rewrite [p.cmp, p'.cmp, comp_id, id_comp] at e; rotate_left; exact Link.tgt_arr l l' f; exact Eq.trans (Link.src_arr m m' f) (Eq.symm this)))
  exact e.symm

theorem plus (p' : η.Rel l' m') : η.Rel ((HasPlus.plus (l)  (l'))) ((HasPlus.plus (m)  (m'))) := by
  have := p.src
  have := p'.src
  apply rel_of_cmp (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (Link.src_plus l l') (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src l')) auxH0) (congrArg (fun x => HasPlus.plus (Link.src m) x) this))) (Eq.symm (Link.src_plus m m')))))
  (focus (rewrite [cmp_plus, p.cmp, p'.cmp, Link.tgt_plus, id_plus_id]; rotate_left; (focus (rename_i auxH0; exact auxH0)); exact this; with_reducible rfl))

section
variable [C.Tensor] [D.Tensor]

theorem mul [F.Sym] [G.Sym] (p' : η.Rel l' m') (k : η.Monoidal) :
    η.Rel (l * l') (m * m') := by
  have := p.src
  have := p'.src
  apply rel_of_cmp (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.src_mul l l') (Eq.trans (congrArg (fun x => x * Link.src l') auxH0) (congrArg (fun x => Link.src m * x) this))) (Eq.symm (Link.src_mul m m')))))
  (focus (rewrite [k.cmp_mul, p.cmp, p'.cmp, Link.tgt_mul, Ob.id_mul]; rotate_left; (focus (rename_i auxH0; exact auxH0)); exact this; with_reducible rfl))

theorem tag [C.Tag] [D.Tag] (r : ℝ) : η.Rel (l.tag r) (m.tag r) := by
  have := p.src
  have := p.tgt
  have e : (l.tag r).src = (m.tag r).src := by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.src_tag l r) (congrArg (fun x => Ob.tag x r) auxH0)) (Eq.symm (Link.src_tag m r))))
  apply rel_of_cmp e
  have i : (l.tgt.enter r).Iso := by (focus (rename_i auxH3 _ auxH1 _; exact iso_enter (Link.tgt l) r))
  apply i.epi.cancel (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 _; exact Eq.trans (Eq.trans (tgt_enter (Link.tgt l) r) (congrArg (fun x => Ob.tag x r) this)) (Eq.symm (Eq.trans (src_cmp η (Link.tag l r) (Link.tag m r)) (Eq.trans (Link.tgt_tag l r) (congrArg (fun x => Ob.tag x r) this))))))) (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 _; exact Eq.trans (Eq.trans (tgt_enter (Link.tgt l) r) (congrArg (fun x => Ob.tag x r) this)) (Eq.symm (Eq.trans (src_id (Link.tgt (Link.tag l r))) (Eq.trans (Link.tgt_tag l r) (congrArg (fun x => Ob.tag x r) this)))))))
  (focus (rewrite [id_comp, ← l.arr_enter, ← cmp_natural _ p.src e, p.cmp, comp_id,
    Link.arr_enter_of, Link.arr_enter, p.tgt]; rotate_left; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH4 auxH3 auxH2 auxH1 _; exact Eq.trans (Link.src_arr m (Link.tag m r) (enter (Link.src l) r)) (Eq.symm this))); (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_enter (Link.src l) r) auxH0) (Eq.symm auxH0), Eq.trans (Eq.trans (tgt_enter (Link.src l) r) (congrArg (fun x => Ob.tag x r) auxH0)) (Eq.symm (Eq.trans (Link.src_tag l r) (congrArg (fun x => Ob.tag x r) auxH0)))⟩)); (focus (rename_i auxH4 auxH3 auxH2 auxH1 _; exact Eq.trans (Eq.trans (tgt_enter (Link.tgt l) r) (congrArg (fun x => Ob.tag x r) this)) (Eq.symm (Eq.trans (Link.tgt_tag l r) (congrArg (fun x => Ob.tag x r) this))))); with_reducible rfl))
end

variable [F.PP] [G.PP]

theorem cut (k : η.Respects) (U : C.Cut) : l.cut U = m.cut U := by
  (focus (rewrite [← k.cmp_cut p.src, p.cmp, Ob.map_id, inf_eq_left.mpr]; rotate_left; (focus (rename_i auxH1 _; exact Link.cut_le_full l U)); with_reducible rfl))

theorem sub [C.Reg] [D.Reg] (k : η.Respects) (d : F.Dom (l.src.sub U)) :
    η.Rel (l.sub U) (m.sub U) := by
  have := p.src
  have d' : F.Dom (m.src.sub U) := p.src ▸ d
  have := η.dom d'
  apply rel_of_cmp (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.src_sub l d) (congrArg (fun x => Ob.sub x U) auxH0)) (Eq.symm (Link.src_sub m this)))))
  (focus (rewrite [cmp_sub, p.cmp, ← p.cut k, subMap_id, Link.tgt_sub]; rotate_left; exact d; (focus (rename_i auxH0; exact auxH0)); exact d; with_reducible rfl))

theorem quot [C.Coker] [D.Coker] (k : η.Respects) (d : F.Dom (l.src.quot U)) :
    η.Rel (l.quot U) (m.quot U) := by
  have := p.src
  have d' : F.Dom (m.src.quot U) := p.src ▸ d
  have := η.dom d'
  apply rel_of_cmp (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.src_quot l d) (congrArg (fun x => Ob.quot x U) auxH0)) (Eq.symm (Link.src_quot m this)))))
  (focus (rewrite [cmp_quot, p.cmp, ← p.cut k, quotMap_id, Link.tgt_quot]; rotate_left; exact d; (focus (rename_i auxH0; exact auxH0)); exact d; with_reducible rfl))
end

theorem comp (q : θ.Rel m n) (p : η.Rel l m) : (θ.comp η).Rel l n :=
  ⟨p.src.trans q.src, by rw [p.iso, q.iso, comp_app, comp_assoc, p.src]⟩

theorem zero (η : F.Trans G) : η.Rel 0 0 :=
  ⟨by exact Eq.refl (Link.src 0), by (focus (rewrite [Link.iso_zero, Link.iso_zero, zero_comp, src_app, Link.src_zero]; with_reducible rfl))⟩

theorem one [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] (k : η.Monoidal) :
    η.Rel 1 1 := rel_of_cmp (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.src_one F) (Eq.symm (Link.src_one G))))) (by rw [k.cmp_one, Link.tgt_one, id_one])

end Rel

def pull (η : F.Trans G) (m : G.Link) : F.Link :=
  F.linkOf m.src m.tgt ((Arr.comp (m.iso)  (η.app m.src)))

section
variable (d : F.Dom m.src) (i : (η.app m.src).Iso)
include d i

theorem src_pull : (η.pull m).src = m.src := by (focus (rewrite [pull, src_linkOf]; rotate_left; exact d; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Link.iso m) (app η (Link.src m))) (src_app η (Link.src m)), Eq.trans (tgt_comp (Link.iso m) (app η (Link.src m))) (Link.tgt_iso m)⟩; exact Iso.comp (Link.isIso m) i (Eq.trans (tgt_app η (Link.src m)) (Eq.symm (Link.src_iso m))); with_reducible rfl))

theorem rel_pull : η.Rel (η.pull m) m :=
  ⟨src_pull d i, by (focus (rewrite [src_pull, pull, iso_linkOf]; rotate_left; exact d; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Link.iso m) (app η (Link.src m))) (src_app η (Link.src m)), Eq.trans (tgt_comp (Link.iso m) (app η (Link.src m))) (Link.tgt_iso m)⟩; exact Iso.comp (Link.isIso m) i (Eq.trans (tgt_app η (Link.src m)) (Eq.symm (Link.src_iso m))); exact d; exact i; with_reducible rfl))⟩

theorem tgt_pull : (η.pull m).tgt = m.tgt := (rel_pull d i).tgt

end

theorem IsIso.rel_pull (k : η.IsIso) (d : F.Dom m.src) : η.Rel (η.pull m) m :=
  Trans.rel_pull d (k _ d)

def send (η : F.Trans G) (l : F.Link) : G.Link :=
  G.linkOf l.src l.tgt ((Arr.comp (l.iso)  ((η.app l.src).inv)))

section
variable (i : (η.app l.src).Iso)
include i

theorem src_send : (η.send l).src = l.src := by
  (focus (rewrite [send, src_linkOf _ (η.dom l.dom)]; rotate_left; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Link.iso l) (Arr.inv (app η (Link.src l)))) (Eq.trans (src_inv (app η (Link.src l))) (tgt_app η (Link.src l))), Eq.trans (tgt_comp (Link.iso l) (Arr.inv (app η (Link.src l)))) (Link.tgt_iso l)⟩; exact Iso.comp (Link.isIso l) (Iso.inv i) (Eq.trans (Eq.trans (tgt_inv (app η (Link.src l))) (src_app η (Link.src l))) (Eq.symm (Link.src_iso l))); with_reducible rfl))

theorem rel_send : η.Rel l (η.send l) := by
  refine ⟨(src_send i).symm, ?_⟩
  (focus (rewrite [send, iso_linkOf _ (η.dom l.dom), comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (Link.src_iso l) (Eq.symm (src_app η (Link.src l))); exact i; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Link.iso l) (Arr.inv (app η (Link.src l)))) (Eq.trans (src_inv (app η (Link.src l))) (tgt_app η (Link.src l))), Eq.trans (tgt_comp (Link.iso l) (Arr.inv (app η (Link.src l)))) (Link.tgt_iso l)⟩; exact Iso.comp (Link.isIso l) (Iso.inv i) (Eq.trans (Eq.trans (tgt_inv (app η (Link.src l))) (src_app η (Link.src l))) (Eq.symm (Link.src_iso l))); with_reducible rfl))

theorem tgt_send : (η.send l).tgt = l.tgt := (rel_send i).tgt.symm
end

theorem IsIso.rel_send (k : η.IsIso) (l : F.Link) : η.Rel l (η.send l) :=
  Trans.rel_send (k _ l.dom)

theorem Rel.send (p : η.Rel l m) : η.send l = m :=
  (rel_send p.iso_app).right p

theorem Rel.pull (p : η.Rel l m) : η.pull m = l :=
  (rel_pull (p.src ▸ l.dom) (p.src ▸ p.iso_app)).left p

def link (η : F.Trans G) (X : C.Ob) : F.Link :=
  F.linkOf X (G.ob X) (η.app X)

variable {X Y : C.Ob}

section
variable (d : F.Dom X) (i : (η.app X).Iso)
include d i

theorem src_link : (η.link X).src = X := by (focus (rewrite [link, src_linkOf]; rotate_left; exact d; exact Iff.mpr on_iff ⟨src_app η X, tgt_app η X⟩; exact i; with_reducible rfl))
theorem tgt_link : (η.link X).tgt = G.ob X := by (focus (rewrite [link, tgt_linkOf]; rotate_left; exact d; exact Iff.mpr on_iff ⟨src_app η X, tgt_app η X⟩; exact i; with_reducible rfl))
theorem iso_link : (η.link X).iso = η.app X := by (focus (rewrite [link, iso_linkOf]; rotate_left; exact d; exact Iff.mpr on_iff ⟨src_app η X, tgt_app η X⟩; exact i; with_reducible rfl))

theorem rel_link : η.Rel (η.link X) (G.link X) := by
  have := η.dom d
  exact ⟨by exact Eq.trans (src_link d i) (Eq.symm (Map.src_link G this)), by (focus (rewrite [iso_link, src_link, Map.iso_link, id_comp]; rotate_left; exact tgt_app η X; exact this; exact d; exact i; exact d; exact i; with_reducible rfl))⟩
end

theorem IsIso.rel_link (k : η.IsIso) (d : F.Dom X) : η.Rel (η.link X) (G.link X) :=
  Trans.rel_link d (k X d)

theorem IsIso.link_arr (k : η.IsIso) (t : (Arr.On (f)  (X)  (Y)))
    (d : F.Dom X) (e : F.Dom Y) :
    (η.link X).arr (η.link Y) f = G.arr f := by
  (focus (rewrite [(k.rel_link d).arr (k.rel_link e), G.link_arr t (η.dom d) (η.dom e)]; rotate_left; exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff t)) (Eq.symm (src_link d (iso_app k d))), Eq.trans (And.right (Iff.mp on_iff t)) (Eq.symm (src_link e (iso_app k e)))⟩; with_reducible rfl))

theorem IsIso.link_cut [F.PP] [G.PP] (k : η.IsIso) (r : η.Respects)
    (d : F.Dom X) (u : U ≤ X.full) :
    (η.link X).cut U = G.cut U := by
  rw [(k.rel_link d).cut r, G.link_cut (η.dom d) u]

end Conjectures.Bsd.SeedC03.Sheet.Map.Trans
end
-- Cat.Maps.Transfer
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D E : Sheet} {F G : C.Map D}
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

section
variable [F.Full] [F.Faithful]

namespace Link

theorem iso_arr_iff_full (l m : F.Link) (t : (Arr.On (f)  (l.src)  (m.src))) :
    (l.arr m f).Iso ↔ f.Iso := by
  refine ⟨fun i => ?_, l.iso_arr m t⟩
  obtain ⟨g, s, e⟩ := m.arr_surj l (g := (l.arr m f).inv) (by exact Iff.mpr on_iff ⟨Eq.trans (src_inv (arr l m f)) (tgt_arr l m f), Eq.trans (tgt_inv (arr l m f)) (src_arr l m f)⟩)
  constructor
  · apply mono_of_left_inv (g := g)
    (focus (rewrite [← l.arr_inj l, arr_comp _ m, e, i.inv_comp, arr_id_of, src_arr]; rotate_left; exact And.left (Iff.mp on_iff t); exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff t), And.right (Iff.mp on_iff t)⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff s), And.right (Iff.mp on_iff s)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_comp g f) (And.left (Iff.mp on_iff t)), Eq.trans (tgt_comp g f) (And.right (Iff.mp on_iff s))⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Arr.src f)) (And.left (Iff.mp on_iff t)), Eq.trans (tgt_id (Arr.src f)) (And.left (Iff.mp on_iff t))⟩; with_reducible rfl))
  · apply epi_of_right_inv (g := g)
    (focus (rewrite [← m.arr_inj m, arr_comp _ l, e, i.comp_inv, arr_id_of, tgt_arr]; rotate_left; exact And.right (Iff.mp on_iff t); exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff s), And.right (Iff.mp on_iff s)⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff t), And.right (Iff.mp on_iff t)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_comp f g) (And.left (Iff.mp on_iff s)), Eq.trans (tgt_comp f g) (And.right (Iff.mp on_iff t))⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Arr.tgt f)) (And.right (Iff.mp on_iff t)), Eq.trans (tgt_id (Arr.tgt f)) (And.right (Iff.mp on_iff t))⟩; with_reducible rfl))

end Link

variable (F) in
theorem iso_arr_iff_full (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso := by
  (focus (rewrite [← F.link_arr f.on_self, Link.iso_arr_iff_full]; rotate_left; exact Iff.mpr on_iff ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact d; exact e; with_reducible rfl))
end

namespace Trans.IsIso

variable {η : F.Trans G} (i : η.IsIso)

def model (_i : η.IsIso) (X : C.Ob) : G.Link :=
  η.send (F.link X)

theorem rel_model (X : C.Ob) : η.Rel (F.link X) (i.model X) :=
  i.rel_send _

theorem src_model (d : F.Dom X) : (i.model X).src = X :=
  ((i.rel_model X).src.symm).trans (F.src_link d)
theorem tgt_model (d : F.Dom X) : (i.model X).tgt = F.ob X :=
  ((i.rel_model X).tgt.symm).trans (F.tgt_link d)

theorem model_arr (t : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (i.model X).arr (i.model Y) f = F.arr f := by
  (focus (rewrite [← (i.rel_model X).arr (i.rel_model Y), F.link_arr t]; rotate_left; exact d; exact e; exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff t)) (Eq.symm (Map.src_link F d)), Eq.trans (And.right (Iff.mp on_iff t)) (Eq.symm (Map.src_link F e))⟩; with_reducible rfl))

theorem model_cut [F.PP] [G.PP] (r : η.Respects) (d : F.Dom X)
    (u : U ≤ X.full) : (i.model X).cut U = F.cut U := by
  (focus (rewrite [← (i.rel_model X).cut r, F.link_cut]; rotate_left; exact d; exact u; with_reducible rfl))

include i

theorem faithful [G.Faithful] : F.Faithful where
  inj {f g} _ _ _ _ := by
    (focus (rewrite [← (i.model f.src).arr_inj (i.model f.tgt), model_arr, model_arr]; rotate_left; (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.symm (And.left (Iff.mp par_iff auxH3)), Eq.symm (And.right (Iff.mp par_iff auxH3))⟩)); (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH1 _; exact auxH1)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp par_iff auxH3)) (Eq.symm (Eq.trans (src_model i auxH2) (And.left (Iff.mp par_iff auxH3)))), Eq.trans (And.right (Iff.mp par_iff auxH3)) (Eq.symm (Eq.trans (src_model i auxH1) (And.right (Iff.mp par_iff auxH3))))⟩)); (focus (rename_i auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.symm (Eq.trans (src_model i auxH2) (And.left (Iff.mp par_iff auxH3))), Eq.symm (Eq.trans (src_model i auxH1) (And.right (Iff.mp par_iff auxH3)))⟩))))
    assumption

theorem full [G.Full] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (i.model X).arr_surj (i.model Y) (g := g) (by exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff t)) (Eq.symm (tgt_model i d)), Eq.trans (And.right (Iff.mp on_iff t)) (Eq.symm (tgt_model i e))⟩)
    (focus (rewrite [model_arr] at h; rotate_left; exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff s)) (src_model i d), Eq.trans (And.right (Iff.mp on_iff s)) (src_model i e)⟩; exact d; exact e))
    exact ⟨f, by exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff s)) (src_model i d), Eq.trans (And.right (Iff.mp on_iff s)) (src_model i e)⟩, h⟩

theorem essSurj [G.EssSurj] (dom : ∀ X, G.Dom X → F.Dom X) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨m, e⟩ := EssSurj.ess_surj (F := G) Y
    exact ⟨_, (i.rel_pull (dom _ m.dom)).tgt.trans e⟩

theorem exactOn [G.ExactOn] : F.ExactOn where
  short {f g} h d e k := by
    have := h.mid.symm
    have := (i.model f.src).shortExact_arr (i.model f.tgt) (i.model g.tgt)
      (by exact Iff.mpr on_iff ⟨Eq.symm (src_model i d), Eq.symm (src_model i e)⟩) (by exact Iff.mpr on_iff ⟨Eq.trans this (Eq.symm (src_model i e)), Eq.symm (src_model i k)⟩) h
    (focus (rewrite [model_arr, model_arr] at this; rotate_left; (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨auxH0, Eq.refl (tgt g)⟩)); exact e; exact k; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact e))
    exact this

theorem midExact [G.MidExact] : F.MidExact where
  mid {f g} h d e k := by
    have := h.mid.symm
    have := (i.model f.src).exact_arr (i.model f.tgt) (i.model g.tgt)
      (by exact Iff.mpr on_iff ⟨Eq.symm (src_model i d), Eq.symm (src_model i e)⟩) (by exact Iff.mpr on_iff ⟨Eq.trans this (Eq.symm (src_model i e)), Eq.symm (src_model i k)⟩) h
    (focus (rewrite [model_arr, model_arr] at this; rotate_left; (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨auxH0, Eq.refl (tgt g)⟩)); exact e; exact k; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact e))
    exact this

variable [F.PP] [G.PP]

theorem reflects [G.Reflects] (r : η.Respects) : F.Reflects where
  le_of {X} d {U V} u v h := by
    (focus (rewrite [← (i.model X).cut_le_cut, model_cut i r, model_cut i r]; rotate_left; exact d; exact v; exact d; exact u; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full X ≤ Ob.full x) (src_model i d)) (le_refl (Ob.full X)))))
    exact h

theorem cutSurj [G.CutSurj] (r : η.Respects) : F.CutSurj where
  cut_surj X d W w := by
    obtain ⟨U, u, h⟩ := (i.model X).cut_surj (W := W) (by exact le_trans w (Eq.mpr (congrArg (fun x => Ob.full (ob F X) ≤ Ob.full x) (tgt_model i d)) (le_refl (Ob.full (ob F X)))))
    (focus (rewrite [model_cut i r] at h; rotate_left; exact d; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full X) (src_model i d)) (le_refl (Ob.full X)))))
    exact ⟨U, by exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full X) (src_model i d)) (le_refl (Ob.full X))), h⟩

theorem embeds [G.Embeds] (r : η.Respects) : F.Embeds :=
  { toReflects := i.reflects r, toCutSurj := i.cutSurj r }

theorem isEquiv [G.IsEquiv] (r : η.Respects) (dom : ∀ X, G.Dom X → F.Dom X) : F.IsEquiv :=
  { toEmbeds := i.embeds r, toEssSurj := i.essSurj dom }

theorem rect [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Sym] [G.Sym] [G.Rect] (r : η.Respects) (m : η.Monoidal) : F.Rect where
  split_cut X Y d e U V u v := by
    have j : (η.app X * η.app Y).Iso := by (focus (rename_i auxH5 _ _ _ _ _; exact Iso.mul (iso_app i d) (iso_app i e)))
    (focus (rewrite [← j.mono.map_inj, ← map_comp, ← m.split, map_comp, r.map_cut,
      map_mul_cut, r.map_cut, r.map_cut, G.split_cut (η.dom d) (η.dom e)]; rotate_left; exact u; exact v; exact e; exact v; exact d; exact u; (focus (rename_i auxH8 _ _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => cut F U ≤ Ob.full x) (src_app η X)) (cut_le_full F d u))); (focus (rename_i auxH8 _ _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => cut F V ≤ Ob.full x) (src_app η Y)) (cut_le_full F e v))); (focus (rename_i auxH6 auxH5 _ _ auxH2 _ _; exact dom_mul F d e)); (focus (rename_i auxH6 _ auxH4 _ _ _ _; exact Cut.mul_le_full u v)); exact d; exact e; (focus (rename_i auxH8 _ auxH6 auxH5 auxH4 _ auxH2 _ _; exact le_trans (map_le_full (split F X Y) (cut F (U * V))) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (src (app η X * app η Y))) (tgt_split F X Y)) (congrArg (fun x => Ob.full (ob F X * ob F Y) ≤ Ob.full x) (Eq.trans (src_mul (app η X) (app η Y)) (Eq.trans (congrArg (fun x => x * src (app η Y)) (src_app η X)) (congrArg (fun x => ob F X * x) (src_app η Y)))))) (le_refl (Ob.full (ob F X * ob F Y)))))); (focus (rename_i auxH8 _ _ auxH5 _ auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => cut F U * cut F V ≤ Ob.full x) (Eq.trans (src_mul (app η X) (app η Y)) (Eq.trans (congrArg (fun x => x * src (app η Y)) (src_app η X)) (congrArg (fun x => ob F X * x) (src_app η Y))))) (Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v)))); with_reducible rfl))

end Trans.IsIso

section
variable (F : C.Map D) (K : D.Map E) (w : ∀ X, F.Dom X → K.Dom (F.ob X))
include w

theorem faithful_of_comp (h : (K.comp F).Faithful) : F.Faithful where
  inj p d e r :=
    h.inj p ⟨d, w _ d⟩ ⟨e, w _ e⟩ (congrArg K.arr r)

theorem full_of_comp [K.Faithful] (h : (K.comp F).Full) : F.Full where
  surj X Y d e g t := by
    have := w _ d
    have := w _ e
    obtain ⟨f, s, r⟩ := h.surj X Y (by (focus (rename_i auxH0; exact Iff.mpr (comp_dom K F X) ⟨d, auxH0⟩))) (by exact Iff.mpr (comp_dom K F Y) ⟨e, this⟩) (K.arr g) (by exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr K g) (congrArg (fun x => K.5 x) (And.left (Iff.mp on_iff t)))) (Eq.symm (comp_ob K F X)), Eq.trans (Eq.trans (tgt_arr K g) (congrArg (fun x => K.5 x) (And.right (Iff.mp on_iff t)))) (Eq.symm (comp_ob K F Y))⟩)
    exact ⟨f, s, (K.arr_inj (by exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff s)))) (Eq.symm (And.left (Iff.mp on_iff t))), Eq.trans (Eq.trans (tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff s)))) (Eq.symm (And.right (Iff.mp on_iff t)))⟩) (by (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (Eq.trans (src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff s))))) auxH0))) (by exact Eq.mpr (congrArg (fun x => K.1 x) (Eq.trans (tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff s))))) this)).mp r⟩

omit w in
theorem essSurj_of_comp [K.Total] [K.Full] [K.Faithful]
    (h : (K.comp F).EssSurj) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨l, e⟩ := h.ess_surj (K.ob Y)
    obtain ⟨f, t, r⟩ := K.arr_surj (K.dom_all (F.ob l.src)) (K.dom_all Y)
      (g := l.iso) (by exact Iff.mpr on_iff ⟨Eq.trans (Link.src_iso l) (comp_ob K F (Link.src l)), Eq.trans (Link.tgt_iso l) e⟩)
    have i : f.Iso := by (focus (rewrite [← K.iso_arr_iff_full, r]; rotate_left; (focus (rename_i auxH2 _ _; exact dom_all K (src f))); (focus (rename_i auxH2 _ _; exact dom_all K (tgt f))))); exact l.isIso
    exact ⟨⟨l.src, Y, l.dom.1, f, t, i⟩, rfl⟩

variable [K.PP]

theorem exactOn_of_comp [K.Reflects] (h : (K.comp F).ExactOn) : F.ExactOn where
  short s d e k := by
    have := s.mid.symm
    have := w _ d
    have := w _ e
    have := w _ k
    (focus (rewrite [← K.shortExact_arr_iff]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 _ _; exact Eq.trans (tgt_arr F auxH4) (Eq.symm (Eq.trans (src_arr F auxH3) (congrArg (fun x => F.5 x) auxH2))))); (focus (rename_i auxH4 _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => K.1 x) (src_arr F auxH4)) auxH1)); (focus (rename_i auxH4 _ _ _ auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F auxH4)) auxH0)); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F auxH3)) this))))
    exact h.short s (by (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mpr (comp_dom K F (src auxH4)) ⟨d, auxH1⟩))) (by (focus (rename_i auxH4 _ _ _ auxH0; exact Iff.mpr (comp_dom K F (tgt auxH4)) ⟨e, auxH0⟩))) (by (focus (rename_i auxH3 _ _ _; exact Iff.mpr (comp_dom K F (tgt auxH3)) ⟨k, this⟩)))

theorem midExact_of_comp [K.Reflects] (h : (K.comp F).MidExact) : F.MidExact where
  mid s d e k := by
    have := s.mid.symm
    have := w _ d
    have := w _ e
    have := w _ k
    (focus (rewrite [← K.exact_arr_iff]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 _ _; exact Eq.trans (tgt_arr F auxH4) (Eq.symm (Eq.trans (src_arr F auxH3) (congrArg (fun x => F.5 x) auxH2))))); (focus (rename_i auxH4 _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => K.1 x) (src_arr F auxH4)) auxH1)); (focus (rename_i auxH4 _ _ _ auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F auxH4)) auxH0)); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_arr F auxH3)) this))))
    exact h.mid s (by (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mpr (comp_dom K F (src auxH4)) ⟨d, auxH1⟩))) (by (focus (rename_i auxH4 _ _ _ auxH0; exact Iff.mpr (comp_dom K F (tgt auxH4)) ⟨e, auxH0⟩))) (by (focus (rename_i auxH3 _ _ _; exact Iff.mpr (comp_dom K F (tgt auxH3)) ⟨k, this⟩)))

variable [F.PP]

theorem reflects_of_comp (h : (K.comp F).Reflects) : F.Reflects where
  le_of d _ _ u v e := h.le_of ⟨d, w _ d⟩ u v (K.cut_mono e)

theorem cutSurj_of_comp [K.Reflects] (h : (K.comp F).CutSurj) : F.CutSurj where
  cut_surj X d V v := by
    have := w _ d
    obtain ⟨U, u, r⟩ := h.cut_surj X (by exact Iff.mpr (comp_dom K F X) ⟨d, this⟩) (K.cut V) (by (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => cut K V ≤ full x) (comp_ob K F X)) (cut_le_full K this v))))
    exact ⟨U, u, (K.cut_inj this (by (focus (rename_i auxH1 _; exact cut_le_full F d u))) v).mp r⟩

theorem embeds_of_comp [K.Reflects] (h : (K.comp F).Embeds) : F.Embeds where
  toReflects := F.reflects_of_comp K w h.toReflects
  toCutSurj := F.cutSurj_of_comp K w h.toCutSurj

variable [C.Tensor] [D.Tensor] [E.Tensor]
  [C.Rectangle] [D.Rectangle] [E.Rectangle] [F.Sym] [K.Sym]

theorem rect_of_comp [K.Rect] [K.Reflects] (h : (K.comp F).Rect) : F.Rect where
  split_cut X Y d e U V u v := by
    have := w _ d
    have := w _ e
    have := w _ (F.dom_mul d e)
    have i : (K.split (F.ob X) (F.ob Y)).Iso := by (focus (rename_i auxH10 auxH9 _ _ _ _ auxH4 _ _ auxH1 auxH0; exact iso_split K auxH1 auxH0))
    (focus (rewrite [← K.cut_inj (K.dom_mul (w _ d) (w _ e)), ← i.mono.map_inj, K.split_cut,
      cut_map, ← map_comp, ← K.comp_split]; rotate_left; (focus (rename_i auxH11 auxH10 _ _ _ _ auxH5 _ _ _ _ _; exact Eq.mpr (congrArg (fun x => K.1 x) (src_split F X Y)) this)); (focus (rename_i auxH11 auxH10 auxH9 _ _ _ auxH5 auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => K.1 x) (tgt_split F X Y)) (dom_mul K auxH1 auxH0))); (focus (rename_i auxH12 auxH11 auxH10 _ auxH8 _ _ auxH5 _ _ _ _ _; exact Eq.mpr (congrArg (fun x => cut F (U * V) ≤ full x) (src_split F X Y)) (cut_le_full F (dom_mul F d e) (Cut.mul_le_full u v)))); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH12 _ _ _ _ _ _ _ _ _ _ _ _; exact cut_le_full F d u)); (focus (rename_i auxH12 _ _ _ _ _ _ _ _ _ _ _ _; exact cut_le_full F e v)); (focus (rename_i auxH13 auxH12 auxH11 auxH10 auxH9 auxH8 _ _ auxH5 auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut K (map (split F X Y) (cut F (U * V))) ≤ full x) (src_split K (ob F X) (ob F Y))) (cut_le_full K (dom_mul K auxH1 auxH0) (le_trans (map_le_full (split F X Y) (cut F (U * V))) (Eq.mpr (congrArg (fun x => full x ≤ full (ob F X * ob F Y)) (tgt_split F X Y)) (le_refl (full (ob F X * ob F Y)))))))); (focus (rename_i auxH13 auxH12 _ auxH10 auxH9 _ auxH7 _ _ auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut K (cut F U * cut F V) ≤ full x) (src_split K (ob F X) (ob F Y))) (cut_le_full K (dom_mul K auxH1 auxH0) (Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v))))); (focus (rename_i auxH12 auxH11 auxH10 _ auxH8 _ _ auxH5 _ _ _ _ _; exact le_trans (map_le_full (split F X Y) (cut F (U * V))) (Eq.mpr (congrArg (fun x => full x ≤ full (ob F X * ob F Y)) (tgt_split F X Y)) (le_refl (full (ob F X * ob F Y)))))); (focus (rename_i auxH12 _ auxH10 _ _ auxH7 _ _ _ _ _ _ _; exact Cut.mul_le_full (cut_le_full F d u) (cut_le_full F e v)))))
    exact h.split_cut X Y (by (focus (rename_i auxH1 _; exact Iff.mpr (comp_dom K F X) ⟨d, auxH1⟩))) (by (focus (rename_i auxH0; exact Iff.mpr (comp_dom K F Y) ⟨e, auxH0⟩))) _ _ u v

end

end Conjectures.Bsd.SeedC03.Sheet.Map
end
