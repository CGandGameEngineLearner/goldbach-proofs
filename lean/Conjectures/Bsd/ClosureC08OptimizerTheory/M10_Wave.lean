import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04_CatExtra
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04b_MissingDefs
import Conjectures.Bsd.ClosureC08OptimizerTheory.M05_SliceNarrow
import Conjectures.Bsd.ClosureC08OptimizerTheory.M06_SlopeTopo
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07b_PressureSliced
import Conjectures.Bsd.ClosureC08OptimizerTheory.M08_GeomPress
import Conjectures.Bsd.ClosureC08OptimizerTheory.M09_ProfileST

/-!
Auto-ported bundle `M10_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Link --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {C D : Sheet} (F : C.Map D)
variable {f g : C.Arr}

namespace Link
variable {F}

@[simp] theorem src_iso (l : F.Link) : l.iso.src = F.ob l.src := l.iso_on.src
@[simp] theorem tgt_iso (l : F.Link) : l.iso.tgt = l.tgt := l.iso_on.tgt
@[simp] theorem _s_link_dom (l : F.Link) : F.Dom l.src := l.dom
@[simp] theorem _s_link_isIso (l : F.Link) : l.iso.Iso := l.isIso
@[simp] theorem _s_link_mono (l : F.Link) : l.iso.Mono := l.isIso.mono
@[simp] theorem _s_link_epi (l : F.Link) : l.iso.Epi := l.isIso.epi
@[simp] theorem _s_link_inv_iso (l : F.Link) : l.iso.inv.Iso := l.isIso.inv
@[simp] theorem _s_link_inv_mono (l : F.Link) : l.iso.inv.Mono := l.isIso.inv.mono
@[simp] theorem _s_link_inv_epi (l : F.Link) : l.iso.inv.Epi := l.isIso.inv.epi
@[simp] theorem _s_dom_zero {C D : Sheet} (F : C.Map D) : F.Dom 0 := F.dom_zero
@[simp] theorem _s_iso_id {C : Sheet} (X : C.Ob) : X.id.Iso := Ob.iso_id X
@[simp] theorem _s_map_bot {C : Sheet} (f : C.Arr) : f.map ⊥ = ⊥ := Arr.map_bot f
@[simp] theorem _s_map_le_full {C : Sheet} (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := Arr.map_le_full f U
@[simp] theorem _s_comap_le_full {C : Sheet} (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full := Arr.comap_le_full f U
@[simp] theorem _s_im_le_full {C : Sheet} (f : C.Arr) : f.im ≤ f.tgt.full := Arr.im_le_full f
@[simp] theorem _s_ker_le_full {C : Sheet} (f : C.Arr) : f.ker ≤ f.src.full := Arr.ker_le_full f
@[simp] theorem _s_box_le_full {C : Sheet} (X Y : C.Ob) (U V : C.Cut) : X.box Y U V ≤ (X.plus Y).full := Ob.box_le_full U V
@[simp] theorem _s_graph_le_full {C : Sheet} (f : C.Arr) : f.graph ≤ (f.src.plus f.tgt).full := Arr.graph_le_full f

theorem ext {l m : F.Link} (h : l.src = m.src) (e : l.iso = m.iso) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  cases l; cases m
  cases h; cases k; cases e
  rfl

 
def arr (l m : F.Link) (f : C.Arr) : D.Arr :=
  (Arr.comp ((Arr.comp (m.iso) (F.arr f))) (l.iso.inv))

@[simp] theorem src_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).src = l.tgt := by simp [arr]
@[simp] theorem tgt_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).tgt = m.tgt := by simp [arr]
theorem arr_on (l m : F.Link) (f : C.Arr) : (Arr.On (l.arr m f) (l.tgt) (m.tgt)) := ⟨src_arr .., tgt_arr ..⟩

theorem arr_iso (l m : F.Link) (h : f.src = l.src) :
    (Arr.comp (l.arr m f) (l.iso)) = (Arr.comp (m.iso) (F.arr f)) := by
  focus (rewrite [arr, comp_assoc, comp_assoc, l.isIso.inv_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 
theorem arr_eq (l m : F.Link) (h : f.src = l.src)
    {g : D.Arr} (k : g.src = l.tgt)
    (e : (Arr.comp (g) (l.iso)) = (Arr.comp (m.iso) (F.arr f))) : l.arr m f = g := by
  apply l.isIso.epi.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [arr_iso, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem arr_zero (l m : F.Link) :
    l.arr m (l.src.zero m.src) = l.tgt.zero m.tgt := by
  simp [arr, F.arr_zero l.dom m.dom, comp_zero, zero_comp]

@[simp] theorem arr_id (l : F.Link) :
    l.arr l l.src.id = l.tgt.id := by
  rw [arr, F.arr_id l.dom, comp_id (by simp), l.isIso.comp_inv, tgt_iso]

theorem arr_id_of (l : F.Link) {X} (h : X = l.src) :
    l.arr l X.id = l.tgt.id := h ▸ arr_id _
theorem arr_zero_of (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    l.arr m (X.zero Y) = l.tgt.zero m.tgt := by subst X Y; exact arr_zero ..

theorem arr_comp (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (m.src) (n.src))) :
    l.arr n ((Arr.comp (g) (f))) = (Arr.comp (m.arr n g) (l.arr m f)) := by
  apply arr_eq _ _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [comp_assoc, arr_iso, ← comp_assoc, arr_iso, comp_assoc, F.arr_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_add (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (l.src) (m.src))) :
    l.arr m (f + g) = l.arr m f + l.arr m g := by
  apply arr_eq _ _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [add_comp, arr_iso, arr_iso, F.arr_add, comp_add]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_neg (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) :
    l.arr m (-f) = -l.arr m f := by
  rw [arr, arr, F.arr_neg (hf.src.symm ▸ l.dom) (hf.tgt.symm ▸ m.dom), comp_neg, neg_comp]

theorem arr_sub (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (l.src) (m.src))) :
    l.arr m (f - g) = l.arr m f - l.arr m g := by
  change l.arr m (f + -g) = l.arr m f + -l.arr m g
  focus (rewrite [arr_add, arr_neg]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem iso_arr (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (i : f.Iso) :
    (l.arr m f).Iso := by
  unfold arr
  exact (m.isIso.comp (F.iso_arr i (hf.src.symm ▸ l.dom)) (by simp [hf.tgt])).comp l.isIso.inv (by simp [hf.src])

theorem arr_inv (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (i : f.Iso) :
    m.arr l f.inv = (l.arr m f).inv := by
  have hi : (F.arr f).Iso := F.iso_arr i (hf.src.symm ▸ l.dom)
  rw [arr, arr, F.arr_inv i (hf.src.symm ▸ l.dom),
    inv_comp_eq (m.isIso.comp hi (by simp [hf.tgt])) l.isIso.inv (by simp [hf.src]),
    inv_comp_eq m.isIso hi (by simp [hf.tgt]),
    l.isIso.inv_inv, comp_assoc]

 
def cmp (l m : F.Link) : D.Arr := (Arr.comp (m.iso) (l.iso.inv))
@[simp] theorem src_cmp (l m : F.Link) : (l.cmp m).src = l.tgt := by simp [cmp]
@[simp] theorem tgt_cmp (l m : F.Link) : (l.cmp m).tgt = m.tgt := by simp [cmp]
theorem iso_cmp (l m : F.Link) (h : l.src = m.src) : (l.cmp m).Iso := by
  unfold cmp; exact m.isIso.comp l.isIso.inv (by simp [h])
theorem cmp_iso (l m : F.Link) (h : l.src = m.src) :
    (Arr.comp (l.cmp m) (l.iso)) = m.iso := by
  focus (rewrite [cmp, comp_assoc, l.isIso.inv_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
theorem arr_id_cmp (l m : F.Link) {X} (h : X = l.src) :
    l.arr m X.id = l.cmp m := by
  rw [arr, F.arr_id (h ▸ l.dom), h, comp_assoc, id_comp (by simp), cmp]
@[simp] theorem cmp_self (l : F.Link) : l.cmp l = l.tgt.id := by
  rw [cmp, l.isIso.comp_inv, tgt_iso]
theorem cmp_cmp (l m n : F.Link) (h : l.src = m.src) :
    (Arr.comp (m.cmp n) (l.cmp m)) = l.cmp n := by
  unfold cmp
  focus (rewrite [comp_assoc, ← comp_assoc m.iso.inv, m.isIso.inv_comp, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
theorem inv_cmp (l m : F.Link) (h : l.src = m.src) :
    (l.cmp m).inv = m.cmp l := by
  rw [cmp, inv_comp_eq m.isIso l.isIso.inv (by simp [h]), l.isIso.inv_inv, cmp]

theorem cmp_arr (l m n : F.Link) (h : f.tgt = m.src) :
    (Arr.comp (m.cmp n) (l.arr m f)) = l.arr n f := by
  calc Arr.comp (m.cmp n) (l.arr m f)
      = Arr.comp (Arr.comp n.iso m.iso.inv) (Arr.comp (Arr.comp m.iso (F.arr f)) l.iso.inv) := by
          rw [cmp, arr]
    _ = Arr.comp (Arr.comp n.iso m.iso.inv) (Arr.comp m.iso (Arr.comp (F.arr f) l.iso.inv)) := by
          rw [comp_assoc m.iso (F.arr f) l.iso.inv]
    _ = Arr.comp n.iso (Arr.comp m.iso.inv (Arr.comp m.iso (Arr.comp (F.arr f) l.iso.inv))) := comp_assoc ..
    _ = Arr.comp n.iso (Arr.comp (Arr.comp m.iso.inv m.iso) (Arr.comp (F.arr f) l.iso.inv)) := by
          rw [← comp_assoc m.iso.inv]
    _ = Arr.comp n.iso (Arr.comp (F.ob m.src).id (Arr.comp (F.arr f) l.iso.inv)) := by
          rw [m.isIso.inv_comp, src_iso]
    _ = Arr.comp n.iso (Arr.comp (F.arr f) l.iso.inv) := by
          rw [id_comp (by simp [h])]
    _ = l.arr n f := by rw [arr, comp_assoc]
theorem arr_cmp (l m n : F.Link) (h : l.src = m.src) (f : C.Arr) :
    (Arr.comp (m.arr n f) (l.cmp m)) = l.arr n f := by
  focus (rewrite [arr, cmp, comp_assoc, comp_assoc, ← comp_assoc m.iso.inv,
    m.isIso.inv_comp, id_comp, arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem eq_of_cmp {l m : F.Link} (h : l.src = m.src) (e : l.cmp m = l.tgt.id) :
    l = m := by
  apply ext h
  have k := l.cmp_iso m h
  rwa [e, id_comp (tgt_iso l)] at k

end Link

instance : Zero F.Link :=
  ⟨⟨0, 0, F.dom_zero, (F.ob 0).zero 0, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), F.zero_iso⟩⟩
instance : Inhabited F.Link := ⟨0⟩

@[simp] theorem Link.src_zero : (0 : F.Link).src = 0 := rfl
@[simp] theorem Link.tgt_zero : (0 : F.Link).tgt = 0 := rfl
theorem Link.iso_zero : (0 : F.Link).iso = (F.ob 0).zero 0 := rfl

open Classical in
 
def linkOf (X : C.Ob) (Y : D.Ob) (i : D.Arr) : F.Link :=
  if h : F.Dom X ∧ ((Arr.On (i) (F.ob X) (Y))) ∧ i.Iso then
    ⟨X, Y, h.1, i, h.2.1, h.2.2⟩ else 0

 
def link (X : C.Ob) : F.Link := F.linkOf X (F.ob X) (F.ob X).id

section
variable {X Y : C.Ob} {Z : D.Ob} {i : D.Arr}

theorem linkOf_eq (d : F.Dom X) (h : (Arr.On (i) (F.ob X) (Z))) (u : i.Iso) :
    F.linkOf X Z i = ⟨X, Z, d, i, h, u⟩ := by
  unfold linkOf; exact dite_eq_left ⟨d, h, u⟩
theorem src_linkOf (d : F.Dom X) (h : (Arr.On (i) (F.ob X) (Z))) (u : i.Iso) :
    (F.linkOf X Z i).src = X := by rw [F.linkOf_eq d h u]
@[simp] theorem src_link (d : F.Dom X) :
    (F.link X).src = X := F.src_linkOf d (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
theorem tgt_linkOf (d : F.Dom X) (h : (Arr.On (i) (F.ob X) (Z))) (u : i.Iso) :
    (F.linkOf X Z i).tgt = Z := by rw [F.linkOf_eq d h u]
@[simp] theorem tgt_link (d : F.Dom X) :
    (F.link X).tgt = F.ob X := F.tgt_linkOf d (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
theorem iso_linkOf (d : F.Dom X) (h : (Arr.On (i) (F.ob X) (Z))) (u : i.Iso) :
    (F.linkOf X Z i).iso = i := by rw [F.linkOf_eq d h u]
@[simp] theorem iso_link (d : F.Dom X) :
    (F.link X).iso = (F.ob X).id := F.iso_linkOf d (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem link_arr (h : (Arr.On (f) (X) (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (F.link X).arr (F.link Y) f = F.arr f := by
  apply Link.arr_eq _ _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [iso_link, iso_link, comp_id, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem link_cmp (l : F.Link) : (F.link l.src).cmp l = l.iso := by
  have h := Link.cmp_iso (F.link l.src) l (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rwa [iso_link F l.dom, comp_id (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))] at h

theorem link_zero [F.StrictAdd] : F.link 0 = 0 := by
  refine Link.ext (src_link F F.dom_zero) ?_
  rw [iso_link F F.dom_zero, Link.iso_zero, ob_zero]
  refine Arr.ext rfl rfl fun x => ?_
  have hx := (0 : D.Ob).id_mem x; rw [Ob.full_zero, Cut.mem_bot] at hx; exact hx

end

variable {F}
namespace Link

 
theorem ext_mono {l m n : F.Link} (h : l.src = m.src)
    (e : l.arr n f = m.arr n f) (u : (m.arr n f).Mono) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.src e
  apply eq_of_cmp h
  apply u.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [comp_id, arr_cmp, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 
theorem ext_epi {l m n : F.Link} (h : l.src = m.src) (t : f.tgt = m.src)
    (e : n.arr l f = n.arr m f) (u : (n.arr m f).Epi) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  apply Eq.symm
  apply eq_of_cmp h.symm
  apply u.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [id_comp, cmp_arr, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ext_zero {l m : F.Link} (h : l.src = m.src) (k : l.tgt = m.tgt)
    (z : l.tgt.full = ⊥) : l = m := by
  refine ext h (Arr.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) fun x => ?_)
  have a := l.iso_on.apply_mem x
  have b := m.iso_on.apply_mem x
  rw [← k] at b
  rw [z, Cut.mem_bot] at a b
  exact a.trans b.symm

theorem eq_zero {l : F.Link} (h : l.src = 0) (k : l.tgt = 0) : l = 0 :=
  ext_zero (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by simp [k])

 
def step (l : F.Link) (f : C.Arr) (g : D.Arr) : F.Link :=
  F.linkOf f.tgt g.tgt ((Arr.comp ((Arr.comp (g) (l.iso))) ((F.arr f).inv)))

section
variable (l : F.Link) {g : D.Arr} (hf : f.src = l.src) (hg : g.src = l.tgt)
    (i : f.Iso) (j : g.Iso)
include hf hg i j

theorem src_step : (l.step f g).src = f.tgt :=
  F.src_linkOf (F.dom_iso i (hf.symm ▸ l.dom)) ⟨by simp [hf], by simp [hg]⟩ ((j.comp l.isIso (by simp [hg])).comp (F.iso_arr i (hf.symm ▸ l.dom)).inv (by simp [hf]))
theorem tgt_step : (l.step f g).tgt = g.tgt :=
  F.tgt_linkOf (F.dom_iso i (hf.symm ▸ l.dom)) ⟨by simp [hf], by simp [hg]⟩ ((j.comp l.isIso (by simp [hg])).comp (F.iso_arr i (hf.symm ▸ l.dom)).inv (by simp [hf]))
theorem iso_step : (l.step f g).iso = (Arr.comp ((Arr.comp (g) (l.iso))) ((F.arr f).inv)) :=
  F.iso_linkOf (F.dom_iso i (hf.symm ▸ l.dom)) ⟨by simp [hf], by simp [hg]⟩ ((j.comp l.isIso (by simp [hg])).comp (F.iso_arr i (hf.symm ▸ l.dom)).inv (by simp [hf]))
theorem arr_step : l.arr (l.step f g) f = g := by
  apply arr_eq _ _ hf hg
  have hi := F.iso_arr i (hf.symm ▸ l.dom)
  rw [iso_step l hf hg i j, comp_assoc, comp_assoc, hi.inv_comp, comp_id (by simp [hf])]
end

instance : HasPlus F.Link :=
  ⟨fun l m => ⟨(HasPlus.plus (l.src) (m.src)), (HasPlus.plus (l.tgt) (m.tgt)), F.dom_plus l.dom m.dom,
    (Arr.comp (((HasPlus.plus (l.iso) (m.iso)))) (F.addator l.src m.src)),
    ⟨by simp, by simp⟩,
    (l.isIso.plus m.isIso).comp (F.iso_addator l.dom m.dom) (by simp)⟩⟩

@[simp] theorem src_plus (l m : F.Link) : ((HasPlus.plus (l) (m))).src = (HasPlus.plus (l.src) (m.src)) := rfl
@[simp] theorem tgt_plus (l m : F.Link) : ((HasPlus.plus (l) (m))).tgt = (HasPlus.plus (l.tgt) (m.tgt)) := rfl
theorem iso_plus (l m : F.Link) :
    ((HasPlus.plus (l) (m))).iso = (Arr.comp (((HasPlus.plus (l.iso) (m.iso)))) (F.addator l.src m.src)) := rfl

@[simp] theorem arr_fst (l m : F.Link) :
    ((HasPlus.plus (l) (m))).arr l (l.src.fst m.src) = l.tgt.fst m.tgt := by
  apply arr_eq _ _ (by simp) (by simp)
  rw [iso_plus, ← comp_assoc, hp_arr_eq, Arr.fst_plus l.tgt_iso m.tgt_iso, comp_assoc, src_iso, src_iso, fst_addator]

@[simp] theorem arr_snd (l m : F.Link) :
    ((HasPlus.plus (l) (m))).arr m (l.src.snd m.src) = l.tgt.snd m.tgt := by
  apply arr_eq _ _ (by simp) (by simp)
  rw [iso_plus, ← comp_assoc, hp_arr_eq, Arr.snd_plus l.tgt_iso m.tgt_iso, comp_assoc, src_iso, src_iso, snd_addator]

@[simp] theorem arr_inl (l m : F.Link) :
    l.arr ((HasPlus.plus (l) (m))) (l.src.inl m.src) = l.tgt.inl m.tgt := by
  apply arr_eq _ _ (by simp) (by simp)
  rw [iso_plus, comp_assoc, addator_inl F l.dom m.dom, hp_arr_eq, Arr.plus_inl l.src_iso m.src_iso, tgt_iso, tgt_iso]

@[simp] theorem arr_inr (l m : F.Link) :
    m.arr ((HasPlus.plus (l) (m))) (l.src.inr m.src) = l.tgt.inr m.tgt := by
  apply arr_eq _ _ (by simp) (by simp)
  rw [iso_plus, comp_assoc, addator_inr F l.dom m.dom, hp_arr_eq, Arr.plus_inr l.src_iso m.src_iso, tgt_iso, tgt_iso]

variable {X Y : C.Ob}
theorem arr_fst_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l) (m))).arr l (X.fst Y) = l.tgt.fst m.tgt := by subst X Y; exact arr_fst l m
theorem arr_snd_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l) (m))).arr m (X.snd Y) = l.tgt.snd m.tgt := by subst X Y; exact arr_snd l m
theorem arr_inl_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    l.arr ((HasPlus.plus (l) (m))) (X.inl Y) = l.tgt.inl m.tgt := by subst X Y; exact arr_inl l m
theorem arr_inr_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    m.arr ((HasPlus.plus (l) (m))) (X.inr Y) = l.tgt.inr m.tgt := by subst X Y; exact arr_inr l m

theorem arr_pair (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src))) (hg : (Arr.On (g) (l.src) (n.src))) :
    l.arr ((HasPlus.plus (m) (n))) (f.pair g) = (l.arr m f).pair (l.arr n g) := by
  focus (rewrite [pair, arr_add, arr_comp _ m, arr_comp _ n, arr_inl_of, arr_inr_of,
    pair, tgt_arr, tgt_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_copair (l m n : F.Link) (hf : (Arr.On (f) (l.src) (n.src))) (hg : (Arr.On (g) (m.src) (n.src))) :
    ((HasPlus.plus (l) (m))).arr n (f.copair g) = (l.arr n f).copair (m.arr n g) := by
  focus (rewrite [copair, arr_add, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    copair, src_arr, src_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_plus (l m n p : F.Link)
    (hf : (Arr.On (f) (l.src) (n.src))) (hg : (Arr.On (g) (m.src) (p.src))) :
    ((HasPlus.plus (l) (m))).arr ((HasPlus.plus (n) (p))) ((HasPlus.plus (f) (g))) = (HasPlus.plus (l.arr n f) (m.arr p g)) := by
  focus (rewrite [plus_eq_pair f, arr_pair, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    plus_eq_pair (l.arr n f), src_arr, src_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cmp_plus (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    ((HasPlus.plus (l) (m))).cmp ((HasPlus.plus (n) (p))) = (HasPlus.plus (l.cmp n) (m.cmp p)) := by
  focus (rewrite [← arr_id_cmp _ _ rfl, src_plus, ← id_plus_id, arr_plus, arr_id_cmp, arr_id_cmp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem eq_plus {l m n : F.Link} (h : n.src = (HasPlus.plus (l.src) (m.src)))
    (fst : n.arr l (l.src.fst m.src) = l.tgt.fst m.tgt)
    (snd : n.arr m (l.src.snd m.src) = l.tgt.snd m.tgt) : n = (HasPlus.plus (l) (m)) := by
  have k : n.tgt = (HasPlus.plus (l.tgt) (m.tgt)) := by simpa using congrArg Arr.src fst
  apply eq_of_cmp (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  apply tgt_plus_ext (X := l.tgt) (Y := m.tgt) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  · focus (rewrite [comp_id, ← arr_fst, arr_cmp, fst, arr_fst]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [comp_id, ← arr_snd, arr_cmp, snd, arr_snd]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

variable (F)
variable {X Y : C.Ob}

theorem iso_plus_link (d : F.Dom X) (e : F.Dom Y) :
    ((HasPlus.plus (F.link X) (F.link Y))).iso = F.addator X Y := by
  focus (rewrite [Link.iso_plus, iso_link, iso_link, id_plus_id, id_comp, src_link, src_link]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem link_plus [F.StrictAdd] (d : F.Dom X) (e : F.Dom Y) :
    F.link ((HasPlus.plus (X) (Y))) = (HasPlus.plus (F.link X) (F.link Y)) := by
  apply Link.ext (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [iso_link, iso_plus_link, addator_eq_id, ob_plus]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem addator_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr (f.pair g))) = (F.arr f).pair (F.arr g) := by
  have s := Link.arr_iso (F.link f.src) ((HasPlus.plus (F.link f.tgt) (F.link g.tgt)))
    (f := f.pair g) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [Link.arr_pair, link_arr, link_arr, iso_link, comp_id, iso_plus_link] at s; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  try exact s.symm

theorem copair_addator (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    (Arr.comp ((F.arr f).copair (F.arr g)) (F.addator f.src g.src)) = F.arr (f.copair g) := by
  have s := Link.arr_iso ((HasPlus.plus (F.link f.src) (F.link g.src))) (F.link f.tgt)
    (f := f.copair g) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [Link.arr_copair, link_arr, link_arr, iso_link, id_comp, iso_plus_link] at s; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  try exact s

theorem addator_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr ((HasPlus.plus (f) (g))))) =
      (Arr.comp (((HasPlus.plus (F.arr f) (F.arr g)))) (F.addator f.src g.src)) := by
  have s := Link.arr_iso ((HasPlus.plus (F.link f.src) (F.link g.src))) ((HasPlus.plus (F.link f.tgt) (F.link g.tgt)))
    (f := (HasPlus.plus (f) (g))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [Link.arr_plus, link_arr, link_arr, iso_plus_link, iso_plus_link] at s; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  try exact s.symm

variable [F.StrictAdd]

theorem arr_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  rw [← addator_pair F h d e k, addator_eq_id F e k, id_comp (by rw [F.tgt_arr, Arr.tgt_pair, ← hp_ob_eq, ob_plus F e k])]

theorem arr_copair (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    F.arr (f.copair g) = (F.arr f).copair (F.arr g) := by
  rw [← copair_addator F h d e k, addator_eq_id F d e, comp_id (by simp [hp_ob_eq, ob_plus F d e])]

theorem arr_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    F.arr ((HasPlus.plus (f) (g))) = (HasPlus.plus (F.arr f) (F.arr g)) := by
  have h := F.addator_plus d e k j
  have ht' : (F.arr (HasPlus.plus f g)).tgt = (F.ob f.tgt).plus (F.ob g.tgt) := by
    rw [F.tgt_arr, show (HasPlus.plus f g).tgt = HasPlus.plus f.tgt g.tgt from Arr.tgt_plus f g, ob_plus F e j, hp_ob_eq]
  have hs' : (HasPlus.plus (F.arr f) (F.arr g)).src = (F.ob f.src).plus (F.ob g.src) := by
    rw [show (HasPlus.plus (F.arr f) (F.arr g)).src = HasPlus.plus (F.arr f).src (F.arr g).src from Arr.src_plus _ _, F.src_arr, F.src_arr, hp_ob_eq]
  rw [← hp_ob_eq] at ht' hs'
  rw [addator_eq_id F e j, addator_eq_id F d k, id_comp ht', comp_id hs'] at h
  exact h

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {C D E : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

section
variable [F.PP]

@[simp] theorem cut_bot : F.cut ⊥ = ⊥ := PP.bot

theorem cut_sup (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V := PP.sup _ _

theorem cut_finset_sup {ι : Type*} (s : Finset ι) (U : ι → C.Cut) :
    F.cut (s.sup U) = s.sup (fun i => F.cut (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [cut_sup, ih]

@[simp] theorem cut_full (d : F.Dom X) : F.cut X.full = (F.ob X).full := PP.full X d

theorem cut_mono : Monotone F.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_le_full (d : F.Dom X) (u : U ≤ X.full) : F.cut U ≤ (F.ob X).full := by
  rw [← F.cut_full d]; exact F.cut_mono u

theorem cut_le_src (d : F.Dom f.src) (u : U ≤ f.src.full) :
    F.cut U ≤ (F.arr f).src.full := by rw [src_arr]; exact F.cut_le_full d u
theorem cut_le_tgt (d : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut U ≤ (F.arr f).tgt.full := by rw [tgt_arr]; exact F.cut_le_full d u

theorem cut_inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := PP.inf _ _ d u v
theorem cut_map (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) := PP.map _ _ d e u
theorem cut_comap (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) := PP.comap _ _ d e u
theorem cut_im (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.im = (F.arr f).im := by focus (rewrite [im, cut_map, cut_full, map_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
theorem cut_ker (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.ker = (F.arr f).ker := by focus (rewrite [ker, cut_comap, cut_bot, comap_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance (priority := 100) : F.MidExact where
  mid h d e k := by
    have m := h.mid
    exact ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), by rw [← cut_im F d e, h.eq, cut_ker F (m ▸ e) k]⟩

end

theorem exact_arr [F.MidExact] (h : Exact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) := MidExact.mid h d e k

theorem shortExact_arr [F.ExactOn] (h : ShortExact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) := ExactOn.short h d e k

theorem mono_arr [F.MidExact] (h : f.Mono) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono := by
  have k : Exact (f.src.zero f.src) f := ⟨rfl, by rw [im_zero, h.ker]⟩
  rw [Mono, ← (F.exact_arr k d d e).eq, F.arr_zero d d, im_zero]

theorem epi_arr [F.MidExact] (h : f.Epi) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi := by
  have k : Exact f (f.tgt.zero f.tgt) := ⟨rfl, by rw [ker_zero, h.im]⟩
  rw [Epi, (F.exact_arr k d e e).eq, F.arr_zero e e, ker_zero, tgt_arr]

instance (priority := 100) [F.MidExact] : F.ExactOn where
  short h d e k := ⟨F.exact_arr h.toExact d e k, F.mono_arr h.mono d e,
    F.epi_arr h.epi (h.mid ▸ e) k⟩

namespace Link
variable {F}

theorem im_arr (l m : F.Link) (h : f.src = l.src) :
    (l.arr m f).im = m.iso.map (F.arr f).im := by
  rw [arr, l.isIso.inv.epi.im_comp (by simp [h]), Arr.im_comp]

theorem ker_arr (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    (l.arr m f).ker = l.iso.map (F.arr f).ker := by
  rw [arr, ker_comp (by simp [h.src]), m.isIso.mono.ker_comp (by simp [h.tgt]), l.isIso.comap_inv]

private theorem exact_arr_aux (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (hg : (Arr.On (g) (m.src) (n.src))) (h : Exact (F.arr f) (F.arr g)) :
    Exact (l.arr m f) (m.arr n g) :=
  ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), by focus (rewrite [im_arr, ker_arr, h.eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))⟩

theorem exact_arr [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (hg : (Arr.On (g) (m.src) (n.src))) (h : Exact f g) :
    Exact (l.arr m f) (m.arr n g) :=
  exact_arr_aux l m n hf hg (F.exact_arr h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem shortExact_arr [F.ExactOn] (l m n : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (hg : (Arr.On (g) (m.src) (n.src))) (h : ShortExact f g) :
    ShortExact (l.arr m f) (m.arr n g) := by
  have k := F.shortExact_arr h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  have := k.mono
  have := k.epi
  exact ⟨exact_arr_aux l m n hf hg k.toExact,
    by unfold arr; exact (m.isIso.mono.comp k.mono (by simp [hf.tgt])).comp l.isIso.inv.mono (by simp [hf.src]),
    by unfold arr; exact (n.isIso.epi.comp k.epi (by simp [hg.tgt])).comp m.isIso.inv.epi (by simp [hg.src])⟩

theorem mono_arr [F.MidExact] (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (h : f.Mono) : (l.arr m f).Mono := by
  unfold arr
  exact (m.isIso.mono.comp (F.mono_arr h (hf.src.symm ▸ l.dom) (hf.tgt.symm ▸ m.dom)) (by simp [hf.tgt])).comp l.isIso.inv.mono (by simp [hf.src])

theorem epi_arr [F.MidExact] (l m : F.Link) (hf : (Arr.On (f) (l.src) (m.src)))
    (h : f.Epi) : (l.arr m f).Epi := by
  unfold arr
  exact (m.isIso.epi.comp (F.epi_arr h (hf.src.symm ▸ l.dom) (hf.tgt.symm ▸ m.dom)) (by simp [hf.tgt])).comp l.isIso.inv.epi (by simp [hf.src])

variable [F.PP]

theorem cut_le_full (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := by
  unfold cut; rw [← l.tgt_iso]; exact l.iso.map_le_full _

theorem cut_inf_src (l : F.Link) (U : C.Cut) : l.cut (U ⊓ l.src.full) = l.cut U := by
  simp [cut]

theorem cut_eq (l : F.Link) (h : U ≤ l.src.full) : l.cut U = l.iso.map (F.cut U) := by
  rw [cut, inf_eq_left.mpr h]

@[simp] theorem cut_bot (l : F.Link) : l.cut ⊥ = ⊥ := by simp [cut]

theorem cut_sup (l : F.Link) (U V : C.Cut) :
    l.cut (U ⊔ V) = l.cut U ⊔ l.cut V := by
  unfold cut
  rw [Cut.sup_inf_full_distrib, F.cut_sup, map_sup]

theorem cut_mono (l : F.Link) : Monotone l.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_finset_sup {ι : Type*} (l : F.Link) (s : Finset ι) (U : ι → C.Cut) :
    l.cut (s.sup U) = s.sup (fun i => l.cut (U i)) := by
  unfold cut
  rw [Cut.finset_sup_inf_full_distrib, F.cut_finset_sup, map_finset_sup]

theorem cut_inf (l : F.Link) (U V : C.Cut) :
    l.cut (U ⊓ V) = l.cut U ⊓ l.cut V := by
  unfold cut
  rw [← l.isIso.mono.map_inf, ← F.cut_inf l.dom inf_le_right inf_le_right, inf_inf_inf_comm U _ V, inf_idem]

@[simp] theorem cut_full (l : F.Link) : l.cut l.src.full = l.tgt.full := by
  rw [cut_eq l le_rfl, F.cut_full l.dom, map_full l.src_iso, l.isIso.epi.im, tgt_iso]

theorem cut_full_of (l : F.Link) (h : X = l.src) :
    l.cut X.full = l.tgt.full := h ▸ cut_full l

theorem comap_cut (l : F.Link) (U : C.Cut) :
    l.iso.comap (l.cut U) = F.cut (U ⊓ l.src.full) := by
  rw [cut, l.isIso.mono.comap_map (by rw [l.src_iso]; exact F.cut_le_full l.dom inf_le_right)]

theorem cut_map (l m : F.Link) (U : C.Cut) (h : (Arr.On (f) (l.src) (m.src))) :
    m.cut (f.map U) = (l.arr m f).map (l.cut U) := by
  rw [cut_eq m (h.tgt ▸ f.map_le_full U), cut,
      ← Arr.map_comp (l.arr m f) l.iso,
      arr_iso l m h.src,
      Arr.map_comp m.iso (F.arr f),
      ← h.src,
      ← F.cut_map (h.src.symm ▸ l.dom) (h.tgt.symm ▸ m.dom) inf_le_right,
      map_inf_src]

theorem cut_comap (l m : F.Link) (U : C.Cut) (h : (Arr.On (f) (l.src) (m.src))) :
    l.cut (f.comap U) = (l.arr m f).comap (m.cut U) := by
  apply (l.isIso.epi.comap_inj (by rw [l.tgt_iso]; exact l.cut_le_full _) (by rw [l.tgt_iso, ← Link.src_arr l m f]; exact (l.arr m f).comap_le_full _)).mp
  rw [comap_cut, inf_eq_left.mpr (by rw [← h.src]; exact f.comap_le_full U),
      ← comap_comp (by simp [h.src]), arr_iso l m h.src, comap_comp (by simp [h.tgt]),
      comap_cut, ← h.tgt, ← F.cut_comap (h.src.symm ▸ l.dom) (h.tgt.symm ▸ m.dom) inf_le_right,
      comap_inf_tgt]

theorem cut_im (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    m.cut f.im = (l.arr m f).im := by
  rw [cut_eq m (h.tgt ▸ f.im_le_full), F.cut_im (h.src.symm ▸ l.dom) (h.tgt.symm ▸ m.dom), im_arr l m h.src]

theorem cut_ker (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    l.cut f.ker = (l.arr m f).ker := by
  rw [cut_eq l (h.src ▸ f.ker_le_full), F.cut_ker (h.src.symm ▸ l.dom) (h.tgt.symm ▸ m.dom), ker_arr l m h]

theorem cmp_cut (l m : F.Link) (U : C.Cut) (h : l.src = m.src) :
    (l.cmp m).map (l.cut U) = m.cut U := by
  unfold cut
  focus (rewrite [← map_comp, cmp_iso, h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_box (l m : F.Link) (U V : C.Cut) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l) (m))).cut (X.box Y U V) = l.tgt.box m.tgt (l.cut U) (m.cut V) := by
  focus (rewrite [box, cut_sup, cut_map l, cut_map m, arr_inl_of, arr_inr_of, box]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_graph (l m : F.Link) (h : (Arr.On (f) (l.src) (m.src))) :
    ((HasPlus.plus (l) (m))).cut f.graph = (l.arr m f).graph := by
  focus (rewrite [graph, cut_im l, arr_pair, arr_id_of, graph, src_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

section
variable [F.PP]

theorem link_cut (d : F.Dom X) (u : U ≤ X.full) : (F.link X).cut U = F.cut U := by
  rw [Link.cut_eq (F.link X) (by rw [src_link F d]; exact u), iso_link F d, map_id, inf_eq_left.mpr (F.cut_le_full d u)]

theorem addator_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.addator X Y).map (F.cut (X.box Y U V)) =
      (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  focus (rewrite [← iso_plus_link, ← Link.cut_eq, Link.cut_box, link_cut, link_cut, tgt_link, tgt_link]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem addator_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.addator f.src f.tgt).map (F.cut f.graph) = (F.arr f).graph := by
  focus (rewrite [← iso_plus_link, ← Link.cut_eq, Link.cut_graph, link_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable [F.StrictAdd]

theorem cut_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (X.box Y U V) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  focus (rewrite [box, cut_sup, cut_map, cut_map, arr_inl, arr_inr, box]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.graph = (F.arr f).graph := by
  focus (rewrite [graph, cut_im, arr_pair, arr_id, graph, src_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

section
variable (P : C.Ob → Prop) [AdditiveDomain P]
instance : (inclusion P).PP where
  cut U := U
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ _ _ _ _ := rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl
@[simp] theorem inclusion_cut (U) : (inclusion P).cut U = U := rfl
end

section
variable (G : D.Map E)

instance [F.ExactOn] [G.ExactOn] : (G.comp F).ExactOn where
  short h d e k := G.shortExact_arr (F.shortExact_arr h d.1 e.1 k.1) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

instance [F.MidExact] [G.MidExact] : (G.comp F).MidExact where
  mid h d e k := G.exact_arr (F.exact_arr h d.1 e.1 k.1) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

instance [F.PP] [G.PP] : (G.comp F).PP where
  cut U := G.cut (F.cut U)
  bot := by simp
  sup _ _ := by simp [cut_sup]
  full _ d := by rw [F.cut_full d.1, G.cut_full d.2, comp_ob]
  inf _ _ _ d u v := by rw [F.cut_inf d.1 u v, G.cut_inf d.2 (F.cut_le_full d.1 u) (F.cut_le_full d.1 v)]
  map _ _ d e u := by rw [F.cut_map d.1 e.1 u, G.cut_map (by rw [F.src_arr]; exact d.2) (by rw [F.tgt_arr]; exact e.2) (F.cut_le_src d.1 u), comp_arr]
  comap _ _ d e u := by rw [F.cut_comap d.1 e.1 u, G.cut_comap (by rw [F.src_arr]; exact d.2) (by rw [F.tgt_arr]; exact e.2) (F.cut_le_tgt e.1 u), comp_arr]

@[simp] theorem comp_cut (G : D.Map E) (F : C.Map D) [F.PP] [G.PP] (U) :
    (G.comp F).cut U = G.cut (F.cut U) := rfl
end

 
structure PPData where
  cut : C.Ob → C.Cut → D.Cut
  bot {X : C.Ob} : F.Dom X → cut X ⊥ = ⊥
  full {X : C.Ob} : F.Dom X → cut X X.full = (F.ob X).full
  sup {X : C.Ob} {U V : C.Cut} : F.Dom X → U ≤ X.full → V ≤ X.full →
    cut X (U ⊔ V) = cut X U ⊔ cut X V
  inf {X : C.Ob} {U V : C.Cut} : F.Dom X → U ≤ X.full → V ≤ X.full →
    cut X (U ⊓ V) = cut X U ⊓ cut X V
  map {f : C.Arr} {U : C.Cut} : F.Dom f.src → F.Dom f.tgt → U ≤ f.src.full →
    cut f.tgt (f.map U) = (F.arr f).map (cut f.src U)
  comap {f : C.Arr} {U : C.Cut} : F.Dom f.src → F.Dom f.tgt → U ≤ f.tgt.full →
    cut f.src (f.comap U) = (F.arr f).comap (cut f.tgt U)

namespace PPData
variable {F} (p : F.PPData)

open Classical in
def piece (X : C.Ob) (U : C.Cut) : D.Cut := if F.Dom X then p.cut X U else ⊥

theorem piece_bot (X : C.Ob) : p.piece X ⊥ = ⊥ := by
  unfold piece
  split
  · exact p.bot (by assumption)
  · rfl

theorem extend_eq (d : F.Dom X) (u : U ≤ X.full) :
    Cut.extend p.piece U = p.cut X U := by
  rw [Cut.extend_single _ p.piece_bot X u, piece, ite_eq_left d]

 
def pp : F.PP where
  cut := Cut.extend p.piece
  bot := Cut.extend_bot _
  full _ d := by rw [p.extend_eq d le_rfl, p.full d]
  sup := Cut.extend_sup _ p.piece_bot (by
    intro X U V u v
    by_cases d : F.Dom X
    · simpa [piece, d] using p.sup d u v
    · simp [piece, d])
  inf _ _ _ d u v := by rw [p.extend_eq d (inf_le_left.trans u), p.extend_eq d u, p.extend_eq d v, p.inf d u v]
  map _ _ d e u := by rw [p.extend_eq e (Arr.map_le_full _ _), p.extend_eq d u, p.map d e u]
  comap _ _ d e u := by rw [p.extend_eq d (Arr.comap_le_full _ _), p.extend_eq e u, p.comap d e u]

theorem cut_eq (d : F.Dom X) (u : U ≤ X.full) :
    letI := p.pp
    F.cut U = p.cut X U := p.extend_eq d u

end PPData

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_idT (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id (F.dom_all _)

theorem arr_addT (p : f.Par g) : F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add p (F.dom_all _) (F.dom_all _)

theorem arr_compT (m : f.tgt = g.src) : F.arr ((Arr.comp (g) (f))) = (Arr.comp (F.arr g) (F.arr f)) :=
  F.arr_comp m (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_zeroT (X : C.Ob) (Y : C.Ob) : F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) :=
  F.arr_zero (F.dom_all _) (F.dom_all _)

theorem arr_negT (f : C.Arr) : F.arr (-f) = -F.arr f :=
  F.arr_neg (F.dom_all _) (F.dom_all _)

theorem arr_subT (p : f.Par g) : F.arr (f - g) = F.arr f - F.arr g :=
  F.arr_sub p (F.dom_all _) (F.dom_all _)

theorem iso_arrT (i : f.Iso) : (F.arr f).Iso :=
  F.iso_arr i (F.dom_all _)

theorem arr_invT (i : f.Iso) : F.arr f.inv = (F.arr f).inv :=
  F.arr_inv i (F.dom_all _)

theorem addator_inlT (X : C.Ob) (Y : C.Ob) :
    (Arr.comp (F.addator X Y) (F.arr (X.inl Y))) = (F.ob X).inl (F.ob Y) :=
  F.addator_inl (F.dom_all _) (F.dom_all _)

theorem addator_inrT (X : C.Ob) (Y : C.Ob) :
    (Arr.comp (F.addator X Y) (F.arr (X.inr Y))) = (F.ob X).inr (F.ob Y) :=
  F.addator_inr (F.dom_all _) (F.dom_all _)

theorem iso_addatorT (X : C.Ob) (Y : C.Ob) : (F.addator X Y).Iso :=
  F.iso_addator (F.dom_all _) (F.dom_all _)

theorem exact_arrT [F.MidExact] (h : Exact f g) : Exact (F.arr f) (F.arr g) :=
  F.exact_arr h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem shortExact_arrT [F.ExactOn] (h : ShortExact f g) : ShortExact (F.arr f) (F.arr g) :=
  F.shortExact_arr h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem mono_arrT [F.MidExact] (h : f.Mono) : (F.arr f).Mono :=
  F.mono_arr h (F.dom_all _) (F.dom_all _)

theorem epi_arrT [F.MidExact] (h : f.Epi) : (F.arr f).Epi :=
  F.epi_arr h (F.dom_all _) (F.dom_all _)

section
variable [F.StrictAdd]

theorem arr_fstT (X : C.Ob) (Y : C.Ob) : F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) :=
  F.arr_fst (F.dom_all _) (F.dom_all _)

theorem arr_sndT (X : C.Ob) (Y : C.Ob) : F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) :=
  F.arr_snd (F.dom_all _) (F.dom_all _)

theorem addator_eq_idT (X : C.Ob) (Y : C.Ob) : F.addator X Y = ((HasPlus.plus (F.ob X) (F.ob Y))).id :=
  F.addator_eq_id (F.dom_all _) (F.dom_all _)

theorem ob_plusT (X : C.Ob) (Y : C.Ob) : F.ob ((HasPlus.plus (X) (Y))) = (HasPlus.plus (F.ob X) (F.ob Y)) :=
  F.ob_plus (F.dom_all _) (F.dom_all _)

theorem arr_inlT (X : C.Ob) (Y : C.Ob) : F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) :=
  F.arr_inl (F.dom_all _) (F.dom_all _)

theorem arr_inrT (X : C.Ob) (Y : C.Ob) : F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) :=
  F.arr_inr (F.dom_all _) (F.dom_all _)

end

variable [F.PP]

theorem cut_fullT (X : C.Ob) : F.cut X.full = (F.ob X).full :=
  F.cut_full (F.dom_all _)

theorem cut_le_fullT (u : U ≤ X.full) : F.cut U ≤ (F.ob X).full :=
  F.cut_le_full (F.dom_all _) u

theorem cut_le_srcT (u : U ≤ f.src.full) : F.cut U ≤ (F.arr f).src.full :=
  F.cut_le_src (F.dom_all _) u

theorem cut_le_tgtT (u : U ≤ f.tgt.full) : F.cut U ≤ (F.arr f).tgt.full :=
  F.cut_le_tgt (F.dom_all _) u

theorem cut_infT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  F.cut_inf (F.dom_all _) u v

theorem cut_mapT (u : U ≤ f.src.full) : F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  F.cut_map (F.dom_all _) (F.dom_all _) u

theorem cut_comapT (u : U ≤ f.tgt.full) : F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  F.cut_comap (F.dom_all _) (F.dom_all _) u

theorem cut_imT (f : C.Arr) : F.cut f.im = (F.arr f).im :=
  F.cut_im (F.dom_all _) (F.dom_all _)

theorem cut_kerT (f : C.Arr) : F.cut f.ker = (F.arr f).ker :=
  F.cut_ker (F.dom_all _) (F.dom_all _)

theorem link_cutT (u : U ≤ X.full) : (F.link X).cut U = F.cut U :=
  F.link_cut (F.dom_all _) u

theorem addator_boxT (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.addator X Y).map (F.cut (X.box Y U V)) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) :=
  F.addator_box (F.dom_all _) (F.dom_all _) u v

theorem addator_graphT (f : C.Arr) : (F.addator f.src f.tgt).map (F.cut f.graph) = (F.arr f).graph :=
  F.addator_graph (F.dom_all _) (F.dom_all _)

variable [F.StrictAdd]

theorem cut_boxT (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (X.box Y U V) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) :=
  F.cut_box (F.dom_all _) (F.dom_all _) u v

theorem cut_graphT (f : C.Arr) : F.cut f.graph = (F.arr f).graph :=
  F.cut_graph (F.dom_all _) (F.dom_all _)

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

 

@[simp] theorem rk_eta (A) : (W.η.ob A).rk = W.r A := rfl

theorem r_nonneg (A) : 0 ≤ W.r A := (W.η.ob A).rk_nonneg

theorem tor_iff : W.Tor A ↔ (W.η.ob A).full = ⊥ := Ob.rk_eq_zero

theorem tor_iff_zero : W.Tor A ↔ W.η.ob A = 0 :=
  (W.tor_iff).trans ⟨StrictZero.eq_zero _, fun h => by simp [h]⟩

@[simp] theorem tor_zero : W.Tor 0 := W.tor_iff.mpr W.η.full_ob_zero

@[simp] theorem r_zero : W.r 0 = 0 := W.tor_zero

theorem r_mono (hf : (Arr.On (f) (A) (B))) (m : f.Mono) : W.r A ≤ W.r B := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta] using (W.η.mono_arrT m).rk_le

theorem r_epi (hf : (Arr.On (f) (A) (B))) (m : f.Epi) : W.r B ≤ W.r A := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta] using (W.η.epi_arrT m).rk_le

theorem r_iso (hf : (Arr.On (f) (A) (B))) (m : f.Iso) : W.r A = W.r B :=
  (W.r_mono hf m.mono).antisymm (W.r_epi hf m.epi)

theorem r_shortExact (h : ShortExact f g) : W.r f.tgt = W.r f.src + W.r g.tgt := by
  simpa only [W.η.src_arr, W.η.tgt_arr, rk_eta] using (W.η.shortExact_arrT h).rk_eq

@[simp] theorem r_plus (A B) : W.r ((HasPlus.plus (A) (B))) = W.r A + W.r B :=
  W.r_shortExact Ob.shortExact_inl_snd

theorem r_sub (h : U ≤ A.full) : W.r (A.sub U) = len (W.η.cut U) := by
  have m := W.η.mono_arrT (A.mono_incl U)
  rw [← Ob.im_incl h, W.η.cut_imT, Arr.len_im, m.len_eq, W.η.src_arr, Ob.src_incl,
    W.rk_eta, Ob.im_incl h]

theorem r_quot (h : U ≤ A.full) :
    W.r (A.quot U) = W.r A - len (W.η.cut U) := by
  rw [eq_sub_iff_add_eq, add_comm, ← W.r_sub h]
  simpa only [Ob.src_incl, Ob.tgt_incl, Ob.tgt_proj] using (W.r_shortExact (A.shortExact U)).symm

@[simp] theorem tor_plus : W.Tor ((HasPlus.plus (A) (B))) ↔ W.Tor A ∧ W.Tor B := by
  unfold Tor
  rw [r_plus, add_eq_zero_iff_of_nonneg (W.r_nonneg A) (W.r_nonneg B)]

theorem tor_shortExact (h : ShortExact f g) :
    W.Tor f.tgt ↔ W.Tor f.src ∧ W.Tor g.tgt := by
  unfold Tor
  rw [W.r_shortExact h, add_eq_zero_iff_of_nonneg (W.r_nonneg _) (W.r_nonneg _)]

theorem tor_sub (h : U ≤ A.full) : W.Tor (A.sub U) ↔ W.η.cut U = ⊥ := by
  rw [Tor, W.r_sub h, Cut.len_eq_zero]

namespace Tor
variable {W}

theorem r_eq (h : W.Tor A) : W.r A = 0 := h

theorem eta (h : W.Tor A) : W.η.ob A = 0 := W.tor_iff_zero.mp h

theorem of_mono (h : W.Tor B) (hf : (Arr.On (f) (A) (B))) (m : f.Mono) : W.Tor A :=
  le_antisymm ((W.r_mono hf m).trans_eq h.r_eq) (W.r_nonneg _)

theorem of_epi (h : W.Tor A) (hf : (Arr.On (f) (A) (B))) (e : f.Epi) : W.Tor B :=
  le_antisymm ((W.r_epi hf e).trans_eq h.r_eq) (W.r_nonneg _)

theorem sub (h : W.Tor A) (U) : W.Tor (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

theorem quot (h : W.Tor A) (U) : W.Tor (A.quot U) :=
  h.of_epi (A.proj_on U) (A.epi_proj U)

theorem plus (h : W.Tor A) (k : W.Tor B) : W.Tor ((HasPlus.plus (A) (B))) :=
  W.tor_plus.mpr ⟨h,k⟩

theorem cut (h : W.Tor A) (hu : U ≤ A.full) : W.η.cut U = ⊥ :=
  (W.tor_sub hu).mp (h.sub U)

end Tor

 

@[simp] theorem charge_full (A) : W.charge A.full = W.d A := rfl

@[simp] theorem charge_obj (A) : W.charge.obj A = W.d A := rfl

@[simp] theorem d_zero : W.d 0 = 0 := W.charge.obj_zero

@[simp] theorem d_plus (A B) : W.d ((HasPlus.plus (A) (B))) = W.d A + W.d B := W.charge.obj_plus ..

theorem d_iso (hf : (Arr.On (f) (A) (B))) (i : f.Iso) : W.d A = W.d B := by
  rw [← hf.src, ← hf.tgt]
  exact W.charge.obj_iso i

theorem d_im (hf : f.src = A) (m : f.Mono) : W.charge f.im = W.d A := by
  rw [← hf]; exact W.charge.arr_mono m

theorem d_shortExact (h : ShortExact f g) : W.d f.tgt = W.d f.src + W.d g.tgt :=
  W.charge.shortExact h

theorem d_sub (h : U ≤ A.full) : W.d (A.sub U) = W.charge U := W.charge.obj_sub A U h

theorem d_quot (h : U ≤ A.full) : W.d (A.quot U) = W.d A - W.charge U := W.charge.obj_quot A U h

namespace Tor
variable {W}

theorem d_nonneg (h : W.Tor A) : 0 ≤ W.d A := by
  by_cases e : A.full = ⊥
  · rw [d,e,W.charge.zero]
  · exact (W.tor_pos h e).le

theorem full_eq_bot (h : W.Tor A) (k : W.d A ≤ 0) : A.full = ⊥ :=
  by_contra fun h' => (W.tor_pos h h').not_ge k

theorem eq_zero [W.Strict] (h : W.Tor A) (k : W.d A ≤ 0) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot k)

end Tor

theorem charge_pos (h : U ≤ A.full) (e : W.η.cut U = ⊥) (hU : U ≠ ⊥) : 0 < W.charge U := by
  rw [← W.d_sub h]
  apply W.tor_pos ((W.tor_sub h).mpr e)
  intro E
  apply hU
  have := Arr.map_full (A.src_incl U)
  rw [E, Arr.map_bot, Ob.im_incl h] at this
  exact this.symm

theorem charge_lt (l : U < V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U < W.charge V := by
  have u := l.le.trans h
  have ne : (A.proj U).map V ≠ ⊥ := by
    focus (rewrite [Ne, Arr.map_eq_bot_iff, Ob.ker_proj u]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    exact l.not_ge
  have eq : W.η.cut ((A.proj U).map V) = ⊥ := by
    focus (rewrite [W.η.cut_mapT, ← e, ← W.η.cut_mapT, Ob.map_proj_self, W.η.cut_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  have pos := W.charge_pos ((A.proj U).map_le_full V) eq ne
  rwa [W.charge.map_proj A U u V h, Charge.gap, inf_eq_right.mpr l.le, sub_pos] at pos

theorem charge_le (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (W.charge_lt lt h e).le

theorem eq_of_charge_le (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V)
    (h' : W.charge V ≤ W.charge U) : U = V :=
  l.eq_or_lt.resolve_right fun lt => h'.not_gt (W.charge_lt lt h e)

theorem charge_strict (h : U ≤ A.full) (e : W.η.cut U = ⊥) : W.charge.Strict U := by
  intro L l R r hLR
  apply W.charge_lt hLR (le_trans r h)
  rw [le_bot_iff.mp ((W.η.cut_mono l).trans_eq e), le_bot_iff.mp ((W.η.cut_mono r).trans_eq e)]

theorem Tor.strict {W : Coh} {A} (h : W.Tor A) : W.charge.Strict A.full :=
  W.charge_strict le_rfl (h.cut le_rfl)

theorem eta_iso_of_mono (hf : (Arr.On (f) (A) (B))) (m : f.Mono) (h : W.r B ≤ W.r A) :
    (W.η.arr f).Iso :=
  (W.η.mono_arrT m).iso_of_le (by simpa [hf.src, hf.tgt])

theorem eta_iso_of_epi (hf : (Arr.On (f) (A) (B))) (m : f.Epi) (h : W.r A ≤ W.r B) :
    (W.η.arr f).Iso :=
  (W.η.epi_arrT m).iso_of_le (by simpa [hf.src, hf.tgt])

theorem d_mono (hf : (Arr.On (f) (A) (B))) (m : f.Mono) (e : (W.η.arr f).Epi) : W.d A ≤ W.d B := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt]
  apply W.charge_le f.im_le_full le_rfl
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

theorem iso_of_mono (hf : (Arr.On (f) (A) (B))) (m : f.Mono) (e : (W.η.arr f).Epi)
    (h : W.d B ≤ W.d A) : f.Iso := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt] at h
  refine ⟨m, W.eq_of_charge_le f.im_le_full le_rfl ?_ h⟩
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

theorem d_epi_eq (hf : (Arr.On (f) (A) (B))) (e : f.Epi) : W.d A = W.d B + W.charge f.ker := by
  rw [← hf.src, ← hf.tgt, ← W.charge_obj, ← W.charge.arr_add_ker f, W.charge.arr_epi e]
  rfl

theorem charge_nonneg (h : U ≤ A.full) (e : W.η.cut U = ⊥) : 0 ≤ W.charge U := by
  rw [← W.charge.zero]
  exact W.charge_le bot_le h ((W.η.cut_bot).trans e.symm)

theorem d_epi (hf : (Arr.On (f) (A) (B))) (e : f.Epi) (m : (W.η.arr f).Mono) : W.d B ≤ W.d A := by
  rw [W.d_epi_eq hf e, le_add_iff_nonneg_right]
  exact W.charge_nonneg f.ker_le_full ((W.η.cut_kerT f).trans m.ker)

theorem iso_of_epi (hf : (Arr.On (f) (A) (B))) (e : f.Epi) (m : (W.η.arr f).Mono)
    (h : W.d A ≤ W.d B) : f.Iso := by
  refine ⟨?_, e⟩
  rw [W.d_epi_eq hf e, add_le_iff_nonpos_right] at h
  exact by_contra fun ne =>
    h.not_gt (W.charge_pos f.ker_le_full ((W.η.cut_kerT f).trans m.ker) ne)

 

theorem bundle_of_full (h : A.full = ⊥) : W.Bundle A :=
  (W.bundle_iff _).mpr fun _ l _ => le_bot_iff.mp (l.trans_eq h)

@[simp] theorem bundle_zero : W.Bundle 0 := W.bundle_of_full (by simp)

namespace Bundle
variable {W}

theorem cut_eq_bot (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = ⊥) : U = ⊥ :=
  (W.bundle_iff _).mp h u e

theorem full_eq_bot (h : W.Bundle A) (t : W.Tor A) : A.full = ⊥ :=
  h.cut_eq_bot le_rfl (t.cut le_rfl)

theorem eq_zero [W.Strict] (h : W.Bundle A) (t : W.Tor A) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot t)

theorem r_pos' (h : W.Bundle A) (ne : A.full ≠ ⊥) : 0 < W.r A :=
  (W.r_nonneg A).lt_of_ne' fun t => ne (h.full_eq_bot t)

theorem r_pos [W.Strict] (h : W.Bundle A) (ne : A ≠ 0) : 0 < W.r A :=
  (W.r_nonneg A).lt_of_ne' fun t => ne (h.eq_zero t)

theorem map_eq_bot (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U = ⊥) : f.map U = ⊥ := by
  apply h.cut_eq_bot (ht ▸ f.map_le_full U)
  rw [W.η.cut_mapT u, e, Arr.map_bot]

theorem le_ker (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  rw [← Arr.map_eq_bot_iff u]
  apply h.cut_eq_bot (ht ▸ f.map_le_full U)
  rwa [W.η.cut_mapT u, Arr.map_eq_bot_iff (W.η.cut_le_srcT u)]

theorem of_mono (h : W.Bundle B) (hf : (Arr.On (f) (A) (B))) (m : f.Mono) : W.Bundle A := by
  rw [← hf.src, W.bundle_iff]
  intro U u e
  apply (m.map_inj u bot_le).mp
  rw [h.map_eq_bot hf.tgt u e, Arr.map_bot]

theorem sub (h : W.Bundle A) (U) : W.Bundle (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

theorem of_iso (h : W.Bundle A) (hf : (Arr.On (f) (A) (B))) (i : f.Iso) : W.Bundle B :=
  h.of_mono ⟨by simp [hf.tgt], by simp [hf.src]⟩ i.inv.mono

theorem mono (h : W.Bundle A) (s : f.src = A) (m : (W.η.arr f).Mono) : f.Mono :=
  h.cut_eq_bot (s ▸ f.ker_le_full) ((W.η.cut_kerT f).trans m.ker)

theorem mono_iff (h : W.Bundle A) (s : f.src = A) : (W.η.arr f).Mono ↔ f.Mono :=
  ⟨h.mono s, W.η.mono_arrT⟩

theorem d_le (h : W.Bundle A) (hf : (Arr.On (f) (A) (B))) (i : (W.η.arr f).Iso) :
    W.d A ≤ W.d B :=
  W.d_mono hf (h.mono hf.src i.mono) i.epi

theorem iso (h : W.Bundle A) (hf : (Arr.On (f) (A) (B))) (i : (W.η.arr f).Iso)
    (d : W.d B ≤ W.d A) : f.Iso :=
  W.iso_of_mono hf (h.mono hf.src i.mono) i.epi d

theorem eq_zero_of_tor (h : W.Bundle B) (hf : (Arr.On (f) (A) (B))) (t : W.Tor A) :
    f = A.zero B := by
  rw [Arr.eq_zero_iff_im hf, ← Arr.map_full hf.src]
  exact h.map_eq_bot hf.tgt (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (t.cut le_rfl)

theorem ext (h : W.Bundle B) (hf : (Arr.On (f) (A) (B))) (hg : (Arr.On (g) (A) (B)))
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have p := hf.par hg
  have zero : f - g = A.zero B := by
    focus (rewrite [Arr.eq_zero_iff_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    apply h.cut_eq_bot (hf.tgt ▸ (f - g).im_le_full)
    rw [W.η.cut_imT, W.η.arr_subT p, e]
    change (W.η.arr g + -(W.η.arr g)).im = ⊥
    rw [Arr.add_neg_arr, Ob.im_zero]
  refine Arr.ext p.src p.tgt fun x => ?_
  rw [← sub_eq_zero, ← Arr.sub_apply p, zero]
  rfl

end Bundle

theorem bundle_iso (hf : (Arr.On (f) (A) (B))) (i : f.Iso) : W.Bundle A ↔ W.Bundle B :=
  ⟨fun h => h.of_iso hf i, fun h => h.of_mono hf i.mono⟩

theorem bundle_exact (ex : Exact f g) (m : f.Mono) (l : W.Bundle f.src) (r : W.Bundle g.tgt) :
    W.Bundle f.tgt := by
  rw [W.bundle_iff]
  intro U u e
  have u' : U ≤ g.src.full := ex.mid ▸ u
  have le := (Arr.map_eq_bot_iff u').mp (r.map_eq_bot rfl u' e)
  rw [← ex.eq] at le
  have eq : f.comap U = ⊥ := by
    apply l.cut_eq_bot (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    rw [W.η.cut_comapT u, e, Arr.comap_bot, (W.η.mono_arrT m).ker]
  rw [← Arr.map_comap_of_le le, eq, Arr.map_bot]

theorem bundle_shortExact (ex : ShortExact f g) (l : W.Bundle f.src) (r : W.Bundle g.tgt) :
    W.Bundle f.tgt :=
  W.bundle_exact ex.toExact ex.mono l r

theorem bundle_of_sub_quot (h : W.Bundle (A.sub U)) (k : W.Bundle (A.quot U)) :
    W.Bundle A := by
  simpa only [Ob.tgt_incl] using W.bundle_shortExact (A.shortExact U)
    (by rwa [Ob.src_incl]) (by rwa [Ob.tgt_proj])

@[simp] theorem bundle_plus : W.Bundle ((HasPlus.plus (A) (B))) ↔ W.Bundle A ∧ W.Bundle B := by
  constructor
  · exact fun h => ⟨h.of_mono ⟨rfl, rfl⟩ (Ob.mono_inl (X := A) (Y := B)), h.of_mono ⟨rfl, rfl⟩ (Ob.mono_inr (X := A) (Y := B))⟩
  · exact fun h => W.bundle_shortExact Ob.shortExact_inl_snd h.1 h.2

theorem Bundle.plus {W : Coh} {A B} (h : W.Bundle A) (k : W.Bundle B) :
    W.Bundle ((HasPlus.plus (A) (B))) :=
  W.bundle_plus.mpr ⟨h,k⟩

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob

variable (W : Coh)
variable {A B C D : W.C.Ob} {f g : W.G.Arr} {i : W.C.Arr}

 
structure Isom (A B : W.C.Ob) (f : W.G.Arr) : Prop extends W.Integral A B f where
  iso_lift : (W.lift A B f).Iso

 

theorem integral (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i) (A) (B))) (e : W.η.arr i = f) : W.Integral A B f := by
  subst f
  exact ⟨ha, hb, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), i, hi, rfl⟩

theorem integral_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i) (A) (B))) : W.Integral A B (W.η.arr i) := W.integral ha hb hi rfl

theorem lift_on (A B f) : (Arr.On (W.lift A B f) (A) (B)) := by
  unfold lift
  split
  · rename_i h; exact h.lift.choose_spec.1
  exact ⟨rfl, rfl⟩

@[simp] theorem src_lift (A B f) : (W.lift A B f).src = A := (lift_on ..).src
@[simp] theorem tgt_lift (A B f) : (W.lift A B f).tgt = B := (lift_on ..).tgt

variable {W} in
theorem Integral.eta_lift (h : W.Integral A B f) :
    W.η.arr (W.lift A B f) = f := by
  rw [Coh.lift, dite_eq_left h]
  exact h.lift.choose_spec.2

theorem lift_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i) (A) (B))) (e : W.η.arr i = f) : W.lift A B f = i :=
  hb.ext (lift_on ..) hi ((W.integral ha hb hi e).eta_lift.trans e.symm)

theorem lift_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i) (A) (B))) : W.lift A B (W.η.arr i) = i := W.lift_eq ha hb hi rfl

theorem integral_id (ha : W.Bundle A) : W.Integral A A (W.η.ob A).id :=
  W.integral ha ha (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_idT A)

theorem lift_id (ha : W.Bundle A) : W.lift A A (W.η.ob A).id = A.id :=
  W.lift_eq ha ha (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_idT A)

theorem integral_zero (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A B ((W.η.ob A).zero (W.η.ob B)) :=
  W.integral ha hb (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_zeroT ..)

theorem lift_zero (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift A B ((W.η.ob A).zero (W.η.ob B)) = A.zero B :=
  W.lift_eq ha hb (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.arr_zeroT ..)

theorem integral_and_lift (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i) (A) (B))) (e : W.η.arr i = f) :
    W.Integral A B f ∧ W.lift A B f = i :=
  ⟨W.integral ha hb hi e, W.lift_eq ha hb hi e⟩

namespace Integral
variable {W}

private theorem comp_both (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C ((Arr.comp (f) (g))) ∧
      W.lift A C ((Arr.comp (f) (g))) = (Arr.comp ((W.lift B C f)) ((W.lift A B g))) := by
  apply W.integral_and_lift k.left h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_compT, h.eta_lift, k.eta_lift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C ((Arr.comp (f) (g))) :=
  (comp_both h k).1

theorem lift_comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.lift A C ((Arr.comp (f) (g))) = (Arr.comp ((W.lift B C f)) ((W.lift A B g))) :=
  (comp_both h k).2

private theorem add_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) ∧
      W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_addT, h.eta_lift, k.eta_lift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) :=
  (add_both h k).1

theorem lift_add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) :=
  (add_both h k).2

private theorem neg_both (h : W.Integral A B f) :
    W.Integral A B (-f) ∧
      W.lift A B (-f) = -(W.lift A B f) := by
  apply W.integral_and_lift h.left h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_negT, h.eta_lift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem neg (h : W.Integral A B f) :
    W.Integral A B (-f) :=
  (neg_both h).1

theorem lift_neg (h : W.Integral A B f) :
    W.lift A B (-f) = -(W.lift A B f) :=
  (neg_both h).2

private theorem sub_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) ∧
      W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_subT, h.eta_lift, k.eta_lift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) :=
  (sub_both h k).1

theorem lift_sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) :=
  (sub_both h k).2

theorem mono_lift (h : W.Integral A B f) :
    (W.lift A B f).Mono ↔ f.Mono :=
  (h.left.mono_iff (W.src_lift A B f)).symm.trans (by rw [h.eta_lift])

theorem d_le (h : W.Integral A B f) (i : f.Iso) : W.d A ≤ W.d B :=
  h.left.d_le (W.lift_on A B f) (by rwa [h.eta_lift])

theorem isom (h : W.Integral A B f) (i : f.Iso) (e : W.d B ≤ W.d A) :
    W.Isom A B f :=
  ⟨h, h.left.iso (W.lift_on A B f) (by rwa [h.eta_lift]) e⟩

end Integral

 

theorem isom (ha : W.Bundle A)
    (hi : (Arr.On (i) (A) (B))) (iso : i.Iso) (e : W.η.arr i = f) :
    W.Isom A B f := by
  obtain ⟨h, eq⟩ := W.integral_and_lift ha (ha.of_iso hi iso) hi e
  exact ⟨h, by rwa [eq]⟩

theorem isom_eta (ha : W.Bundle A)
    (hi : (Arr.On (i) (A) (B))) (iso : i.Iso) :
    W.Isom A B (W.η.arr i) := W.isom ha hi iso rfl

theorem isom_id (ha : W.Bundle A) : W.Isom A A (W.η.ob A).id :=
  W.isom ha (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (iso_id A) (W.η.arr_idT _)

namespace Isom
variable {W}

theorem iso (h : W.Isom A B f) : f.Iso :=
  h.eta_lift ▸ W.η.iso_arrT h.iso_lift

theorem d (h : W.Isom A B f) : W.d A = W.d B :=
  W.d_iso (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) h.iso_lift

theorem r (h : W.Isom A B f) : W.r A = W.r B :=
  W.r_iso (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) h.iso_lift

theorem comp (h : W.Isom B C g) (k : W.Isom A B f) :
    W.Isom A C ((Arr.comp (g) (f))) := by
  refine ⟨h.toIntegral.comp k.toIntegral, ?_⟩
  rw [h.lift_comp k.toIntegral]
  exact h.iso_lift.comp k.iso_lift (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem inv (h : W.Isom A B f) : W.Isom B A f.inv := by
  apply W.isom h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) h.iso_lift.inv
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]

theorem lift_inv (h : W.Isom A B f) :
    W.lift B A f.inv = (W.lift A B f).inv := by
  apply W.lift_eq h.right h.left (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]

variable [W.Strict]

theorem eq (h : W.Isom A B (W.η.ob A).id) : A = B := by
  have eq := Strict.compare h.iso_lift
    (by rw [h.eta_lift, src_lift])
    (fun n => (n (by rw [src_lift]; exact h.left)).elim)
  simpa only [tgt_id, src_lift, tgt_lift] using congrArg Arr.tgt eq.symm

theorem tgt_unique (h : W.Isom A B f) (k : W.Isom A C f) : B = C := by
  have p := k.comp h.inv
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact p.eq

theorem src_unique (h : W.Isom A C f) (k : W.Isom B C f) : A = B :=
  h.inv.tgt_unique k.inv

end Isom

 

section
variable [W.Strict]

theorem transport_isom (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (i : f.Iso) :
    W.Isom A (W.transport A f) f := by
  have ex : ∃ B, ∃ g, ((Arr.On (g) (A) (B))) ∧ g.Iso ∧ W.η.arr g = f := by
    obtain ⟨g,s,m,e,-⟩ := Strict.rename (epi_id A) ha i hf
    exact ⟨_, g, ⟨s,rfl⟩, m, e⟩
  obtain ⟨g,h,m,e⟩ := Classical.epsilon_spec ex
  exact W.isom ha h m e

variable {W} in
theorem Isom.transport_eq (h : W.Isom A B f) : W.transport A f = B :=
  (W.transport_isom h.left h.on.src h.iso).tgt_unique h

theorem transport_id (ha : W.Bundle A) :
    W.transport A (W.η.ob A).id = A :=
  (W.isom_id ha).transport_eq

theorem transport_comp (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (mid : f.tgt = g.src) (i : f.Iso) (j : g.Iso) :
    W.transport A ((Arr.comp (g) (f))) = W.transport (W.transport A f) g := by
  have h := W.transport_isom ha hf i
  exact ((W.transport_isom h.right (mid.symm.trans h.on.tgt) j).comp h).transport_eq

end

 

theorem incl_bundle_on (A B) : (Arr.On (W.incl A B) (A) (B)) := lift_on ..

@[simp] theorem src_incl_bundle (A B) : (W.incl A B).src = A := (incl_bundle_on ..).src
@[simp] theorem tgt_incl_bundle (A B) : (W.incl A B).tgt = B := (incl_bundle_on ..).tgt

theorem below (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i) (A) (B))) (e : W.η.arr i = (W.η.ob A).id) : W.Below A B :=
  ⟨W.integral ha hb hi e⟩

theorem incl_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i) (A) (B))) (e : W.η.arr i = (W.η.ob A).id) : W.incl A B = i :=
  W.lift_eq ha hb hi e

theorem incl_self (ha : W.Bundle A) : W.incl A A = A.id := W.lift_id ha

variable {W}

theorem Bundle.below (ha : W.Bundle A) : W.Below A A := ⟨W.integral_id ha⟩

@[simp] theorem below_self : W.Below A A ↔ W.Bundle A :=
  ⟨fun h => h.left, Bundle.below⟩

namespace Below

theorem eta (h : W.Below A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem r (h : W.Below A B) : W.r A = W.r B :=
  congrArg Ob.rk h.eta

theorem eta_incl (h : W.Below A B) :
    W.η.arr (W.incl A B) = (W.η.ob A).id :=
  h.eta_lift

theorem mono_incl (h : W.Below A B) : (W.incl A B).Mono :=
  h.mono_lift.mpr (mono_id _)

theorem d_le (h : W.Below A B) : W.d A ≤ W.d B :=
  h.toIntegral.d_le (iso_id _)

theorem eq_of_d [W.Strict] (h : W.Below A B) (d : W.d B ≤ W.d A) : A = B :=
  (h.isom (iso_id _) d).eq

theorem antisymm [W.Strict] (h : W.Below A B) (k : W.Below B A) : A = B :=
  h.eq_of_d k.d_le

theorem trans (h : W.Below A B) (k : W.Below B C) : W.Below A C := by
  have p := k.toIntegral.comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact ⟨p⟩

instance : Trans W.Below W.Below W.Below := ⟨trans⟩

theorem incl_incl (k : W.Below B C) (h : W.Below A B) :
    (Arr.comp (W.incl B C) (W.incl A B)) = W.incl A C := by
  have p := k.lift_comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact p.symm

end Below

namespace Integral

theorem shrink (h : W.Integral B C f) (k : W.Below A B) :
    W.Integral A C f := by
  have p := h.comp k.toIntegral
  rwa [k.eta, comp_id h.on.src] at p

theorem grow (h : W.Integral A B f) (k : W.Below B C) :
    W.Integral A C f := by
  have p := k.toIntegral.comp h
  rwa [id_comp h.on.tgt] at p

theorem mono (h : W.Integral B C f) (k : W.Below A B) (l : W.Below C D) :
    W.Integral A D f :=
  (h.shrink k).grow l

theorem lift_incl (h : W.Integral B C f) (k : W.Below A B) :
    (Arr.comp (W.lift B C f) (W.incl A B)) = W.lift A C f := by
  apply Eq.symm
  apply W.lift_eq k.left h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [W.η.arr_compT, h.eta_lift, k.eta_incl, k.eta, comp_id h.on.src]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem incl_lift (h : W.Integral A B f) (k : W.Below B C) :
    (Arr.comp (W.incl B C) (W.lift A B f)) = W.lift A C f := by
  have p := k.lift_comp h
  rw [id_comp h.on.tgt] at p
  exact p.symm

end Integral

 

theorem Isom.below (h : W.Isom A B f) (k : W.Integral A C f) :
    W.Below B C := by
  have p := k.comp h.inv.toIntegral
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact ⟨p⟩

theorem Integral.below (h : W.Integral A C f) (k : W.Isom B C f) :
    W.Below A B := by
  have p := k.inv.toIntegral.comp h
  rw [k.iso.inv_comp, h.on.src] at p
  exact ⟨p⟩

theorem Isom.below_iff (h : W.Isom A B f) :
    W.Below B C ↔ W.Integral A C f :=
  ⟨h.toIntegral.grow, h.below⟩

theorem Isom.below_iff_left (h : W.Isom B C f) :
    W.Below A B ↔ W.Integral A C f :=
  ⟨h.toIntegral.shrink, fun k => k.below h⟩

theorem Isom.below_congr (h : W.Isom A B f) (k : W.Isom C D f) :
    W.Below A C ↔ W.Below B D :=
  k.below_iff_left.trans h.below_iff.symm

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

 

theorem Saturated.le_iff {W : Coh} {A U V} (h : W.Saturated A U) (v : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => W.η.cut_mono k, fun e => ?_⟩
  rw [← Ob.ker_proj h.le]
  apply h.bundle.le_ker (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rwa [← W.η.cut_kerT, Ob.ker_proj h.le]

theorem saturated_of_le (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) : W.Saturated A U := by
  refine ⟨u,(W.bundle_iff _).mpr ?_⟩
  intro V v e
  rw [← (A.epi_proj U).map_comap (show V ≤ (A.proj U).tgt.full from v)]
  rw [Arr.map_eq_bot_iff (Arr.comap_le_full ..), Ob.ker_proj u]
  apply h (by have hc := Arr.comap_le_full (A.proj U) V; rwa [Ob.src_proj] at hc)
  rw [W.η.cut_comapT (by rw [Ob.tgt_proj]; exact v), e, Arr.comap_bot, ← W.η.cut_kerT, Ob.ker_proj u]

theorem saturated_of_max (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, U ≤ V → V ≤ A.full → W.η.cut V = W.η.cut U → V ≤ U) :
    W.Saturated A U := by
  apply W.saturated_of_le u
  intro V v e
  apply le_trans le_sup_right
  apply h le_sup_left (sup_le u v)
  rw [W.η.cut_sup, sup_eq_left.mpr e]

theorem saturated_bot : W.Saturated A ⊥ ↔ W.Bundle A := by
  constructor
  · exact fun h => h.bundle.of_mono (A.proj_on ⊥) A.iso_proj_bot.mono
  · exact fun h => ⟨bot_le, h.of_iso (A.proj_on ⊥) A.iso_proj_bot⟩

theorem Bundle.saturated_bot {W : Coh} {A} (h : W.Bundle A) : W.Saturated A ⊥ :=
  W.saturated_bot.mpr h

theorem saturated_full (A) : W.Saturated A A.full :=
  W.saturated_of_le le_rfl (fun _ h _ => h)

namespace Saturated
variable {W}

theorem eq_of_eta (h : W.Saturated A U) (k : W.Saturated A V)
    (e : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((k.le_iff h.le).mpr e.le) ((h.le_iff k.le).mpr e.ge)

theorem eta_inj (h : W.Saturated A U) (k : W.Saturated A V) :
    W.η.cut U = W.η.cut V ↔ U = V :=
  ⟨h.eq_of_eta k, congrArg _⟩

theorem map_le_iff (h : W.Saturated B V) (hf : (Arr.On (f) (A) (B))) (u : U ≤ A.full) :
    f.map U ≤ V ↔ (W.η.arr f).map (W.η.cut U) ≤ W.η.cut V := by
  rw [h.le_iff (hf.tgt ▸ f.map_le_full U), W.η.cut_mapT (hf.src.symm ▸ u)]

theorem comap (h : W.Saturated B V) (hf : (Arr.On (f) (A) (B))) : W.Saturated A (f.comap V) := by
  have v := h.le
  apply W.saturated_of_le (hf.src ▸ f.comap_le_full V)
  intro U u e
  rw [← Arr.map_le_iff_le_comap (hf.src.symm ▸ u), h.map_le_iff hf u, Arr.map_le_iff_le_comap (W.η.cut_le_srcT (hf.src.symm ▸ u))]
  rwa [← W.η.cut_comapT (hf.tgt.symm ▸ v)]

theorem inf (h : W.Saturated A U) (k : W.Saturated A V) : W.Saturated A (U ⊓ V) := by
  apply W.saturated_of_le (inf_le_left.trans h.le)
  intro Z z e
  rwa [W.η.cut_infT h.le k.le, le_inf_iff, ← h.le_iff z, ← k.le_iff z, ← le_inf_iff] at e

theorem map (h : W.Saturated A U) (hf : (Arr.On (f) (A) (B)))
    (k : W.Saturated B f.im) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  have u := h.le
  apply W.saturated_of_le (hf.tgt ▸ f.map_le_full U)
  intro V v e
  have le := (k.le_iff v).mpr (e.trans (W.η.cut_mono (f.map_le_im U)))
  rw [← Arr.map_comap_of_le le]
  apply f.map_mono
  rw [h.le_iff (hf.src ▸ f.comap_le_full V), W.η.cut_comapT (hf.tgt.symm ▸ v)]
  apply ((W.η.arr f).comap_mono e).trans
  rw [← W.η.cut_comapT (hf.tgt.symm ▸ (hf.tgt ▸ f.map_le_full U)), Arr.comap_map_of_le l (hf.src.symm ▸ h.le)]

 
theorem map_of_epi (h : W.Saturated A U) (hf : (Arr.On (f) (A) (B)))
    (e : f.Epi) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  exact h.map hf (by rw [e.im,hf.tgt]; exact W.saturated_full B) l

theorem map_of_mono (h : W.Saturated A U) (hf : (Arr.On (f) (A) (B)))
    (m : f.Mono) (k : W.Saturated B f.im) : W.Saturated B (f.map U) :=
  h.map hf k (by rw [m.ker]; exact bot_le)

theorem map_of_iso (h : W.Saturated A U) (hf : (Arr.On (f) (A) (B)))
    (i : f.Iso) : W.Saturated B (f.map U) :=
  h.map_of_epi hf i.epi (by rw [i.mono.ker]; exact bot_le)

end Saturated

theorem Bundle.saturated_ker {W : Coh} {A B} {f : W.C.Arr} (h : W.Bundle B)
    (hf : (Arr.On (f) (A) (B))) : W.Saturated A f.ker :=
  h.saturated_bot.comap hf

 
theorem saturated_ker (hf : (Arr.On (f) (A) (B))) (e : f.Epi) :
    W.Saturated A f.ker ↔ W.Bundle B := by
  refine ⟨fun h => ?_, fun k => k.saturated_ker hf⟩
  have := h.map_of_epi hf e le_rfl
  rwa [Arr.map_ker, W.saturated_bot] at this

 

theorem exists_saturated (u : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T,t,e,b⟩ := W.exists_torsion (A.quot U)
  have h : W.Saturated (A.quot U) T := ⟨t,b⟩
  refine ⟨_, h.comap (A.proj_on U), ?_⟩
  focus (rewrite [W.η.cut_comapT, e, Arr.comap_bot, ← W.η.cut_kerT, Ob.ker_proj u]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem sat_of_cut (u : U ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut U)) ∧ W.η.cut (W.sat A (W.η.cut U)) = W.η.cut U :=
  Classical.epsilon_spec (W.exists_saturated u)

theorem Saturated.sat_eq {W : Coh} {A U X} (h : W.Saturated A U)
    (e : W.η.cut U = X) : W.sat A X = U := by
  subst X
  obtain ⟨k,l⟩ := W.sat_of_cut h.le
  exact k.eq_of_eta h l

theorem le_sat (u : U ≤ A.full) : U ≤ W.sat A (W.η.cut U) := by
  obtain ⟨h,e⟩ := W.sat_of_cut u
  exact (h.le_iff u).mpr e.ge

theorem sat_full (A) : W.sat A (W.η.ob A).full = A.full :=
  (W.saturated_full A).sat_eq (W.η.cut_fullT A)

theorem saturated_sat_bot (A) : W.Saturated A (W.sat A ⊥) := by
  rw [← W.η.cut_bot]; exact (W.sat_of_cut bot_le).1

@[simp] theorem eta_sat_bot (A) : W.η.cut (W.sat A ⊥) = ⊥ := by
  rw [← W.η.cut_bot]; exact (W.sat_of_cut bot_le).2

theorem le_sat_bot_iff (u : U ≤ A.full) : U ≤ W.sat A ⊥ ↔ W.η.cut U = ⊥ := by
  rw [(W.saturated_sat_bot _).le_iff u, eta_sat_bot, le_bot_iff]

theorem tor_pre_bot (A) : W.Tor (W.pre A ⊥) :=
  (W.tor_sub (W.saturated_sat_bot A).le).mpr (W.eta_sat_bot A)

theorem tor_iff_sat_bot : W.Tor A ↔ W.sat A ⊥ = A.full := by
  rw [← (W.saturated_sat_bot A).le.ge_iff_eq, le_sat_bot_iff _ le_rfl, W.η.cut_fullT, tor_iff]

theorem Bundle.sat_bot {W : Coh} {A} (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  h.saturated_bot.sat_eq W.η.cut_bot

theorem bundle_iff_sat_bot : W.Bundle A ↔ W.sat A ⊥ = ⊥ :=
  ⟨Bundle.sat_bot, fun e => W.saturated_bot.mp (e ▸ W.saturated_sat_bot A)⟩

 

namespace Bundle
variable {W}

theorem reg (h : W.Bundle A) (u : U ≤ A.full) : W.Reg A (W.η.cut U) :=
  ⟨⟨h, W.η.cut_le_fullT u⟩, U, u, rfl⟩

theorem reg_of_eq (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = X) :
    W.Reg A X := e ▸ h.reg u

theorem reg_bot (h : W.Bundle A) : W.Reg A ⊥ := h.reg_of_eq bot_le W.η.cut_bot

theorem reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  h.reg_of_eq le_rfl (W.η.cut_fullT A)

theorem reg_im (h : W.Bundle B) (t : f.tgt = B) : W.Reg B (W.η.arr f).im :=
  h.reg_of_eq (t ▸ f.im_le_full) (W.η.cut_imT f)

theorem reg_ker (h : W.Bundle A) (s : f.src = A) : W.Reg A (W.η.arr f).ker :=
  h.reg_of_eq (s ▸ f.ker_le_full) (W.η.cut_kerT f)

end Bundle

namespace Reg
variable {W}

theorem saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).1

theorem eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).2

theorem sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := h.saturated.le

theorem le_sat_iff (h : W.Reg A X) (u : U ≤ A.full) :
    U ≤ W.sat A X ↔ W.η.cut U ≤ X := by
  rw [h.saturated.le_iff u, h.eta_sat]

theorem le_sat (h : W.Reg A X) (u : U ≤ A.full) (l : W.η.cut U ≤ X) :
    U ≤ W.sat A X := (h.le_sat_iff u).mpr l

theorem sat_le_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X ≤ W.sat A Y ↔ X ≤ Y := by
  rw [k.le_sat_iff h.sat_le, h.eta_sat]

theorem sat_mono (h : W.Reg A X) (k : W.Reg A Y) (le : X ≤ Y) :
    W.sat A X ≤ W.sat A Y := (h.sat_le_sat k).mpr le

theorem sat_inj (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X = W.sat A Y ↔ X = Y := by
  rw [le_antisymm_iff, h.sat_le_sat k, k.sat_le_sat h, ← le_antisymm_iff]

theorem eta_inf_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊓ W.sat A Y) = X ⊓ Y := by
  rw [W.η.cut_infT h.sat_le k.sat_le, h.eta_sat, k.eta_sat]

theorem inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  h.bundle.reg_of_eq (inf_le_left.trans h.sat_le) (h.eta_inf_sat k)

theorem sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y :=
  (h.saturated.inf k.saturated).sat_eq (h.eta_inf_sat k)

theorem eta_sup_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊔ W.sat A Y) = X ⊔ Y := by
  rw [W.η.cut_sup, h.eta_sat, k.eta_sat]

theorem sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  h.bundle.reg_of_eq (sup_le h.sat_le k.sat_le) (h.eta_sup_sat k)

theorem eta_map_sat (h : W.Reg A X) (s : f.src = A) :
    W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map X := by
  rw [W.η.cut_mapT (s.symm ▸ h.sat_le), h.eta_sat]

theorem map (h : W.Reg A X) (b : W.Bundle B) (hf : (Arr.On (f) (A) (B))) :
    W.Reg B ((W.η.arr f).map X) :=
  b.reg_of_eq (hf.tgt ▸ f.map_le_full _) (h.eta_map_sat hf.src)

theorem eta_comap_sat (k : W.Reg B Y) (t : f.tgt = B) :
    W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
  rw [W.η.cut_comapT (t.symm ▸ k.sat_le), k.eta_sat]

theorem comap (k : W.Reg B Y) (a : W.Bundle A) (hf : (Arr.On (f) (A) (B))) :
    W.Reg A ((W.η.arr f).comap Y) :=
  a.reg_of_eq (hf.src ▸ f.comap_le_full _) (k.eta_comap_sat hf.tgt)

theorem sat_comap (k : W.Reg B Y) (hf : (Arr.On (f) (A) (B))) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) :=
  (k.saturated.comap hf).sat_eq (k.eta_comap_sat hf.tgt)

theorem map_sat_le_iff (h : W.Reg A X) (k : W.Reg B Y) (hf : (Arr.On (f) (A) (B))) :
    f.map (W.sat A X) ≤ W.sat B Y ↔ (W.η.arr f).map X ≤ Y := by
  rw [k.le_sat_iff (hf.tgt ▸ f.map_le_full _), h.eta_map_sat hf.src]

theorem map_sat_le (h : W.Reg A X) (k : W.Reg B Y) (hf : (Arr.On (f) (A) (B)))
    (l : (W.η.arr f).map X ≤ Y) :
    f.map (W.sat A X) ≤ W.sat B Y := (h.map_sat_le_iff k hf).mpr l

theorem sat_map_of_mono (h : W.Reg A X) (hf : (Arr.On (f) (A) (B)))
    (m : f.Mono) (k : W.Saturated B f.im) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_mono hf m k).sat_eq (h.eta_map_sat hf.src)

theorem sat_map_of_iso (h : W.Reg A X) (hf : (Arr.On (f) (A) (B))) (i : f.Iso) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_iso hf i).sat_eq (h.eta_map_sat hf.src)

theorem ker_le_sat_iff (h : W.Reg A X) (s : f.src = A) :
    f.ker ≤ W.sat A X ↔ (W.η.arr f).ker ≤ X := by
  rw [h.le_sat_iff (s ▸ f.ker_le_full), W.η.cut_kerT]

theorem sat_map_of_epi (h : W.Reg A X) (hf : (Arr.On (f) (A) (B)))
    (e : f.Epi) (l : (W.η.arr f).ker ≤ X) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_epi hf e ((h.ker_le_sat_iff hf.src).mpr l)).sat_eq
    (h.eta_map_sat hf.src)

end Reg

theorem Bundle.sat_ker {W : Coh} {A B} {f : W.C.Arr} (b : W.Bundle B)
    (hf : (Arr.On (f) (A) (B))) : W.sat A (W.η.arr f).ker = f.ker :=
  (b.saturated_ker hf).sat_eq (W.η.cut_kerT f)

 

theorem charge_sat (A X) : W.charge (W.sat A X) = W.deg A X := rfl

@[simp] theorem deg_full (A) : W.deg A (W.η.ob A).full = W.d A := by
  rw [deg, sat_full, charge_full]

theorem Bundle.deg_bot {W : Coh} {A} (a : W.Bundle A) : W.deg A ⊥ = 0 := by
  rw [deg, a.sat_bot, W.charge.zero]

theorem charge_le_deg (u : U ≤ A.full) (e : W.η.cut U = X) : W.charge U ≤ W.deg A X := by
  subst X
  exact W.charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm

theorem sat_eq_of_le (u : U ≤ A.full) (e : W.η.cut U = X) (l : W.deg A X ≤ W.charge U) :
    W.sat A X = U := by
  subst X
  exact (W.eq_of_charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm l).symm

theorem Saturated.deg_eq {W : Coh} {A U X} (h : W.Saturated A U) (e : W.η.cut U = X) :
    W.deg A X = W.charge U := by
  rw [deg, h.sat_eq e]

namespace Reg
variable {W}

theorem le_deg_map (h : W.Reg A X) (hf : (Arr.On (f) (A) (B))) (m : f.Mono) :
    W.deg A X ≤ W.deg B ((W.η.arr f).map X) := by
  have := W.charge_le_deg (hf.tgt ▸ f.map_le_full _) (h.eta_map_sat hf.src)
  rwa [W.charge.map_mono_arr m (hf.src.symm ▸ h.sat_le), charge_sat] at this

theorem deg_map_of_mono (h : W.Reg A X) (hf : (Arr.On (f) (A) (B))) (m : f.Mono)
    (k : W.Saturated B f.im) :
    W.deg B ((W.η.arr f).map X) = W.deg A X := by
  rw [deg, h.sat_map_of_mono hf m k, W.charge.map_mono_arr m (hf.src.symm ▸ h.sat_le), charge_sat]

theorem deg_map_of_iso (h : W.Reg A X) (hf : (Arr.On (f) (A) (B))) (i : f.Iso) :
    W.deg B ((W.η.arr f).map X) = W.deg A X :=
  h.deg_map_of_mono hf i.mono (by rw [i.epi.im, hf.tgt]; exact W.saturated_full B)

theorem deg_map_of_epi (h : W.Reg A X) (hf : (Arr.On (f) (A) (B)))
    (e : f.Epi) (l : (W.η.arr f).ker ≤ X) :
    W.deg B ((W.η.arr f).map X) = W.deg A X - W.charge f.ker := by
  rw [deg, h.sat_map_of_epi hf e l, W.charge.map_eq_gap (hf.src.symm ▸ h.sat_le), Charge.gap,
    inf_eq_right.mpr ((h.ker_le_sat_iff hf.src).mpr l), charge_sat]

theorem deg_comap_of_mono (h : W.Reg B Y) (hf : (Arr.On (f) (A) (B))) (m : f.Mono)
    (k : W.Saturated B f.im) (l : Y ≤ (W.η.arr f).im) :
    W.deg A ((W.η.arr f).comap Y) = W.deg B Y := by
  have le : W.sat B Y ≤ f.im := by
    rwa [k.le_iff h.sat_le, h.eta_sat, W.η.cut_imT]
  rw [deg, h.sat_comap hf, W.charge.comap_mono_arr m, inf_eq_right.mpr le, charge_sat]

theorem deg_comap_of_epi (h : W.Reg B Y) (hf : (Arr.On (f) (A) (B))) (e : f.Epi) :
    W.deg A ((W.η.arr f).comap Y) = W.deg B Y + W.charge f.ker := by
  rw [deg, h.sat_comap hf, W.charge.comap, e.im, hf.tgt,
    inf_eq_right.mpr h.sat_le, charge_sat]

end Reg

 

theorem supermod (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  unfold deg
  rw [← W.charge.val, h.sat_inf k]
  exact add_le_add le_rfl (W.charge_le_deg (sup_le h.sat_le k.sat_le) (h.eta_sup_sat k))

 
theorem map_balance (hf : (Arr.On (f) (A) (B))) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.charge (W.sat B Y ⊔ f.map (W.sat A X)) := by
  have eq := W.charge.gap_map f (hf.src.symm ▸ h.sat_le) (W.sat B Y)
  rw [hf.src] at eq
  rw [W.charge.gap_eq_sup, sup_comm, Charge.gap] at eq
  unfold deg
  rw [h.sat_inf (k.comap h.bundle hf), k.sat_comap hf]
  exact (sub_eq_sub_iff_add_eq_add.mp eq.symm).trans (add_comm ..)

theorem eta_sup_map_sat (hf : (Arr.On (f) (A) (B))) (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat B Y ⊔ f.map (W.sat A X)) = Y ⊔ (W.η.arr f).map X := by
  rw [W.η.cut_sup, k.eta_sat, h.eta_map_sat hf.src]

theorem map_supermod (hf : (Arr.On (f) (A) (B))) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B (Y ⊔ (W.η.arr f).map X) := by
  rw [W.map_balance hf h k]
  exact add_le_add le_rfl (W.charge_le_deg (sup_le k.sat_le (hf.tgt ▸ f.map_le_full _)) (W.eta_sup_map_sat hf h k))

theorem deg_ker_im (hf : (Arr.On (f) (A) (B))) (b : W.Bundle B) :
    W.d A ≤ W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im := by
  have eq : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]; exact W.charge.arr_add_ker f
  rw [← eq, deg, b.sat_ker hf, add_comm]
  exact add_le_add le_rfl (W.charge_le_deg (hf.tgt ▸ f.im_le_full) (W.η.cut_imT f))

end Conjectures.Bsd.SeedC03.Coh

end
