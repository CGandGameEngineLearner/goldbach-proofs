import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext

noncomputable section

section P01Basic

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Cut

@[simp] private theorem mem_sg : x ∈ U.sg ↔ x ∈ U := Iff.rfl

private theorem mem_of_le (h : U ≤ V) (hx : x ∈ U) : x ∈ V := h hx

private theorem ext (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (AddSubgroup.ext h)

@[simp] private theorem zero_mem (U : C.Cut) : (0:C.El) ∈ U := U.sg.zero_mem

private theorem add_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U := U.sg.add_mem hx hy

private theorem neg_mem (U : C.Cut) (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx

private theorem sub_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U := U.sg.sub_mem hx hy

@[simp] private theorem neg_mem_iff : -x ∈ U ↔ x ∈ U :=
  ⟨fun h => by simpa only [neg_neg] using U.neg_mem h, U.neg_mem⟩

@[simp] private theorem mem_bot : x ∈ (⊥ : C.Cut) ↔ x = 0 := Iff.rfl

@[simp] private theorem mem_inf : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

private theorem mem_sup : x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x :=
  AddSubgroup.mem_sup

private theorem add_mem_sup (hx : x ∈ U) (hy : y ∈ V) : x + y ∈ U ⊔ V :=
  mem_sup.mpr ⟨_, hx, _, hy, rfl⟩

end Cut

namespace Arr

@[simp] private theorem on_iff : ((Sheet.Arr.On f X Y)) ↔ f.src = X ∧ f.tgt = Y :=
  ⟨fun h => ⟨h.src, h.tgt⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem on_self (f : C.Arr) : (Sheet.Arr.On f f.src f.tgt) := ⟨rfl, rfl⟩

@[simp] private theorem par_iff : f.Par g ↔ f.src = g.src ∧ f.tgt = g.tgt := on_iff

private theorem On.par (hf : (Sheet.Arr.On f X Y)) (hg : (Sheet.Arr.On g X Y)) : f.Par g :=
  ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩

private theorem Par.refl (f : C.Arr) : f.Par f := f.on_self
private theorem Par.symm (h : f.Par g) : g.Par f := ⟨h.src.symm, h.tgt.symm⟩
private theorem Par.trans (h₁ : f.Par g) (h₂ : g.Par h) : f.Par h :=
  ⟨h₁.src.trans h₂.src, h₁.tgt.trans h₂.tgt⟩

private theorem ext (src : f.src = g.src) (tgt : f.tgt = g.tgt)
    (he : ∀ x : C.El, f x = g x) : f = g := by
  have eq : f.run = g.run := AddMonoidHom.ext he
  cases f; cases g
  cases src; cases tgt; cases eq; rfl

private theorem apply_mem (f : C.Arr) (x : C.El) : f x ∈ f.tgt.full := C.tgt_rule f.good x

private theorem On.apply_mem (h : (Sheet.Arr.On f X Y)) (x : C.El) : f x ∈ Y.full := h.tgt ▸ f.apply_mem x

private theorem ext_mem (par : f.Par g)
    (he : ∀ x ∈ f.src.full, f x = g x) : f = g := by
  apply ext par.src par.tgt
  intro x
  rw [← C.src_rule f.good x, he _ (C.pr_mem _ _), par.src, C.src_rule g.good x]

private theorem On.ext (hf : (Sheet.Arr.On f X Y)) (hg : (Sheet.Arr.On g X Y))
    (he : ∀ x ∈ X.full, f x = g x) : f = g := by
  apply ext_mem (hf.par hg)
  rwa [hf.src]

end Arr

namespace Ob

@[simp] private theorem full_zero : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

@[simp] private theorem src_id (X : C.Ob) : X.id.src = X := rfl
@[simp] private theorem tgt_id (X : C.Ob) : X.id.tgt = X := rfl
@[simp] private theorem src_zero (X Y : C.Ob) : (X.zero Y).src = X := rfl
@[simp] private theorem tgt_zero (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl
@[simp] private theorem zero_apply (X Y : C.Ob) (x : C.El) : X.zero Y x = 0 := rfl

private theorem id_mem (X : C.Ob) (x : C.El) : X.id x ∈ X.full := X.id.apply_mem x

private theorem id_apply (hx : x ∈ X.full) : X.id x = x := C.pr_self X hx

private theorem id_mem_of_mem (X : C.Ob) (hx : x ∈ U) : X.id x ∈ U :=
  C.adm_closed U.adm X x hx

private theorem id_apply_of_ne (h : X ≠ Y) (hx : x ∈ Y.full) : X.id x = 0 :=
  C.pr_ne h hx

end Ob

namespace Arr

@[simp] private theorem src_comp (g f : C.Arr) : ((Sheet.Arr.comp g f)).src = f.src := rfl
@[simp] private theorem tgt_comp (g f : C.Arr) : ((Sheet.Arr.comp g f)).tgt = g.tgt := rfl
@[simp] private theorem comp_apply (g f : C.Arr) (x : C.El) : ((Sheet.Arr.comp g f)) x = g (f x) := rfl

private theorem comp_assoc (h g f : C.Arr) : (Sheet.Arr.comp ((Sheet.Arr.comp h g)) f) = (Sheet.Arr.comp h (Sheet.Arr.comp g f)) := rfl

private theorem On.comp (hg : (Sheet.Arr.On g Y Z)) (hf : (Sheet.Arr.On f X Y)) : (Sheet.Arr.On (Sheet.Arr.comp g f) X Z) :=
  ⟨hf.src, hg.tgt⟩

@[simp] private theorem apply_id (h : f.src = X) (x : C.El) : f (X.id x) = f x :=
  h ▸ C.src_rule f.good x

@[simp] private theorem id_apply_apply (h : f.tgt = X) (x : C.El) : X.id (f x) = f x :=
  h ▸ Ob.id_apply (f.apply_mem x)

@[simp] private theorem comp_id (h : f.src = X) : (Sheet.Arr.comp f X.id) = f := ext h.symm rfl (apply_id h)
@[simp] private theorem id_comp (h : f.tgt = X) : (Sheet.Arr.comp X.id f) = f := ext rfl h.symm (id_apply_apply h)

@[simp] private theorem comp_zero (f : C.Arr) (X Y : C.Ob) : (Sheet.Arr.comp f (X.zero Y)) = X.zero f.tgt :=
  ext rfl rfl fun _ => map_zero f.run

@[simp] private theorem zero_comp (X Y : C.Ob) (f : C.Arr) : (Sheet.Arr.comp (X.zero Y) f) = f.src.zero Y :=
  ext rfl rfl fun _ => rfl

private theorem apply_eq_zero_of_ne (h : f.src ≠ X) (hx : x ∈ X.full) : f x = 0 := by
  rw [← apply_id (f := f) rfl x, Ob.id_apply_of_ne h hx, map_zero]

private theorem comp_of_ne (h : g.src ≠ f.tgt) : (Sheet.Arr.comp g f) = f.src.zero g.tgt :=
  ext rfl rfl fun x => g.apply_eq_zero_of_ne h (f.apply_mem x)

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Basic

section P01Arr

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

@[simp] private theorem src_neg (f : C.Arr) : (-f).src = f.src := rfl
@[simp] private theorem tgt_neg (f : C.Arr) : (-f).tgt = f.tgt := rfl
@[simp] private theorem src_add (f g : C.Arr) : (f + g).src = f.src := rfl
@[simp] private theorem tgt_add (f g : C.Arr) : (f + g).tgt = f.tgt := rfl
@[simp] private theorem src_sub (f g : C.Arr) : (f - g).src = f.src := rfl
@[simp] private theorem tgt_sub (f g : C.Arr) : (f - g).tgt = f.tgt := rfl

@[simp] private theorem neg_apply (f : C.Arr) (x : C.El) : (-f) x = -(f x) := rfl

@[simp] private theorem add_apply (p : f.Par g) (x : C.El) :
    (f + g) x = f x + g x := by
  change f x + f.tgt.id (g (f.src.id x)) = _
  rw [apply_id p.symm.src, id_apply_apply p.symm.tgt]

@[simp] private theorem sub_apply (p : f.Par g) (x : C.El) :
    (f - g) x = f x - g x := by
  change (f + -g) x = _
  rw [add_apply (show f.Par (-g) from p), neg_apply, sub_eq_add_neg]

private theorem On.neg (hf : (Sheet.Arr.On f X Y)) : (Sheet.Arr.On (-f) X Y) := ⟨hf.src,hf.tgt⟩

private theorem add_comm_of (p : f.Par g) : f + g = g + f :=
  ext p.src p.tgt fun x => by rw [add_apply p, add_apply p.symm, add_comm]

private theorem add_assoc_of (p : f.Par g) (q : g.Par h) :
    f + g + h = f + (g + h) :=
  ext rfl rfl fun x => by
    simp [p.src,p.tgt,q.src,q.tgt,add_assoc]

private theorem add_zero_arr (f : C.Arr) (X Y : C.Ob) : f + X.zero Y = f := by
  refine ext rfl rfl fun x => ?_
  change f x + f.tgt.id ((X.zero Y) _) = _
  simp

private theorem add_neg_arr (f : C.Arr) : f + -f = f.src.zero f.tgt :=
  ext rfl rfl fun _ => by simp

@[simp] private theorem neg_comp (f g : C.Arr) : (Sheet.Arr.comp (-f) g) = -((Sheet.Arr.comp f g)) := rfl

@[simp] private theorem comp_neg (f g : C.Arr) : (Sheet.Arr.comp f (-g)) = -((Sheet.Arr.comp f g)) :=
  ext rfl rfl fun x => map_neg f.run (g x)

private theorem comp_add (h : C.Arr) (p : f.Par g) :
    (Sheet.Arr.comp h (f + g)) = (Sheet.Arr.comp h f) + (Sheet.Arr.comp h g) := by
  refine ext rfl rfl fun x => ?_
  simp [p.src,p.tgt]

private theorem add_comp (p : f.Par g) (h : C.Arr) :
    (Sheet.Arr.comp (f + g) h) = (Sheet.Arr.comp f h) + (Sheet.Arr.comp g h) := by
  refine ext rfl rfl fun x => ?_
  simp [p.src,p.tgt]

private theorem mem_map :
    y ∈ f.map U ↔ ∃ x ∈ U, f x = y := Iff.rfl

private theorem mem_map_of_mem (f : C.Arr) (hx : x ∈ U) :
    f x ∈ f.map U := mem_map.mpr ⟨x,hx,rfl⟩

private theorem mem_map' :
    y ∈ f.map U ↔ ∃ x ∈ f.src.full, x ∈ U ∧ f x = y := by
  rw [mem_map]
  refine ⟨?_, by rintro ⟨x,_,hu,e⟩; exact ⟨x,hu,e⟩⟩
  rintro ⟨x,hu,rfl⟩
  exact ⟨_, f.src.id_mem x, f.src.id_mem_of_mem hu, f.apply_id rfl _⟩

private theorem mem_comap :
    x ∈ f.comap U ↔ x ∈ f.src.full ∧ f x ∈ U := Iff.rfl

private theorem map_le_iff :
    f.map U ≤ V ↔ ∀ x ∈ U, f x ∈ V :=
  ⟨fun h _ hx => h (f.mem_map_of_mem hx), by
   intro h y hy; obtain ⟨x,hx,rfl⟩ := mem_map.mp hy; exact h _ hx⟩

private theorem map_le_full (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full :=
  map_le_iff.mpr fun x _ => f.apply_mem x

private theorem comap_le_full (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => hx.1

private theorem map_mono (f : C.Arr) (h : U ≤ V) : f.map U ≤ f.map V :=
  map_le_iff.mpr fun _ hx => f.mem_map_of_mem (h hx)

private theorem comap_mono (f : C.Arr) (h : U ≤ V) : f.comap U ≤ f.comap V :=
  fun _ hx => ⟨hx.1,h hx.2⟩

private theorem map_le_iff_le_comap (hu : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  rw [map_le_iff]
  exact ⟨fun h _ hx => ⟨hu hx,h _ hx⟩, fun h _ hx => (h hx).2⟩

private theorem mem_ker :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f x = 0 := Iff.rfl

private theorem mem_im :
    y ∈ f.im ↔ ∃ x ∈ f.src.full, f x = y := Iff.rfl

private theorem ker_le_full (f : C.Arr) : f.ker ≤ f.src.full := f.comap_le_full _
private theorem im_le_full (f : C.Arr) : f.im ≤ f.tgt.full := f.map_le_full _

private theorem apply_mem_im (f : C.Arr) (x : C.El) : f x ∈ f.im :=
  mem_im.mpr ⟨_, f.src.id_mem x, f.apply_id rfl _⟩

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Arr

section P01Cut

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {x y z : C.El}

namespace Cut

private instance : IsModularLattice C.Cut where
  sup_inf_le_assoc_of_le := by
    intro U V W h x hx
    obtain ⟨hx, hxW⟩ := mem_inf.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    refine add_mem_sup hy ⟨hz, ?_⟩
    simpa using W.sub_mem hxW (h hy)

private theorem sup_inf_full_distrib (U V : C.Cut) (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = (U ⊓ X.full) ⊔ (V ⊓ X.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx.1
    rw [← Ob.id_apply hx.2, map_add]
    exact add_mem_sup ⟨X.id_mem_of_mem hy, X.id_mem y⟩ ⟨X.id_mem_of_mem hz, X.id_mem z⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

section

variable {L : Type*} [SemilatticeSup L] [OrderBot L]
variable (f : C.Ob → C.Cut → L)

variable (h : ∀ X, f X ⊥ = ⊥)
include h

end
end Cut
end Conjectures.Bsd.SeedC03.Sheet

end P01Cut

section P01Image

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

private theorem map_comp (g f : C.Arr) (U : C.Cut) :
    ((Sheet.Arr.comp g f)).map U = g.map (f.map U) := by
  apply Sheet.Cut.ext; intro y
  simp only [mem_map,comp_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩; exact ⟨x,hx,rfl⟩

private theorem comap_comp (mid : f.tgt = g.src) (U : C.Cut) :
    ((Sheet.Arr.comp g f)).comap U = f.comap (g.comap U) := by
  apply Sheet.Cut.ext; intro x
  rw [mem_comap, mem_comap, mem_comap, ← mid]
  exact ⟨fun h => ⟨h.1, f.apply_mem x, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

private theorem map_le_iff_inf_le_comap :
    f.map U ≤ V ↔ U ⊓ f.src.full ≤ f.comap V := by
  constructor
  · intro h x hx
    exact ⟨hx.2,h (mem_map_of_mem f hx.1)⟩
  · intro h y hy
    obtain ⟨x,hx,hx',rfl⟩ := mem_map'.mp hy
    exact (h (x := x) ⟨hx',hx⟩).2

private theorem map_inf_src (f : C.Arr) (U : C.Cut) :
    f.map (U ⊓ f.src.full) = f.map U :=
  le_antisymm (map_mono f inf_le_left)
    (map_le_iff_inf_le_comap.mpr ((map_le_iff_le_comap inf_le_right).mp le_rfl))

private theorem im_comp (g f : C.Arr) : ((Sheet.Arr.comp g f)).im = g.map f.im := map_comp ..
private theorem ker_comp (mid : f.tgt = g.src) : ((Sheet.Arr.comp g f)).ker = f.comap g.ker :=
  comap_comp mid ⊥

@[simp] private theorem map_bot (f : C.Arr) : f.map ⊥ = ⊥ :=
  bot_unique ((map_le_iff_le_comap bot_le).mpr bot_le)

@[simp] private theorem comap_bot (f : C.Arr) : f.comap ⊥ = f.ker := rfl

@[simp] private theorem map_full (h : f.src = X) : f.map X.full = f.im := h ▸ rfl

@[simp] private theorem comap_full (h : f.tgt = X) : f.comap X.full = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx,h ▸ f.apply_mem x⟩)

private theorem map_eq_bot_iff (h : U ≤ f.src.full) :
    f.map U = ⊥ ↔ U ≤ f.ker :=
  (le_bot_iff.symm.trans (map_le_iff_le_comap h))

private theorem map_sup (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊔ V) = f.map U ⊔ f.map V := by
  apply eq_of_forall_ge_iff; intro W
  rw [sup_le_iff, map_le_iff_inf_le_comap, map_le_iff_inf_le_comap,
    map_le_iff_inf_le_comap, sup_inf_full_distrib, sup_le_iff]

private theorem comap_inf (f : C.Arr) (U V : C.Cut) :
    f.comap (U ⊓ V) = f.comap U ⊓ f.comap V :=
  le_antisymm (le_inf (f.comap_mono inf_le_left) (f.comap_mono inf_le_right))
    (fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩)

private theorem map_inf_comap (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  apply Sheet.Cut.ext; intro y
  rw [mem_map,mem_inf,mem_map']
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨⟨x,hx'.1,hx,rfl⟩,hx'.2⟩
  · rintro ⟨⟨x,hx,hx',rfl⟩,hy⟩
    exact ⟨x,⟨hx',hx,hy⟩,rfl⟩

private theorem comap_sup_map (f : C.Arr) (V U : C.Cut) :
    f.comap (V ⊔ f.map U) = f.comap V ⊔ (U ⊓ f.src.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,z,hz,h⟩ := mem_sup.mp hx.2
    obtain ⟨w,hw,hw',rfl⟩ := mem_map'.mp hz
    refine mem_sup.mpr ⟨x - w, ⟨Cut.sub_mem _ hx.1 hw, ?_⟩, w, ⟨hw',hw⟩, sub_add_cancel ..⟩
    change f (x - w) ∈ V
    rw [map_sub, ← h, add_sub_cancel_right]
    exact hy
  · exact sup_le (f.comap_mono le_sup_left)
      (map_le_iff_inf_le_comap.mp le_sup_right)

private theorem comap_map (f : C.Arr) (U : C.Cut) :
    f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) :=
  by simpa only [bot_sup_eq,comap_bot] using comap_sup_map f ⊥ U

private theorem comap_map_of_le (hl : f.ker ≤ U) (hu : U ≤ f.src.full) :
    f.comap (f.map U) = U := by
  rw [comap_map, inf_eq_left.mpr hu, sup_eq_right.mpr hl]

private theorem map_inf (h : f.ker ≤ V) (U : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  rw [← map_inf_comap, comap_map, sup_eq_right.mpr (le_inf h f.ker_le_full),
      ← inf_assoc, map_inf_src]

end Arr

namespace Ob
open Cut Arr

private theorem map_id (X : C.Ob) (U : C.Cut) : X.id.map U = U ⊓ X.full := by
  apply le_antisymm
  · exact map_le_iff.mpr fun x hx => ⟨X.id_mem_of_mem hx,X.id_mem x⟩
  · intro x hx; exact mem_map.mpr ⟨x,hx.1,id_apply hx.2⟩

private theorem comap_id (X : C.Ob) (U : C.Cut) : X.id.comap U = U ⊓ X.full := by
  apply Sheet.Cut.ext; intro x
  rw [mem_comap,mem_inf,src_id,and_comm (a := x ∈ U)]
  exact and_congr_right fun hx => by rw [id_apply hx]

@[simp] private theorem map_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).map U = ⊥ :=
  bot_unique (map_le_iff.mpr fun _ _ => mem_bot.mpr rfl)

@[simp] private theorem comap_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).comap U = X.full :=
  le_antisymm (comap_le_full ..) (fun _ hx => ⟨hx,U.zero_mem⟩)

@[simp] private theorem im_zero (X Y : C.Ob) : (X.zero Y).im = ⊥ := map_zero_arr ..

end Ob

namespace Arr
open Cut

private theorem eq_zero_iff_im (hf : (Sheet.Arr.On f X Y)) :
    f = X.zero Y ↔ f.im = ⊥ := by
  constructor
  · rintro rfl; exact Ob.im_zero ..
  · intro h
    exact ext hf.src hf.tgt fun x => mem_bot.mp (h ▸ f.apply_mem_im x)

private theorem comp_eq_zero_iff (mid : f.tgt = g.src) :
    (Sheet.Arr.comp g f) = f.src.zero g.tgt ↔ f.im ≤ g.ker := by
  rw [eq_zero_iff_im (by exact ⟨rfl,rfl⟩), im_comp,
      map_eq_bot_iff (by rw [← mid]; exact f.im_le_full)]

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Image

section P01Cancel

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

private theorem mono_iff :
    f.Mono ↔ ∀ ⦃x : C.El⦄, x ∈ f.src.full → f x = 0 → x = 0 :=
  ⟨fun h _ hx e => mem_bot.mp (mem_of_le (le_of_eq h) (mem_ker.mpr ⟨hx,e⟩)),
   fun h => bot_unique fun _ hx => mem_bot.mpr (h hx.1 hx.2)⟩

private theorem Mono.inj (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full)
    (e : f x = f y) : x = y :=
  sub_eq_zero.mp <| mono_iff.mp m (Cut.sub_mem _ hx hy) (by rw [map_sub,e,sub_self])

private theorem Mono.ker (m : f.Mono) : f.ker = ⊥ := m

private theorem epi_iff :
    f.Epi ↔ ∀ ⦃y : C.El⦄, y ∈ f.tgt.full → ∃ x ∈ f.src.full, f x = y :=
  ⟨fun e _ hy => mem_im.mp (mem_of_le (ge_of_eq e) hy),
   fun h => le_antisymm f.im_le_full (fun _ hy => mem_im.mpr (h hy))⟩

private theorem Epi.surj (e : f.Epi) (hy : y ∈ f.tgt.full) : ∃ x ∈ f.src.full, f x = y :=
  epi_iff.mp e hy

private theorem Epi.im (e : f.Epi) : f.im = f.tgt.full := e

private theorem Iso.mono (i : f.Iso) : f.Mono := i.1
private theorem Iso.epi (i : f.Iso) : f.Epi := i.2

private theorem Mono.ker_comp (m : g.Mono) (mid : f.tgt = g.src) :
    ((Sheet.Arr.comp g f)).ker = f.ker := by
  rw [Arr.ker_comp mid,m.ker,comap_bot]

private theorem Epi.im_comp (e : f.Epi) (mid : f.tgt = g.src) :
    ((Sheet.Arr.comp g f)).im = g.im := by
  rw [Arr.im_comp,e.im,mid,map_full rfl]

private theorem Mono.comp (mg : g.Mono) (mf : f.Mono) (mid : f.tgt = g.src) :
    ((Sheet.Arr.comp g f)).Mono := (mg.ker_comp mid).trans mf

private theorem Epi.comp (eg : g.Epi) (ef : f.Epi) (mid : f.tgt = g.src) :
    ((Sheet.Arr.comp g f)).Epi := (ef.im_comp mid).trans eg

private theorem Iso.comp (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    ((Sheet.Arr.comp g f)).Iso :=
  ⟨ig.mono.comp i.mono mid,ig.epi.comp i.epi mid⟩

private theorem Mono.comap_map (m : f.Mono) (h : U ≤ f.src.full) :
    f.comap (f.map U) = U := comap_map_of_le (m.ker.le.trans bot_le) h

private theorem Mono.map_inf (m : f.Mono) (U V : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V :=
  Arr.map_inf (m.ker.le.trans bot_le) U

end Arr

namespace Ob

end Ob

namespace Arr

end Arr

namespace Exact
open Arr

private theorem comp (p : Exact f g) : (Sheet.Arr.comp g f) = f.src.zero g.tgt :=
  (comp_eq_zero_iff p.mid).mpr p.eq.le

private theorem lift (p : Exact f g) (hy : y ∈ g.src.full) (h : g y = 0) :
    ∃ x ∈ f.src.full, f x = y :=
  mem_im.mp (p.eq.symm ▸ mem_ker.mpr ⟨hy,h⟩)

end Exact
end Conjectures.Bsd.SeedC03.Sheet

end P01Cancel

section P01Plus

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

@[simp] private theorem src_fst (X Y : C.Ob) : (X.fst Y).src = (Sheet.HasPlus.plus X Y) := rfl
@[simp] private theorem tgt_fst (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
@[simp] private theorem src_snd (X Y : C.Ob) : (X.snd Y).src = (Sheet.HasPlus.plus X Y) := rfl
@[simp] private theorem tgt_snd (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
@[simp] private theorem src_inl (X Y : C.Ob) : (X.inl Y).src = X := rfl
@[simp] private theorem tgt_inl (X Y : C.Ob) : (X.inl Y).tgt = (Sheet.HasPlus.plus X Y) := rfl
@[simp] private theorem src_inr (X Y : C.Ob) : (X.inr Y).src = Y := rfl
@[simp] private theorem tgt_inr (X Y : C.Ob) : (X.inr Y).tgt = (Sheet.HasPlus.plus X Y) := rfl

variable (X Y)

private theorem fst_mem (z : C.El) : X.fst Y z ∈ X.full := (X.fst Y).apply_mem _
private theorem snd_mem (z : C.El) : X.snd Y z ∈ Y.full := (X.snd Y).apply_mem _

private def zip (x y : C.El) : C.El := X.inl Y x + X.inr Y y

@[simp] private theorem zip_mem (x y : C.El) : X.zip Y x y ∈ ((Sheet.HasPlus.plus X Y)).full :=
  Cut.add_mem _ ((X.inl Y).apply_mem _) ((X.inr Y).apply_mem _)

@[simp] private theorem fst_zip (x y : C.El) : X.fst Y (X.zip Y x y) = X.id x := C.fst_pair _ _ _ _
@[simp] private theorem snd_zip (x y : C.El) : X.snd Y (X.zip Y x y) = Y.id y := C.snd_pair _ _ _ _

@[simp] private theorem zip_fst_snd (z : C.El) :
    X.zip Y (X.fst Y z) (X.snd Y z) = ((Sheet.HasPlus.plus X Y)).id z := C.pair_fst_snd _ _ _

@[simp] private theorem zip_zero_right (x : C.El) : X.zip Y x 0 = X.inl Y x := by simp [zip]
@[simp] private theorem zip_zero_left (y : C.El) : X.zip Y 0 y = X.inr Y y := by simp [zip]

@[simp] private theorem id_zip (x y : C.El) : ((Sheet.HasPlus.plus X Y)).id (X.zip Y x y) = X.zip Y x y :=
  id_apply (zip_mem ..)

@[simp] private theorem zip_id_left (x y : C.El) : X.zip Y (X.id x) y = X.zip Y x y := by
  rw [zip, apply_id (src_inl X Y)]; rfl
private theorem zip_add (x x' y y' : C.El) :
    X.zip Y (x+x') (y+y') = X.zip Y x y + X.zip Y x' y' := by
  simp only [zip, map_add]
  exact add_add_add_comm ..

private theorem zip_neg (x y : C.El) : X.zip Y (-x) (-y) = -X.zip Y x y := by
  rw [zip, zip, map_neg, map_neg, neg_add]

private theorem zip_sub (x x' y y' : C.El) :
    X.zip Y (x-x') (y-y') = X.zip Y x y - X.zip Y x' y' := by
  simp only [sub_eq_add_neg, zip_add, zip_neg]

@[simp] private theorem fst_inl_apply (x : C.El) :
    X.fst Y (X.inl Y x) = X.id x := by
  rw [← zip_zero_right, fst_zip]

@[simp] private theorem fst_inl : (Sheet.Arr.comp (X.fst Y) (X.inl Y)) = X.id :=
  Arr.ext rfl rfl (fst_inl_apply X Y)

@[simp] private theorem fst_inr_apply (x : C.El) :
    X.fst Y (X.inr Y x) = 0 := by
  rw [← zip_zero_left, fst_zip, map_zero]

@[simp] private theorem fst_inr : (Sheet.Arr.comp (X.fst Y) (X.inr Y)) = Y.zero X :=
  Arr.ext rfl rfl (fst_inr_apply X Y)

@[simp] private theorem snd_inl_apply (x : C.El) :
    X.snd Y (X.inl Y x) = 0 := by
  rw [← zip_zero_right, snd_zip, map_zero]

@[simp] private theorem snd_inl : (Sheet.Arr.comp (X.snd Y) (X.inl Y)) = X.zero Y :=
  Arr.ext rfl rfl (snd_inl_apply X Y)

@[simp] private theorem snd_inr_apply (x : C.El) :
    X.snd Y (X.inr Y x) = Y.id x := by
  rw [← zip_zero_left, snd_zip]

@[simp] private theorem snd_inr : (Sheet.Arr.comp (X.snd Y) (X.inr Y)) = Y.id :=
  Arr.ext rfl rfl (snd_inr_apply X Y)

variable {X Y}

private theorem unzip (hz : z ∈ ((Sheet.HasPlus.plus X Y)).full) : X.zip Y (X.fst Y z) (X.snd Y z) = z := by
  rw [zip_fst_snd, id_apply hz]

private theorem exists_zip (hz : z ∈ ((Sheet.HasPlus.plus X Y)).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨_, fst_mem .., _, snd_mem .., unzip hz⟩

end Ob

namespace Arr

@[simp] private theorem src_pair (f g : C.Arr) : (f.pair g).src = f.src := rfl
@[simp] private theorem tgt_pair (f g : C.Arr) : (f.pair g).tgt = (Sheet.HasPlus.plus f.tgt g.tgt) := rfl
@[simp] private theorem src_copair (f g : C.Arr) : (f.copair g).src = (Sheet.HasPlus.plus f.src g.src) := rfl
@[simp] private theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl
@[simp] private theorem src_plus (f g : C.Arr) : ((Sheet.HasPlus.plus f g)).src = (Sheet.HasPlus.plus f.src g.src) := rfl
@[simp] private theorem tgt_plus (f g : C.Arr) : ((Sheet.HasPlus.plus f g)).tgt = (Sheet.HasPlus.plus f.tgt g.tgt) := rfl

private theorem On.pair (hf : (Sheet.Arr.On f X Y)) (hg : (Sheet.Arr.On g X Z)) :
    (Sheet.Arr.On (f.pair g) X (Sheet.HasPlus.plus Y Z)) := ⟨hf.src, by rw [tgt_pair, hf.tgt, hg.tgt]⟩

private theorem On.copair (hf : (Sheet.Arr.On f X Z)) (hg : (Sheet.Arr.On g Y Z)) :
    (Sheet.Arr.On (f.copair g) (Sheet.HasPlus.plus X Y) Z) := ⟨by simp [hf.src, hg.src], hf.tgt⟩

private theorem On.plus {W : C.Ob} (hf : (Sheet.Arr.On f X Z)) (hg : (Sheet.Arr.On g Y W)) :
    (Sheet.Arr.On (Sheet.HasPlus.plus f g) (Sheet.HasPlus.plus X Y) (Sheet.HasPlus.plus Z W)) := by simp [hf.src, hg.src, hf.tgt, hg.tgt]

private theorem pair_apply' (f g : C.Arr) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g (f.src.id x)) := by
  unfold zip
  exact congrArg (_ + ·) (id_apply_apply (f := f.tgt.inr g.tgt) rfl _)

private theorem pair_apply (h : f.src = g.src) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g x) := by
  rw [pair_apply', apply_id h.symm]

private theorem On.pair_apply (hf : (Sheet.Arr.On f X Y)) (hg : (Sheet.Arr.On g X Z)) (x : C.El) :
    f.pair g x = Y.zip Z (f x) (g x) := by
  rw [Arr.pair_apply (hf.src.trans hg.src.symm), hf.tgt, hg.tgt]

private theorem copair_apply' (f g : C.Arr) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
  congrArg (fun t => _ + f.tgt.id (g t)) (apply_id (f := f.src.snd g.src) rfl z)

private theorem copair_apply (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z) := by
  rw [copair_apply', id_apply_apply h.symm]

private theorem plus_apply (f g : C.Arr) (z : C.El) :
    ((Sheet.HasPlus.plus f g)) z = f.tgt.zip g.tgt (f (f.src.fst g.src z)) (g (f.src.snd g.src z)) :=
  pair_apply (f := (Sheet.Arr.comp f (f.src.fst g.src))) (g := (Sheet.Arr.comp g (f.src.snd g.src))) rfl _

@[simp] private theorem copair_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    f.copair g (X.inl Y x) = f x := by
  subst X Y
  simp [copair_apply']

@[simp] private theorem copair_inl (hf : f.src = X) (hg : g.src = Y) :
    (Sheet.Arr.comp (f.copair g) (X.inl Y)) = f :=
  Arr.ext hf.symm rfl (copair_inl_apply hf hg)

@[simp] private theorem fst_plus_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (((Sheet.HasPlus.plus f g)) x) = f (f.src.fst g.src x) := by
  subst X Y
  simp [plus_apply]

@[simp] private theorem fst_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Sheet.Arr.comp (X.fst Y) ((Sheet.HasPlus.plus f g))) = (Sheet.Arr.comp f (f.src.fst g.src)) :=
  Arr.ext rfl hf.symm (fst_plus_apply hf hg)

@[simp] private theorem plus_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    ((Sheet.HasPlus.plus f g)) (X.inl Y x) = f.tgt.inl g.tgt (f x) := by
  subst X Y
  simp [plus_apply]

@[simp] private theorem plus_inl (hf : f.src = X) (hg : g.src = Y) :
    (Sheet.Arr.comp ((Sheet.HasPlus.plus f g)) (X.inl Y)) = (Sheet.Arr.comp (f.tgt.inl g.tgt) f) :=
  Arr.ext hf.symm rfl (plus_inl_apply hf hg)

@[simp] private theorem copair_inr_apply (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x : C.El) :
    f.copair g (X.inr Y x) = g x := by
  subst X Y
  simp [copair_apply h]

@[simp] private theorem copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) :
    (Sheet.Arr.comp (f.copair g) (X.inr Y)) = g :=
  Arr.ext hg.symm h (copair_inr_apply hf hg h)

@[simp] private theorem snd_plus_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.snd Y (((Sheet.HasPlus.plus f g)) x) = g (f.src.snd g.src x) := by
  subst X Y
  simp [plus_apply]

@[simp] private theorem snd_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Sheet.Arr.comp (X.snd Y) ((Sheet.HasPlus.plus f g))) = (Sheet.Arr.comp g (f.src.snd g.src)) :=
  Arr.ext rfl hg.symm (snd_plus_apply hf hg)

@[simp] private theorem plus_inr_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    ((Sheet.HasPlus.plus f g)) (X.inr Y x) = f.tgt.inr g.tgt (g x) := by
  subst X Y
  simp [plus_apply]

@[simp] private theorem plus_inr (hf : f.src = X) (hg : g.src = Y) :
    (Sheet.Arr.comp ((Sheet.HasPlus.plus f g)) (X.inr Y)) = (Sheet.Arr.comp (f.tgt.inr g.tgt) g) :=
  Arr.ext hg.symm rfl (plus_inr_apply hf hg)

@[simp] private theorem pair_fst_snd_id (X Y : C.Ob) : (X.fst Y).pair (X.snd Y) = ((Sheet.HasPlus.plus X Y)).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [pair_apply, tgt_fst, tgt_snd, zip_fst_snd]
  rfl

private theorem inl_fst_add_inr_snd (X Y : C.Ob) :
    (Sheet.Arr.comp (X.inl Y) (X.fst Y)) + (Sheet.Arr.comp (X.inr Y) (X.snd Y)) = ((Sheet.HasPlus.plus X Y)).id :=
  pair_fst_snd_id X Y

private theorem pair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.pair (X.zero Y) = (Sheet.Arr.comp (f.tgt.inl Y) f) := by
  refine Arr.ext rfl rfl ?_
  simp [pair_apply']

private theorem pair_zero_left (Y : C.Ob) (h : f.src = X) :
    (X.zero Y).pair f = (Sheet.Arr.comp (Y.inr f.tgt) f) := by
  refine Arr.ext h.symm rfl ?_
  simp [pair_apply', h]

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Plus

section P01Graph

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

private theorem Cut.le_of_zip (hu : U ≤ ((Sheet.HasPlus.plus X Y)).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U → X.zip Y x y ∈ V) : U ≤ V := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
  exact h _ hx _ hy hz

private theorem Cut.ext_zip (hu : U ≤ ((Sheet.HasPlus.plus X Y)).full) (hv : V ≤ ((Sheet.HasPlus.plus X Y)).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U ↔ X.zip Y x y ∈ V) : U = V :=
  le_antisymm (le_of_zip hu fun _ hx _ hy => (h _ hx _ hy).mp)
    (le_of_zip hv fun _ hx _ hy => (h _ hx _ hy).mpr)

namespace Arr

private theorem mem_graph : z ∈ f.graph ↔ z ∈ ((Sheet.HasPlus.plus f.src f.tgt)).full ∧
    f (f.src.fst f.tgt z) = f.src.snd f.tgt z := by
  change (∃ x ∈ f.src.full, f.src.id.pair f x = z) ↔ _
  constructor
  · rintro ⟨x, _, rfl⟩
    rw [pair_apply (f := f.src.id) (g := f) rfl, tgt_id, Ob.zip_id_left]
    exact ⟨Ob.zip_mem _ _ _ _, by rw [Ob.fst_zip, Ob.snd_zip, apply_id (f := f) rfl, id_apply_apply (f := f) rfl]⟩
  · rintro ⟨hz, he⟩
    refine ⟨_, fst_mem _ f.tgt z, ?_⟩
    rw [pair_apply, he, tgt_id, zip_id_left, unzip hz]
    rfl

private theorem On.mem_graph (hf : (Sheet.Arr.On f X Y)) : z ∈ f.graph ↔ z ∈ ((Sheet.HasPlus.plus X Y)).full ∧
    f (X.fst Y z) = X.snd Y z := by rw [Arr.mem_graph, hf.src, hf.tgt]

private theorem graph_le_full (f : C.Arr) : f.graph ≤ ((Sheet.HasPlus.plus f.src f.tgt)).full :=
  fun _ hz => (mem_graph.mp hz).1

private theorem On.graph_le_full (hf : (Sheet.Arr.On f X Y)) : f.graph ≤ ((Sheet.HasPlus.plus X Y)).full := by
  rw [← hf.src, ← hf.tgt]
  exact f.graph_le_full

private theorem On.zip_mem_graph (hf : (Sheet.Arr.On f X Y)) (hy : y ∈ Y.full) :
    X.zip Y x y ∈ f.graph ↔ f x = y := by
  rw [hf.mem_graph, and_iff_right (zip_mem ..), fst_zip, snd_zip, apply_id hf.src,
    id_apply hy]

private theorem zip_mem_graph (hy : y ∈ f.tgt.full) :
    f.src.zip f.tgt x y ∈ f.graph ↔ f x = y := f.on_self.zip_mem_graph hy

private theorem On.mem_graph_apply (hf : (Sheet.Arr.On f X Y)) (x : C.El) : X.zip Y x (f x) ∈ f.graph :=
  (hf.zip_mem_graph (hf.apply_mem _)).mpr rfl

@[simp] private theorem mem_graph_apply (f : C.Arr) (x : C.El) :
    f.src.zip f.tgt x (f x) ∈ f.graph := f.on_self.mem_graph_apply x

private theorem graph_le_iff (h : f.Par g) : f.graph ≤ g.graph ↔ f = g := by
  constructor
  · intro hle
    exact ext h.src h.tgt fun x =>
      ((zip_mem_graph (On.apply_mem h x)).mp (hle (On.mem_graph_apply h x))).symm
  · rintro rfl; exact le_rfl

private theorem graph_inj (h : f.Par g) : f.graph = g.graph ↔ f = g :=
  ⟨fun he => (graph_le_iff h).mp he.le, congrArg _⟩

end Arr
namespace Ob

private theorem exists_arr (X Y : C.Ob) (hu : U ≤ ((Sheet.HasPlus.plus X Y)).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f, ((Sheet.Arr.On f X Y)) ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem _) (by simp)
    map_add' := fun x x' => uniq (Cut.add_mem _ (mem x) (mem x')) (by
      rw [zip_add]
      exact U.add_mem (zipval x) (zipval x'))
  }

  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro x
      exact uniq (x := X.id x) (mem x) (by rw [zip_id_left]; exact zipval x)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip Y x (val x) = z) ↔ z ∈ U
        constructor
        · rintro ⟨x, _, rfl⟩
          exact zipval x
        · intro hz
          obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
          exact ⟨x, hx, by rw [uniq hy hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : (Sheet.Arr.On f X Y) := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip hf.graph_le_full hu ?_⟩
  intro x _ y hy
  rw [hf.zip_mem_graph hy]
  exact ⟨fun e => e ▸ zipval x, uniq hy⟩

private structure IsGraph (X Y : C.Ob) (U : C.Cut) : Prop where
  le_full : U ≤ ((Sheet.HasPlus.plus X Y)).full
  total : (X.fst Y).map U = X.full
  single : (X.inr Y).comap U = ⊥

private theorem IsGraph.exists_unique (h : X.IsGraph Y U) (hx : x ∈ X.full) :
    ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
  have : x ∈ (X.fst Y).map U := h.total.symm ▸ hx
  obtain ⟨z, hz, rfl⟩ := this
  have hzip : X.zip Y (X.fst Y z) (X.snd Y z) ∈ U := by
    rw [unzip (h.le_full hz)]
    exact hz
  refine ⟨_, ⟨snd_mem X Y z, hzip⟩, ?_⟩
  rintro y ⟨hy, hzip'⟩
  have hsub := U.sub_mem hzip' hzip
  rw [← zip_sub, sub_self, zip_zero_left] at hsub
  have : y - X.snd Y z ∈ (X.inr Y).comap U :=
    ⟨Cut.sub_mem Y.full hy (snd_mem X Y z), hsub⟩
  rwa [h.single, Cut.mem_bot, sub_eq_zero] at this

private theorem IsGraph.exists_arr (h : X.IsGraph Y U) : ∃ f, ((Sheet.Arr.On f X Y)) ∧ f.graph = U :=
  Ob.exists_arr X Y h.le_full fun _ hx => h.exists_unique hx

end Ob
namespace Arr

private theorem On.isGraph (hf : (Sheet.Arr.On f X Y)) : X.IsGraph Y f.graph := by
  refine ⟨hf.graph_le_full, le_antisymm ?_ ?_, le_bot_iff.mp ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact fst_mem X Y z
  · intro x hx
    exact ⟨_, hf.mem_graph_apply x, by rw [fst_zip, id_apply hx]⟩
  · intro y hy
    have hz : X.inr Y y ∈ f.graph := hy.2
    rw [← zip_zero_left, hf.zip_mem_graph hy.1, map_zero] at hz
    exact hz.symm

private theorem isGraph (f : C.Arr) : f.src.IsGraph f.tgt f.graph := f.on_self.isGraph

end Arr

namespace Ob

end Ob
end Conjectures.Bsd.SeedC03.Sheet

end P01Graph

section P01Box

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

private theorem mem_box_iff_exists : z ∈ X.box Y U V ↔ ∃ x ∈ U, ∃ y ∈ V, X.zip Y x y = z := by
  rw [box, Cut.mem_sup]
  simp only [mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

private theorem mem_box : z ∈ X.box Y U V ↔ z ∈ ((Sheet.HasPlus.plus X Y)).full ∧ X.fst Y z ∈ U ∧ X.snd Y z ∈ V := by
  constructor
  · rw [mem_box_iff_exists]
    rintro ⟨x, hx, y, hy, rfl⟩
    rw [fst_zip, snd_zip]
    exact ⟨zip_mem .., X.id_mem_of_mem hx, Y.id_mem_of_mem hy⟩
  · rintro ⟨hz, hx, hy⟩
    exact mem_box_iff_exists.mpr ⟨_, hx, _, hy, unzip hz⟩

variable (X Y)

private theorem box_le_full (U V : C.Cut) : X.box Y U V ≤ ((Sheet.HasPlus.plus X Y)).full :=
  fun _ h => (mem_box.mp h).1

private theorem box_eq (U V : C.Cut) :
    X.box Y U V = (X.fst Y).comap U ⊓ (X.snd Y).comap V := by
  apply Sheet.Cut.ext; intro z
  rw [mem_box, Cut.mem_inf, mem_comap, mem_comap, src_fst, src_snd,
    and_and_and_comm, and_self]

private theorem box_inf (U U' V V' : C.Cut) :
    X.box Y (U ⊓ U') (V ⊓ V') = X.box Y U V ⊓ X.box Y U' V' := by
  simp only [box_eq, comap_inf]
  exact inf_inf_inf_comm ..

@[simp] private theorem box_bot_bot : X.box Y ⊥ ⊥ = ⊥ := by simp [box]

@[simp] private theorem box_full_full : X.box Y X.full Y.full = ((Sheet.HasPlus.plus X Y)).full := by
  rw [box_eq, Arr.comap_full (f := X.fst Y) (X := X) rfl, Arr.comap_full (f := X.snd Y) (X := Y) rfl]
  exact inf_idem _

private theorem map_fst_box (U V : C.Cut) :
    (X.fst Y).map (X.box Y U V) = U ⊓ X.full := by
  simp [box, map_sup, ← map_comp, map_id]

private theorem map_snd_box (U V : C.Cut) :
    (X.snd Y).map (X.box Y U V) = V ⊓ Y.full := by
  simp [box, map_sup, ← map_comp, map_id]

variable {X Y}

private theorem le_box_iff {W : C.Cut} (hw : W ≤ ((Sheet.HasPlus.plus X Y)).full) :
    W ≤ X.box Y U V ↔ (X.fst Y).map W ≤ U ∧ (X.snd Y).map W ≤ V := by
  rw [box_eq, le_inf_iff, map_le_iff_le_comap, map_le_iff_le_comap] <;> exact hw

private theorem box_le_box_iff {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ X.box Y W T ↔ U ≤ W ∧ V ≤ T := by
  rw [le_box_iff (box_le_full ..), map_fst_box, map_snd_box,
    inf_eq_left.mpr hu, inf_eq_left.mpr hv]

private theorem box_inj {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ X.full) (ht : T ≤ Y.full) :
    X.box Y U V = X.box Y W T ↔ U = W ∧ V = T := by
  rw [le_antisymm_iff, box_le_box_iff hu hv, box_le_box_iff hw ht,
    and_and_and_comm, ← le_antisymm_iff, ← le_antisymm_iff]

end Ob

namespace Arr

private theorem map_plus_box (hf : f.src = X) (hg : g.src = Y) (U V : C.Cut) :
    ((Sheet.HasPlus.plus f g)).map (X.box Y U V) = f.tgt.box g.tgt (f.map U) (g.map V) := by
  rw [box, map_sup, ← map_comp, ← map_comp, plus_inl hf hg, plus_inr hf hg,
    map_comp, map_comp, box]

private theorem comap_plus_box (hf : f.tgt = X) (hg : g.tgt = Y) (U V : C.Cut) :
    ((Sheet.HasPlus.plus f g)).comap (X.box Y U V) = f.src.box g.src (f.comap U) (g.comap V) := by
  subst X Y
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_plus, snd_plus,
    comap_comp, comap_comp, box_eq] <;> rfl

private theorem On.map_plus_box {W : C.Ob} (hf : (Sheet.Arr.On f X Z)) (hg : (Sheet.Arr.On g Y W)) (U V : C.Cut) :
    ((Sheet.HasPlus.plus f g)).map (X.box Y U V) = Z.box W (f.map U) (g.map V) := by
  rw [Arr.map_plus_box hf.src hg.src, hf.tgt, hg.tgt]

private theorem On.comap_plus_box {W : C.Ob} (hf : (Sheet.Arr.On f X Z)) (hg : (Sheet.Arr.On g Y W)) (U V : C.Cut) :
    ((Sheet.HasPlus.plus f g)).comap (Z.box W U V) = X.box Y (f.comap U) (g.comap V) := by
  rw [Arr.comap_plus_box hf.tgt hg.tgt, hf.src, hg.src]

private theorem im_plus (f g : C.Arr) : ((Sheet.HasPlus.plus f g)).im = f.tgt.box g.tgt f.im g.im := by
  rw [im, src_plus, ← box_full_full, map_plus_box rfl rfl]
  rfl

private theorem ker_plus (f g : C.Arr) : ((Sheet.HasPlus.plus f g)).ker = f.src.box g.src f.ker g.ker := by
  rw [ker, ← box_bot_bot f.tgt g.tgt, comap_plus_box rfl rfl]
  rfl

@[simp] private theorem mono_plus : ((Sheet.HasPlus.plus f g)).Mono ↔ f.Mono ∧ g.Mono := by
  rw [Mono, ker_plus, ← box_bot_bot f.src g.src,
    box_inj f.ker_le_full g.ker_le_full bot_le bot_le]
  rfl

@[simp] private theorem epi_plus : ((Sheet.HasPlus.plus f g)).Epi ↔ f.Epi ∧ g.Epi := by
  rw [Epi, im_plus, tgt_plus, ← box_full_full,
    box_inj f.im_le_full g.im_le_full le_rfl le_rfl]
  rfl

@[simp] private theorem iso_plus : ((Sheet.HasPlus.plus f g)).Iso ↔ f.Iso ∧ g.Iso := by
  rw [Iso, mono_plus, epi_plus, and_and_and_comm]
  rfl

private theorem Mono.plus (hf : f.Mono) (hg : g.Mono) : ((Sheet.HasPlus.plus f g)).Mono := mono_plus.mpr ⟨hf, hg⟩
private theorem Epi.plus (hf : f.Epi) (hg : g.Epi) : ((Sheet.HasPlus.plus f g)).Epi := epi_plus.mpr ⟨hf, hg⟩
private theorem Iso.plus (hf : f.Iso) (hg : g.Iso) : ((Sheet.HasPlus.plus f g)).Iso := iso_plus.mpr ⟨hf, hg⟩

end Arr

private theorem Exact.plus (p : Exact f a) (q : Exact g b) : Exact ((Sheet.HasPlus.plus f g)) ((Sheet.HasPlus.plus a b)) where
  mid := by rw [tgt_plus, src_plus, p.mid, q.mid]
  eq := by rw [im_plus, ker_plus, p.eq, q.eq, p.mid, q.mid]

private theorem ShortExact.plus (p : ShortExact f a) (q : ShortExact g b) :
    ShortExact ((Sheet.HasPlus.plus f g)) ((Sheet.HasPlus.plus a b)) :=
  ⟨p.toExact.plus q.toExact, p.mono.plus q.mono, p.epi.plus q.epi⟩

namespace Arr

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Box

section P01Sub

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr

end Arr

namespace Ob
open Arr Cut

section Reg
variable [C.Reg]

@[simp] private theorem incl_inf (X : C.Ob) (U : C.Cut) : X.incl (U ⊓ X.full) = X.incl U := by
  simp [incl]

@[simp] private theorem sub_inf (X : C.Ob) (U : C.Cut) : X.sub (U ⊓ X.full) = X.sub U :=
  congrArg Arr.src (incl_inf ..)

end Reg

section Coker
variable [C.Coker]

end Coker

section
variable [C.Ab]

end
end Ob
end Conjectures.Bsd.SeedC03.Sheet

end P01Sub

section P01ImageAdd

namespace Conjectures.Bsd.SeedC03.Sheet.Arr

variable {C : Sheet} {f g : C.Arr}

end Conjectures.Bsd.SeedC03.Sheet.Arr

end P01ImageAdd

end

noncomputable section

private theorem pOneSubtraction {source target : Type*} [AddCommGroup source]
    [AddCommGroup target] (arrow : source →+ target) (left right : source) :
    arrow (left - right) = arrow left - arrow right := map_sub arrow left right

private theorem pOneAddition {source target : Type*} [AddCommGroup source]
    [AddCommGroup target] (arrow : source →+ target) (left right : source) :
    arrow (left + right) = arrow left + arrow right := map_add arrow left right

section P01BuilderSeed

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w

private structure Preadd (O : Type u) (Hom : O → O → Type v)
    [∀ A B, AddCommGroup (Hom A B)] where
  id (A) : Hom A A
  comp {A B C} : Hom B C → Hom A B → Hom A C
  plus : O → O → O
  inl (A B) : Hom A (plus A B)
  inr (A B) : Hom B (plus A B)
  fst (A B) : Hom (plus A B) A
  snd (A B) : Hom (plus A B) B
  id_comp {A B} (f : Hom A B) : comp (id B) f = f
  comp_id {A B} (f : Hom A B) : comp f (id A) = f
  comp_assoc {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp (comp h g) f = comp h (comp g f)
  comp_add {A B C} (h : Hom B C) (f g : Hom A B) :
    comp h (f + g) = comp h f + comp h g
  distributeAfter {A B C} (f g : Hom B C) (h : Hom A B) :
    comp (f + g) h = comp f h + comp g h
  fst_inl (A B) : comp (fst A B) (inl A B) = id A
  fst_inr (A B) : comp (fst A B) (inr A B) = 0
  snd_inl (A B) : comp (snd A B) (inl A B) = 0
  snd_inr (A B) : comp (snd A B) (inr A B) = id B
  biprod (A B) : comp (inl A B) (fst A B) + comp (inr A B) (snd A B) = id (plus A B)

variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

private structure Seed (P : Preadd O Hom) (Cut : O → Type w)
    [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)] where
  map {A B} : Hom A B → Cut A → Cut B
  comap {A B} : Hom A B → Cut B → Cut A
  gc {A B} (f : Hom A B) (u v) : map f u ≤ v ↔ u ≤ comap f v
  map_id {A} (u : Cut A) : map (P.id A) u = u
  map_comp {A B C} (f : Hom B C) (g : Hom A B) (u) :
    map (P.comp f g) u = map f (map g u)
  map_zero (A B) (u) : map (0 : Hom A B) u = ⊥
  map_sub {A B} (f g : Hom A B) (u) : map (f - g) u ≤ map f u ⊔ map g u

namespace Preadd

variable (system : Preadd O Hom)

@[simp] private theorem identityLeft {source target} (arrow : Hom source target) :
    system.comp (system.id target) arrow = arrow := system.id_comp arrow

@[simp] private theorem identityRight {source target} (arrow : Hom source target) :
    system.comp arrow (system.id source) = arrow := system.comp_id arrow

@[simp] private theorem simplify_fst_inl (left right) :
    system.comp (system.fst left right) (system.inl left right) = system.id left :=
  system.fst_inl left right

@[simp] private theorem simplify_fst_inr (left right) :
    system.comp (system.fst left right) (system.inr left right) = 0 :=
  system.fst_inr left right

@[simp] private theorem simplify_snd_inl (left right) :
    system.comp (system.snd left right) (system.inl left right) = 0 :=
  system.snd_inl left right

@[simp] private theorem simplify_snd_inr (left right) :
    system.comp (system.snd left right) (system.inr left right) = system.id right :=
  system.snd_inr left right

end Preadd

section
variable {preadd : Preadd O Hom} {cuts : O → Type w}
  [∀ index, Lattice (cuts index)] [∀ index, BoundedOrder (cuts index)] (seedData : Seed preadd cuts)

@[simp] private theorem Seed.mapIdentity {point} (entry : cuts point) :
    seedData.map (preadd.id point) entry = entry := seedData.map_id entry

@[simp] private theorem Seed.mapZero (source target) (entry : cuts source) :
    seedData.map (0 : Hom source target) entry = ⊥ := seedData.map_zero source target entry

end

namespace Seed

variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

private def WeakPB (s : Seed P Cut) : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A C) (g : Hom B C) (u : Cut A) (v : Cut B),
    s.map f u ≤ s.map g v →
      ∃ (D : O) (p : Hom D A) (q : Hom D B) (w : Cut D),
        s.map p w = u ∧ s.map q w ≤ v ∧ s.map (P.comp f p - P.comp g q) w = ⊥

universe x

private structure Model (s : Seed P Cut) where
  El : O → Type x
  [group : ∀ A, AddCommGroup (El A)]
  act {A B} : Hom A B → El A →+ El B
  sub {A} : Cut A → AddSubgroup (El A)
  act_id (A) : act (P.id A) = AddMonoidHom.id _
  act_comp {A B C} (f : Hom B C) (g : Hom A B) :
    act (P.comp f g) = (act f).comp (act g)
  act_add {A B} (f g : Hom A B) : act (f + g) = act f + act g
  sub_le {A} (u v : Cut A) : sub u ≤ sub v ↔ u ≤ v
  sub_top (A) : sub (⊤ : Cut A) = ⊤
  sub_bot (A) : sub (⊥ : Cut A) = ⊥
  sub_inf {A} (u v : Cut A) : sub (u ⊓ v) = sub u ⊓ sub v
  sub_map {A B} (f : Hom A B) (u : Cut A) : sub (s.map f u) = (sub u).map (act f)
  sub_comap {A B} (f : Hom A B) (v : Cut B) : sub (s.comap f v) = (sub v).comap (act f)

private instance {seedInfo : Seed P Cut} (modelValue : Model seedInfo) (point : O) :
    AddCommGroup (modelValue.El point) := modelValue.group point

private def Model.Intersection {s : Seed P Cut} (m : Model s) : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ a, (∀ w ∈ S, a ∈ m.sub w) → a ∈ m.sub v

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeed

section P01BuilderSeedBasic

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

namespace Preadd

variable (P : Preadd O Hom) {A B C : O}

private def compL (h : Hom B C) : Hom A B →+ Hom A C :=
  AddMonoidHom.mk' _ (P.comp_add h)

private def compR (h : Hom A B) : Hom B C →+ Hom A C :=
  AddMonoidHom.mk' (fun f => P.comp f h) (fun f g => P.distributeAfter f g h)

@[simp] private theorem comp_zero (h : Hom B C) (A) :
    P.comp h (0 : Hom A B) = 0 := map_zero (P.compL h)

@[simp] private theorem zero_comp (h : Hom A B) (C) :
    P.comp (0 : Hom B C) h = 0 := map_zero (P.compR h)

private theorem sub_comp (f g : Hom B C) (h : Hom A B) :
    P.comp (f - g) h = P.comp f h - P.comp g h := map_sub (P.compR h) f g

private theorem comp_neg (h : Hom B C) (f : Hom A B) :
    P.comp h (-f) = -P.comp h f := map_neg (P.compL h) f

private theorem neg_comp (f : Hom B C) (h : Hom A B) :
    P.comp (-f) h = -P.comp f h := map_neg (P.compR h) f

end Preadd

namespace Seed
variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B : O}

private theorem galois (f : Hom A B) : GaloisConnection (s.map f) (s.comap f) := fun u v => s.gc f u v

private theorem monotone_map (f : Hom A B) : Monotone (s.map f) := (s.galois f).monotone_l
@[simp] private theorem map_bot (f : Hom A B) : s.map f ⊥ = ⊥ := (s.galois f).l_bot
@[simp] private theorem comap_top (f : Hom A B) : s.comap f ⊤ = ⊤ := (s.galois f).u_top

private theorem map_sup (f : Hom A B) (u v) : s.map f (u ⊔ v) = s.map f u ⊔ s.map f v :=
  (s.galois f).l_sup

@[simp] private theorem map_neg (f : Hom A B) (u) : s.map (-f) u = s.map f u := by
  have a (g : Hom A B) : s.map (-g) u ≤ s.map g u := by
    simpa [s.map_zero] using s.map_sub 0 g u
  exact le_antisymm (a f) (by simpa using a (-f))

private theorem map_add (f g : Hom A B) (u) : s.map (f + g) u ≤ s.map f u ⊔ s.map g u := by
  simpa using s.map_sub f (-g) u

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeedBasic

section P01BuilderPreaddPlus

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

namespace Preadd
variable (P : Preadd O Hom)
variable {A B C D : O}

private def pair (f : Hom C A) (g : Hom C B) : Hom C (P.plus A B) :=
  P.comp (P.inl A B) f + P.comp (P.inr A B) g

private def copair (f : Hom A C) (g : Hom B C) : Hom (P.plus A B) C :=
  P.comp f (P.fst A B) + P.comp g (P.snd A B)

@[simp] private theorem fst_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.fst A B) (P.pair f g) = f := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] private theorem snd_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.snd A B) (P.pair f g) = g := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] private theorem copair_inl (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inl A B) = f := by
  simp [copair, distributeAfter, comp_assoc]

@[simp] private theorem copair_inr (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inr A B) = g := by
  simp [copair, distributeAfter, comp_assoc]

@[simp] private theorem pair_fst_snd (A B) :
    P.pair (P.fst A B) (P.snd A B) = P.id _ := P.biprod A B

end Preadd

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderPreaddPlus

section P01BuilderSeedPlus

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

private theorem comap_inf (f : Hom A B) (v w) :
    s.comap f (v ⊓ w) = s.comap f v ⊓ s.comap f w := (s.galois f).u_inf

@[simp] private theorem comap_id (v : Cut A) : s.comap (P.id A) v = v :=
  eq_of_forall_le_iff fun u => by rw [← s.gc, map_id]

private theorem comap_comp (f : Hom B C) (g : Hom A B) (v) :
    s.comap (P.comp f g) v = s.comap g (s.comap f v) :=
  eq_of_forall_le_iff fun u => by simp only [← s.gc, s.map_comp]

private def box (u : Cut A) (v : Cut B) :=
  s.comap (P.fst A B) u ⊓ s.comap (P.snd A B) v

private theorem le_box (z) (u : Cut A) (v : Cut B) :
    z ≤ s.box u v ↔ s.map (P.fst A B) z ≤ u ∧ s.map (P.snd A B) z ≤ v := by
  rw [box, le_inf_iff, s.gc, s.gc]

private theorem box_eq (u : Cut A) (v : Cut B) :
    s.box u v = s.map (P.inl A B) u ⊔ s.map (P.inr A B) v := by
  apply le_antisymm
  · obtain ⟨h,k⟩ := (s.le_box ..).mp (show s.box u v ≤ _ from le_rfl)
    have e := s.map_add (P.comp (P.inl A B) (P.fst A B))
      (P.comp (P.inr A B) (P.snd A B)) (s.box u v)
    rw [P.biprod, map_id, map_comp, map_comp] at e
    exact e.trans (sup_le_sup (s.monotone_map _ h) (s.monotone_map _ k))
  · simp [le_box, map_sup, ← map_comp]

@[simp] private theorem map_fst_box (u : Cut A) (v : Cut B) :
    s.map (P.fst A B) (s.box u v) = u := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] private theorem map_snd_box (u : Cut A) (v : Cut B) :
    s.map (P.snd A B) (s.box u v) = v := by
  simp [box_eq, map_sup, ← map_comp]

private theorem comap_fst (B) (u : Cut A) :
    s.comap (P.fst A B) u = s.box u ⊤ := by simp [box]

@[simp] private theorem box_bot_bot (A B) : s.box (⊥ : Cut A) (⊥ : Cut B) = ⊥ := by simp [box_eq]

private theorem box_inf (u u' : Cut A) (v v' : Cut B) :
    s.box (u ⊓ u') (v ⊓ v') = s.box u v ⊓ s.box u' v' := by
  simp only [box, comap_inf]
  exact inf_inf_inf_comm ..

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeedPlus

section P01BuilderSeedPullback

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

private def Excision : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A B) (g : Hom A C) (u : Cut A),
    s.map f (u ⊓ s.comap g ⊥) = s.map f u →
      s.map g (u ⊓ s.comap f ⊥) = s.map g u

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSeedPullback

section P01BuilderDisplay

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed

open Sheet

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

private structure Display (s : Seed P Cut) (C : Sheet) where
  obj : O → C.Ob
  arr {A B} : Hom A B → C.Arr
  cut {A} : Cut A → C.Cut
  arr_on {A B} (f : Hom A B) : (Sheet.Arr.On (arr f) (obj A) (obj B))
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B D} (g : Hom B D) (f : Hom A B) : arr (P.comp g f) = (Sheet.Arr.comp (arr g) (arr f))
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  cut_top (A) : cut (⊤ : Cut A) = (obj A).full
  cut_bot (A) : cut (⊥ : Cut A) = ⊥
  cut_inf {A} (u v : Cut A) : cut (u ⊓ v) = cut u ⊓ cut v
  cut_map {A B} (f : Hom A B) (u) : cut (s.map f u) = (arr f).map (cut u)
  cut_comap {A B} (f : Hom A B) (v) : cut (s.comap f v) = (arr f).comap (cut v)

namespace Display
variable {s : Seed P Cut} {C : Sheet} (F : Display s C)

private structure Strict : Prop where
  obj_plus (A B) : F.obj (P.plus A B) = (Sheet.HasPlus.plus (F.obj A) (F.obj B))
  arr_inl (A B) : F.arr (P.inl A B) = (F.obj A).inl (F.obj B)
  arr_inr (A B) : F.arr (P.inr A B) = (F.obj A).inr (F.obj B)
  arr_fst (A B) : F.arr (P.fst A B) = (F.obj A).fst (F.obj B)
  arr_snd (A B) : F.arr (P.snd A B) = (F.obj A).snd (F.obj B)

private structure ExactCopy : Prop where
  cut_le {A} (u v : Cut A) : F.cut u ≤ F.cut v ↔ u ≤ v
  cut_surj {A} {U} (h : U ≤ (F.obj A).full) : ∃ u : Cut A, F.cut u = U

private structure Simulation : Prop extends F.Strict, F.ExactCopy where
  obj_bij : Function.Bijective F.obj

private def Intersection : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ x ∈ (F.obj A).full, (∀ w ∈ S, x ∈ F.cut w) → x ∈ F.cut v

end Display

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderDisplay

section P01BuilderDisplayAPI

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Display
open Sheet

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {A B K : O}

@[simp] private theorem src_arr (f : Hom A B) : (F.arr f).src = F.obj A := (F.arr_on f).src
@[simp] private theorem tgt_arr (f : Hom A B) : (F.arr f).tgt = F.obj B := (F.arr_on f).tgt

private theorem arr_par (f g : Hom A B) : (F.arr f).Par (F.arr g) :=
  (F.arr_on f).par (F.arr_on g)

private def run (A B) : Hom A B →+ (C.El →+ C.El) :=
  AddMonoidHom.mk' (fun f => (F.arr f).run) fun f g => by
    apply AddMonoidHom.ext
    intro x
    change F.arr (f + g) x = _
    rw [F.arr_add]
    exact Arr.add_apply (F.arr_par ..) x

@[simp] private theorem arr_zero (A B) :
    F.arr (0 : Hom A B) = (F.obj A).zero (F.obj B) :=
  Arr.ext (F.src_arr _) (F.tgt_arr _) (DFunLike.congr_fun (F.run A B).map_zero)

private theorem arr_neg (f : Hom A B) : F.arr (-f) = -F.arr f :=
  Arr.ext (F.arr_par (-f) f).src (F.arr_par (-f) f).tgt
    (DFunLike.congr_fun ((F.run A B).map_neg f))

private theorem arr_sub (f g : Hom A B) : F.arr (f - g) = F.arr f - F.arr g := by
  rw [sub_eq_add_neg, arr_add, arr_neg]; rfl

private theorem cut_mono : Monotone (F.cut (A := A)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← cut_inf, inf_eq_left.mpr h])

private theorem cut_full (u : Cut A) : F.cut u ≤ (F.obj A).full := by
  rw [← F.cut_top]
  exact F.cut_mono le_top

private theorem im_arr (f : Hom A B) : (F.arr f).im = F.cut (s.map f ⊤) := by
  rw [Arr.im, src_arr, cut_map, cut_top]

private theorem arr_eq (f g : Hom A B) : F.arr f = F.arr g ↔ F.cut (s.map (f - g) ⊤) = ⊥ := by
  rw [cut_map, arr_sub, ← le_bot_iff, Arr.map_le_iff, cut_top]
  constructor
  · intro h x _
    simp [h]
  · intro h
    exact (F.arr_on f).ext (F.arr_on g) fun x hx => by simpa [sub_eq_zero] using h x hx

variable {F}

namespace Strict
variable (h : F.Strict)
include h

private theorem arr_pair (f : Hom K A) (g : Hom K B) :
    F.arr (P.pair f g) = (F.arr f).pair (F.arr g) := by
  simp [Preadd.pair, arr_add, arr_comp, h.arr_inl, h.arr_inr, Arr.pair]

private theorem arr_copair (f : Hom A K) (g : Hom B K) :
    F.arr (P.copair f g) = (F.arr f).copair (F.arr g) := by
  simp [Preadd.copair, arr_add, arr_comp, h.arr_fst, h.arr_snd, Arr.copair]

private theorem cut_graph (f : Hom A B) :
    F.cut (s.map (P.pair (P.id A) f) ⊤) = (F.arr f).graph := by
  rw [← im_arr, h.arr_pair, arr_id, Arr.graph, src_arr]

end Strict

namespace ExactCopy
variable (h : F.ExactCopy)
include h

private theorem cut_inj (u v : Cut A) : F.cut u = F.cut v ↔ u = v := by
  simp [le_antisymm_iff, h.cut_le]

private theorem arr_eq (f g : Hom A B) :
    F.arr f = F.arr g ↔ s.map (f - g) ⊤ = ⊥ := by
  rw [F.arr_eq, ← F.cut_bot B, h.cut_inj]

private theorem arr_eq_of (G : Display s D) {f g : Hom A B} (e : F.arr f = F.arr g) :
    G.arr f = G.arr g := by rw [G.arr_eq, (h.arr_eq ..).mp e, cut_bot]

private def back (h : F.ExactCopy) (A) (U : C.Cut) : Cut A :=
  (h.cut_surj (show U ⊓ (F.obj A).full ≤ _ from inf_le_right)).choose

private theorem cut_back (A U) : F.cut (h.back A U) = U ⊓ (F.obj A).full :=
  (h.cut_surj inf_le_right).choose_spec

private theorem cut_back_of_le {U} (hu : U ≤ (F.obj A).full) : F.cut (h.back A U) = U := by
  rw [h.cut_back, inf_eq_left.mpr hu]

@[simp] private theorem back_cut (u : Cut A) : h.back A (F.cut u) = u := by
  rw [← h.cut_inj, h.cut_back_of_le (F.cut_full _)]

end ExactCopy

namespace Simulation

private def label (h : F.Simulation) (X : C.Ob) : O := (h.obj_bij.2 X).choose

@[simp] private theorem obj_label (h : F.Simulation) (X) : F.obj (h.label X) = X :=
  (h.obj_bij.2 X).choose_spec

@[simp] private theorem label_obj (h : F.Simulation) (A) : h.label (F.obj A) = A :=
  h.obj_bij.1 (h.obj_label _)

end Simulation
end Seed.Display

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderDisplayAPI

section P01BuilderTest

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
variable {C : Sheet} {f g a b : C.Arr} {U V : C.Cut} {X : C.Ob}

private structure Test (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop where
  mid : a.src = b.src
  src : a.tgt = f.src
  tgt : b.tgt = f.tgt
  full : U ≤ a.src.full
  eq (x) : x ∈ U → f (a x) = b x

private structure Cover (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop extends Test f U a b where
  surj : a.map U = f.src.full

private theorem Test.graph (h : Test f U a b) : (a.pair b).map U ≤ f.graph := by
  rw [map_le_iff]
  intro x hx
  rw [pair_apply h.mid, h.src, h.tgt, ← h.eq x hx]
  exact mem_graph_apply ..

private theorem Test.ker (h : Test f U a b) : U ⊓ a.ker ≤ b.ker := by
  intro x hx
  rw [mem_ker, ← h.mid, ← h.eq x hx.1, (mem_ker.mp hx.2).2, map_zero]
  exact ⟨h.full hx.1,rfl⟩

namespace Cover
variable (h : Cover f U a b)
include h

private theorem lift {y} (hy : y ∈ f.src.full) : ∃ x ∈ U, a x = y := by
  rw [← h.surj] at hy; exact hy

private theorem ext (p : f.Par g) (e : ∀ x ∈ U, g (a x) = b x) : f = g := by
  refine Arr.ext_mem p ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.lift hy
  exact (h.eq x hx).trans (e x hx).symm

private theorem unique (t : Test g U a b) : f = g :=
  h.ext ⟨h.src.symm.trans t.src,h.tgt.symm.trans t.tgt⟩ t.eq

private theorem map (hv : V ≤ f.src.full) : f.map V = b.map (U ⊓ a.comap V) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := h.lift (hv hy)
    exact ⟨x, ⟨hx,h.full hx,hy⟩, (h.eq x hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨a x,hx.2.2,h.eq x hx.1⟩

private theorem comap (V) : f.comap V = a.map (U ⊓ b.comap V) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h.lift hy.1
    refine ⟨x, ⟨hx,?_⟩, rfl⟩
    change x ∈ b.comap V
    rw [mem_comap, ← h.mid, ← h.eq x hx]
    exact ⟨h.full hx,hy.2⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_comap, ← h.src, h.eq x hx.1]
    exact ⟨a.apply_mem x,hx.2.2⟩

omit h
private theorem graph (f : C.Arr) : Cover f f.graph (f.src.fst f.tgt) (f.src.snd f.tgt) where
  mid := rfl
  src := rfl
  tgt := rfl
  full := f.graph_le_full
  eq _ hx := (mem_graph.mp hx).2
  surj := f.isGraph.total

end Cover

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderTest

section P01BuilderWires

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet

private structure Wires (C : Sheet) where
  Has : C.Arr → Prop
  id (X : C.Ob) : Has X.id
  zero (X Y : C.Ob) : Has (X.zero Y)
  neg {f} : Has f → Has (-f)
  add {f g : C.Arr} : f.Par g → Has f → Has g → Has (f + g)
  comp {g f : C.Arr} : f.tgt = g.src → Has g → Has f → Has ((Sheet.Arr.comp g f))
  inl (X Y : C.Ob) : Has (X.inl Y)
  inr (X Y : C.Ob) : Has (X.inr Y)
  fst (X Y : C.Ob) : Has (X.fst Y)
  snd (X Y : C.Ob) : Has (X.snd Y)

namespace Wires
variable {C D : Sheet} (w : Wires C)

private structure Laws (ob : C.Ob → D.Ob) (arr : C.Arr → D.Arr)
    (cut : C.Ob → C.Cut → D.Cut) : Prop where
  arr_on {f} : w.Has f → (Sheet.Arr.On (arr f) (ob f.src) (ob f.tgt))
  arr_id (X : C.Ob) : arr X.id = (ob X).id
  arr_add {f g : C.Arr} : f.Par g → w.Has f → w.Has g → arr (f + g) = arr f + arr g
  arr_comp {g f : C.Arr} :
    f.tgt = g.src → w.Has g → w.Has f → arr ((Sheet.Arr.comp g f)) = (Sheet.Arr.comp (arr g) (arr f))
  cut_bot (X) : cut X ⊥ = ⊥
  cut_full (X) : cut X X.full = (ob X).full
  cut_inf {X : C.Ob} {U V} :
    U ≤ X.full → V ≤ X.full → cut X (U ⊓ V) = cut X U ⊓ cut X V
  cut_map {f U} : w.Has f → U ≤ f.src.full →
    cut f.tgt (f.map U) = (arr f).map (cut f.src U)
  cut_comap {f U} : w.Has f → U ≤ f.tgt.full →
    cut f.src (f.comap U) = (arr f).comap (cut f.tgt U)

private structure Action (D : Sheet) where
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  cut : C.Ob → C.Cut → D.Cut
  laws : w.Laws ob arr cut

private structure Action.Extends {w} (a : Action w D) (F : C.Map D) [F.PP] : Prop where
  ob (X) : F.ob X = a.ob X
  arr {f} : w.Has f → F.arr f = a.arr f
  cut {X : C.Ob} {U} : U ≤ X.full → F.cut U = a.cut X U

end Wires

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderWires

section P01BuilderWireTests

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

private theorem comp_any (wg : w.Has g) (wf : w.Has f) : w.Has ((Sheet.Arr.comp g f)) := by
  by_cases e : g.src = f.tgt
  · exact w.comp e.symm wg wf
  · rw [comp_of_ne e]; exact w.zero ..

private theorem pair (mid : a.src = b.src) (wa : w.Has a) (wb : w.Has b) : w.Has (a.pair b) :=
  w.add ⟨mid,rfl⟩ (w.comp_any (w.inl ..) wa) (w.comp_any (w.inr ..) wb)

end Wires

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderWireTests

section P01BuilderDisplayWires

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet
namespace Seed.Display
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {A B K : O} {a b : C.Arr}

private def Wire (a : C.Arr) : Prop :=
  ∃ (A B : O) (f : Hom A B), F.arr f = a

private theorem wire (f : Hom A B) : F.Wire (F.arr f) := ⟨_,_,_,rfl⟩

namespace Simulation
variable {F} (h : F.Simulation)
include h

private theorem lift_wire (on : (Sheet.Arr.On a (F.obj A) (F.obj B))) (wa : F.Wire a) :
    ∃ f : Hom A B, F.arr f = a := by
  obtain ⟨A',B',f,rfl⟩ := wa
  obtain rfl : A' = A := h.obj_bij.1 (by simpa using on.src)
  obtain rfl : B' = B := h.obj_bij.1 (by simpa using on.tgt)
  exact ⟨f,rfl⟩

private theorem wire_par (p : a.Par b) (wa : F.Wire a) (wb : F.Wire b) :
    ∃ (A B : O) (f g : Hom A B), F.arr f = a ∧ F.arr g = b := by
  obtain ⟨A,B,f,rfl⟩ := wa
  obtain ⟨g,rfl⟩ := h.lift_wire
    (show (Sheet.Arr.On b (F.obj A) (F.obj B)) by simpa using p.symm) wb
  exact ⟨_,_,f,g,rfl,rfl⟩

private theorem wire_mid (m : a.tgt = b.src) (wb : F.Wire b) (wa : F.Wire a) :
    ∃ (A B K : O) (f : Hom A B) (g : Hom B K), F.arr f = a ∧ F.arr g = b := by
  obtain ⟨A,B,f,rfl⟩ := wa
  obtain ⟨B',K,g,rfl⟩ := wb
  obtain rfl : B = B' := h.obj_bij.1 (by simpa using m)
  exact ⟨_,_,_,f,g,rfl,rfl⟩

private def wires (h : F.Simulation) : Wires C where
  Has := F.Wire
  id X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    exact ⟨_,_,_,F.arr_id A⟩
  zero X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,F.arr_zero A B⟩
  neg := by
    rintro _ ⟨A,B,f,rfl⟩
    exact ⟨_,_,_,F.arr_neg f⟩
  add p wa wb := by
    obtain ⟨A,B,f,g,rfl,rfl⟩ := h.wire_par p wa wb
    exact ⟨_,_,_,F.arr_add f g⟩
  comp m wb wa := by
    obtain ⟨A,B,K,f,g,rfl,rfl⟩ := h.wire_mid m wb wa
    exact ⟨_,_,_,F.arr_comp g f⟩
  inl X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_inl A B⟩
  inr X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_inr A B⟩
  fst X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_fst A B⟩
  snd X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_snd A B⟩

variable (G : Display s D)

open Classical in

private def push (_h : F.Simulation) (G : Display s D) (a : C.Arr) : D.Arr :=
  if w : F.Wire a then G.arr w.choose_spec.choose_spec.choose
  else (0 : D.Ob).id

private theorem push_arr (f : Hom A B) : h.push G (F.arr f) = G.arr f := by
  have aux (A' B') (g : Hom A' B') (e : F.arr g = F.arr f) : G.arr g = G.arr f := by
    obtain rfl : A' = A := h.obj_bij.1 (by simpa using congrArg Arr.src e)
    obtain rfl : B' = B := h.obj_bij.1 (by simpa using congrArg Arr.tgt e)
    exact h.arr_eq_of G e
  rw [push, dite_eq_left (F.wire f)]
  exact aux _ _ _ (F.wire f).choose_spec.choose_spec.choose_spec

private def carry (h : F.Simulation) (G : Display s D) (X : C.Ob) (U : C.Cut) : D.Cut :=
  G.cut (h.back (h.label X) U)

private theorem carry_cut (u : Cut A) : h.carry G (F.obj A) (F.cut u) = G.cut u := by
  rw [carry, label_obj, ExactCopy.back_cut]

private theorem laws : h.wires.Laws (fun X => G.obj (h.label X)) (h.push G) (h.carry G) where
  arr_on := by
    rintro _ ⟨A,B,f,rfl⟩
    simp [push_arr]
  arr_id X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.arr_id, push_arr, G.arr_id, label_obj]
  arr_add p wa wb := by
    obtain ⟨A,B,f,g,rfl,rfl⟩ := h.wire_par p wa wb
    rw [← F.arr_add, push_arr, push_arr, push_arr, G.arr_add]
  arr_comp m wb wa := by
    obtain ⟨A,B,K,f,g,rfl,rfl⟩ := h.wire_mid m wb wa
    rw [← F.arr_comp, push_arr, push_arr, push_arr, G.arr_comp]
  cut_bot X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.cut_bot A, carry_cut, G.cut_bot]
  cut_full X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.cut_top, carry_cut, G.cut_top, label_obj]
  cut_inf {X _ _} hu hv := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    obtain ⟨v,rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, carry_cut, carry_cut, carry_cut, G.cut_inf]
  cut_map := by
    rintro _ _ ⟨A,B,f,rfl⟩ hu
    rw [src_arr] at hu
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [src_arr, tgt_arr, ← F.cut_map, carry_cut, carry_cut, push_arr, G.cut_map]
  cut_comap := by
    rintro _ _ ⟨A,B,f,rfl⟩ hu
    rw [tgt_arr] at hu
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [src_arr, tgt_arr, ← F.cut_comap, carry_cut, carry_cut, push_arr, G.cut_comap]

end Simulation
end Seed.Display

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderDisplayWires

section P01BuilderBarr

namespace Conjectures.Bsd.SeedC03.Builder

open Filter

universe u v w
namespace Seed

variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

private structure Probe (s : Seed P Cut) where
  X : O
  c : Cut X

variable (s : Seed P Cut)

private structure Edge (j k : s.Probe) where
  p : Hom k.X j.X
  hit : s.map p k.c = j.c

inductive Path : s.Probe → Type (max u v w)
  | root (j) : Path j
  | step {j k} (p : Path j) (e : s.Edge j k) : Path k

private structure Node where
  j : s.Probe
  p : s.Path j

namespace Node

variable {s}

private abbrev child (a : s.Node) {k} (e : s.Edge a.j k) : s.Node := ⟨_, a.p.step e⟩

private def Next (a b : s.Node) : Prop :=
  ∃ k, ∃ e : s.Edge a.j k, b = a.child e

private instance : Preorder s.Node where
  le := Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

private theorem le_child (a : s.Node) {k} (e : s.Edge a.j k) : a ≤ a.child e :=
  Relation.ReflTransGen.single ⟨_, e, rfl⟩

private theorem induction {a : s.Node} {P : s.Node → Prop}
    (ha : P a)
    (step : ∀ b ≥ a, P b → ∀ k (e : s.Edge b.j k), P (b.child e)) :
    ∀ b ≥ a, P b := by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl => exact ha
  | tail h g ih =>
    obtain ⟨k,e,rfl⟩ := g
    exact step _ h ih k e

end Node

private def denseFilter : Filter s.Node where
  sets := {u | ∀ a, ∃ b ≥ a, ∀ c ≥ b, c ∈ u}
  univ_sets _ := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h h' a :=
    let ⟨b,hb,j⟩ := h a
    ⟨b, hb, fun c hc => h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b,hb,j⟩ := h a
    let ⟨d,hd,j'⟩ := h' b
    ⟨d, hb.trans hd, fun c hc => ⟨j c (hd.trans hc), j' c hc⟩⟩

private theorem eventually_denseFilter {p : s.Node → Prop} :
    (∀ᶠ a in s.denseFilter, p a) ↔ ∀ a, ∃ b ≥ a, ∀ c ≥ b, p c := Iff.rfl

private abbrev DataAt (X : O) (a : s.Node) := Hom a.j.X X

private def Compat {X : O} (x : ∀ a, s.DataAt X a) (a : s.Node) : Prop :=
  ∀ (k) (e : s.Edge a.j k), x (a.child e) = P.comp (x a) e.p

private abbrev restrictData {X : O} {a : s.Node} (v : s.DataAt X a)
    {k} (e : s.Edge a.j k) : s.DataAt X (a.child e) := P.comp v e.p

private theorem section_rec (D : s.Node → Type v)
    (base : ∀ j, D ⟨_, .root j⟩)
    (step : ∀ (a : s.Node) (k) (e : s.Edge a.j k), D a → D (a.child e)) :
    ∃ x : ∀ a, D a,
      (∀ j, x ⟨_, .root j⟩ = base j) ∧
      ∀ a k (e : s.Edge a.j k), x (a.child e) = step a k e (x a) :=
  ⟨fun a => Path.rec (motive := fun j p => D ⟨j,p⟩) base
    (fun p e => step ⟨_,p⟩ _ e) a.p, fun _ => rfl, fun _ _ _ => rfl⟩

private theorem patch {X : O} (Q : ∀ a, s.DataAt X a → Prop)
    (exists_loc : ∀ a, ∃ b ≥ a, ∃ v, Q b v)
    (persists : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e)) :
    ∃ x : ∀ a, s.DataAt X a, ∀ᶠ a in s.denseFilter, Q a (x a) ∧ s.Compat x a := by
  classical
  let fixAt (a) (v) :=
    if Q a v then v else if h : ∃ v, Q a v then h.choose else v
  have spec a v (h : ∃ v, Q a v) : Q a (fixAt a v) := by
    dsimp only [fixAt]
    rw [dite_eq_left h]; split
    · assumption
    · exact h.choose_spec
  obtain ⟨x,xroot,xstep⟩ := s.section_rec (s.DataAt X) (fun _ => fixAt _ 0)
    (fun _ _ e v => fixAt _ (s.restrictData v e))
  have xp a (h : ∃ v, Q a v) : Q a (x a) := by
    rcases a with ⟨j,p⟩
    cases p with
    | root => rw [xroot]; exact spec _ _ h
    | step p e =>
      change Q _ (x ((Node.mk _ p).child e))
      rw [xstep]; exact spec _ _ h
  refine ⟨x, s.eventually_denseFilter.mpr fun a => ?_⟩
  obtain ⟨a',haa,H⟩ := s.eventually_denseFilter.mp persists a
  obtain ⟨b,hb,v,hv⟩ := exists_loc a'
  have pk : ∀ c ≥ b, Q c (x c) := by
    refine Node.induction (xp b ⟨v,hv⟩) fun c hc ih k e => ?_
    exact xp _ ⟨_, H _ (hb.trans hc) _ ih k e⟩
  refine ⟨b, haa.trans hb, fun c hc => ⟨pk c hc, fun k e => ?_⟩⟩
  rw [xstep]
  dsimp only [fixAt]
  rw [ite_eq_left (H c (hb.trans hc) _ (pk c hc) k e)]

variable {A B : O}

private def sec (A) : AddSubgroup ((a : s.Node) → s.DataAt A a) := by
  refine { carrier := {x | ∀ᶠ a in s.denseFilter, s.Compat x a},
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact fun {x y} hx hy => (show (∀ᶠ a in s.denseFilter, s.Compat (x+y) a) from
      ((show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).and hy).mono (by
        rintro a ⟨hx,hy⟩ k e
        rw [Pi.add_apply, Pi.add_apply, hx, hy, P.distributeAfter]))
  · exact by
      simp only [Set.mem_ofPred_eq]
      exact Eventually.of_forall (fun _ _ _ => (P.zero_comp _ _).symm)
  · exact fun {x} hx => (show (∀ᶠ a in s.denseFilter, s.Compat (-x) a) from
      (show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).mono (by
        intro a hx k e
        rw [Pi.neg_apply, Pi.neg_apply, hx, P.neg_comp]))

private theorem ever (x : s.sec A) : ∀ᶠ a in s.denseFilter, s.Compat x.1 a := x.2

private def secAct (f : Hom A B) : s.sec A →+ s.sec B :=
  AddMonoidHom.mk'
    (fun x => ⟨fun a => P.comp f (x.1 a), (show (∀ᶠ a in s.denseFilter, s.Compat _ a) from
      (s.ever x).mono (by intro a hx k e; dsimp; rw [hx, P.comp_assoc]))⟩)
    (fun _ _ => Subtype.ext (funext (fun _ => P.comp_add ..)))

private def secCut (u : Cut A) : AddSubgroup (s.sec A) := by
  refine { carrier := {x | ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u},
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at *
      exact (hx.and hy).mono (fun _ h => (s.map_add _ _ _).trans (sup_le h.1 h.2))
  · exact by simp
  · exact fun {x} hx => by
      simpa using hx

private theorem secCut_mem (u : Cut A) (x : s.sec A) : x ∈ s.secCut u ↔
    ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u := Iff.rfl

private theorem secCut_mono : Monotone (s.secCut (A := A)) := by
  intro _ _ h _ hx
  exact (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 hx).mono (fun _ hx => hx.trans h))

private theorem secCut_act (f : Hom A B) (u : Cut A) (x : s.sec A) (h : x ∈ s.secCut u) :
    s.secAct f x ∈ s.secCut (s.map f u) := by
  refine (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 h).mono (fun a ha => ?_))
  exact (s.map_comp f (x.1 a) _).le.trans (s.monotone_map f ha)

private def Stable (x : s.sec A) (a : s.Node) := ∀ b ≥ a, s.Compat x.1 b

private theorem stable_mem (x : s.sec A) (a : s.Node) (h : s.Stable x a) (u : Cut A)
    (hx : x ∈ s.secCut u) :
    s.map (x.1 a) a.j.c ≤ u := by
  have same : ∀ b ≥ a, s.map (x.1 b) b.j.c = s.map (x.1 a) a.j.c := by
    apply Node.induction
    · rfl
    intro b hba eq k e
    rw [h b hba k e, s.map_comp, e.hit, eq]
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp ((s.secCut_mem _ _).mp hx) a
  exact (same b hba).symm.le.trans (H b le_rfl)

private theorem mem_of_stable (x : s.sec A) (u : Cut A)
    (h : ∀ a, s.Stable x a → s.map (x.1 a) a.j.c ≤ u) :
    x ∈ s.secCut u := by
  apply (s.secCut_mem _ _).2
  apply s.eventually_denseFilter.mpr
  intro a
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp (s.ever x) a
  exact ⟨b,hba,fun c hcb => h c (fun d hdc => H d (hcb.trans hdc))⟩

private theorem generic (j : s.Probe) :
    ∃ x : s.sec j.X, x ∈ s.secCut j.c ∧ ∀ v, x ∈ s.secCut v → j.c ≤ v := by
  classical
  let D (a : s.Node) := {f : Hom a.j.X j.X // s.map f a.j.c ≤ j.c}
  let base (k : s.Probe) : {f : Hom k.X j.X // s.map f k.c ≤ j.c} :=
    if h : j = k then
      h ▸ (show {f : Hom j.X j.X // s.map f j.c ≤ j.c} from ⟨P.id _, by simp⟩)
    else ⟨0, by simp⟩
  obtain ⟨d,rt,st⟩ := s.section_rec D base (fun _ _ e f =>
    ⟨P.comp f.1 e.p, by rw [s.map_comp, e.hit]; exact f.2⟩)
  let x (a : s.Node) := (d a).1
  have hx (a) : s.Compat x a := fun k e => congrArg Subtype.val (st a k e)
  let x0 : s.sec j.X := ⟨x, show ∀ᶠ a in s.denseFilter, s.Compat x a from Eventually.of_forall hx⟩
  refine ⟨x0,(s.secCut_mem _ _).2 (Eventually.of_forall (fun a => (d a).2)),?_⟩
  intro v hv
  have h := s.stable_mem x0 ⟨j,.root j⟩ (fun _ _ => hx _) v hv
  change s.map ((d ⟨j,.root j⟩).1) j.c ≤ v at h
  rw [rt] at h
  simpa [base] using h

private theorem lifts (pb : s.WeakPB) (f : Hom A B) (u : Cut A) (y : s.sec B)
    (hy : y ∈ s.secCut (s.map f u)) :
    ∃ x ∈ s.secCut u, y - s.secAct f x ∈ s.secCut ⊥ := by
  let Q (a : s.Node) (v : s.DataAt A a) : Prop :=
    s.map v a.j.c ≤ u ∧ s.map (y.1 a - P.comp f v) a.j.c ≤ ⊥
  have loc (a : s.Node) : ∃ c ≥ a, ∃ v, Q c v := by
    obtain ⟨b,hba,hb⟩ := s.eventually_denseFilter.mp
      ((s.ever y).and ((s.secCut_mem _ _).1 hy)) a
    obtain ⟨compat,image⟩ := hb b le_rfl
    obtain ⟨D,p,q,w,hp,hq,hh⟩ := pb (y.1 b) f _ _ image
    let e : s.Edge b.j ⟨D,w⟩ := ⟨p,hp⟩
    refine ⟨_, hba.trans (b.le_child e), q, hq, ?_⟩
    rw [compat _ e]
    exact hh.le
  have persist : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e) := by
    refine (s.ever y).mono ?_
    rintro a hy v ⟨h1,h2⟩ k e
    unfold Q restrictData
    rw [s.map_comp, e.hit, hy _ e, ← P.comp_assoc, ← P.sub_comp, s.map_comp, e.hit]
    exact ⟨h1,h2⟩
  obtain ⟨x,hx⟩ := s.patch Q loc persist
  let x0 : s.sec A := ⟨x,hx.mono (fun _ h => h.2)⟩
  exact ⟨x0, (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.1)),
    (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.2))⟩

private abbrev point (A) := s.sec A ⧸ s.secCut ⊥
private abbrev proj (A) : s.sec A →+ s.point A := QuotientAddGroup.mk' _

private def pointAct (f : Hom A B) : s.point A →+ s.point B :=
  QuotientAddGroup.map _ _ (s.secAct f) (by
    intro x hx
    change s.secAct f x ∈ s.secCut ⊥
    simpa using s.secCut_act f ⊥ x hx)

private theorem pointAct_proj (f : Hom A B) (x : s.sec A) :
    s.pointAct f (s.proj A x) = s.proj B (s.secAct f x) := rfl

private def pointCut (u : Cut A) : AddSubgroup (s.point A) := (s.secCut u).map (s.proj A)

private theorem pointCut_proj (u : Cut A) (x : s.sec A) :
    s.proj A x ∈ s.pointCut u ↔ x ∈ s.secCut u := by
  constructor
  · rintro ⟨y,hy,h⟩
    have diff : y - x ∈ s.secCut ⊥ := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      exact (pOneSubtraction (s.proj A) y x).trans (sub_eq_zero.mpr h)
    simpa using (s.secCut u).sub_mem hy (s.secCut_mono bot_le diff)
  · exact fun h => ⟨x,h,rfl⟩

private theorem surj_proj (A) : Function.Surjective (s.proj A) := QuotientAddGroup.mk'_surjective _

private theorem pointCut_map (pb : s.WeakPB) (f : Hom A B) (u : Cut A) :
    s.pointCut (s.map f u) = (s.pointCut u).map (s.pointAct f) := by
  ext b
  obtain ⟨y,rfl⟩ := s.surj_proj B b
  constructor
  · rw [s.pointCut_proj]
    intro h
    obtain ⟨x,hx,hd⟩ := s.lifts pb f u y h
    refine ⟨s.proj A x,(s.pointCut_proj _ _).mpr hx,?_⟩
    rw [s.pointAct_proj]
    symm
    rw [← sub_eq_zero, ← pOneSubtraction]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hd
  · rintro ⟨a,ha,h⟩
    rw [← h]
    obtain ⟨x,rfl⟩ := s.surj_proj A a
    replace ha := (s.pointCut_proj _ _).mp ha
    rw [s.pointAct_proj, s.pointCut_proj]
    exact s.secCut_act f u x ha

private theorem pointCut_comap (f : Hom A B) (v : Cut B) :
    s.pointCut (s.comap f v) = (s.pointCut v).comap (s.pointAct f) := by
  ext b
  obtain ⟨x,rfl⟩ := s.surj_proj A b
  rw [s.pointCut_proj, AddSubgroup.mem_comap, s.pointAct_proj, s.pointCut_proj,
    s.secCut_mem, s.secCut_mem]
  apply eventually_congr
  exact Eventually.of_forall fun a =>
    ((s.gc f _ _).symm.trans (by rw [← s.map_comp]; rfl))

private def realize (pb : s.WeakPB) : Model s where
  El := s.point
  act := s.pointAct
  sub := s.pointCut
  act_id A := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.id_comp _)))
  act_comp f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.comp_apply, pointAct_proj, pointAct_proj, pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.comp_assoc _ _ _)))
  act_add f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.add_apply, pointAct_proj, pointAct_proj, pointAct_proj, ← pOneAddition]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.distributeAfter _ _ _)))
  sub_le {A} u v := by
    constructor
    · intro h
      obtain ⟨x,hx,det⟩ := s.generic ⟨A,u⟩
      exact det v ((s.pointCut_proj _ _).mp (h ((s.pointCut_proj _ _).mpr hx)))
    · intro h
      exact AddSubgroup.map_mono (s.secCut_mono h)
  sub_top A := by
    apply top_unique
    intro a _
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointCut_proj, secCut_mem]
    exact Eventually.of_forall (fun _ => le_top)
  sub_bot A := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    rw [AddSubgroup.mem_bot]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  sub_inf u v := by
    ext a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    simp only [AddSubgroup.mem_inf, pointCut_proj, secCut_mem, le_inf_iff, eventually_and]
  sub_map := s.pointCut_map pb
  sub_comap := s.pointCut_comap

private theorem WeakPB.exists_model {s : Seed P Cut} (pb : s.WeakPB) :
    ∃ m : Model.{u,v,w,max u v w} s, m.Intersection := by
  refine ⟨s.realize pb, ?_⟩
  intro A v S h
  change ∀ a : s.point A, (∀ u ∈ S, a ∈ s.pointCut u) → a ∈ s.pointCut v
  intro a
  obtain ⟨x,rfl⟩ := s.surj_proj _ a
  simp only [pointCut_proj]
  intro hx
  exact s.mem_of_stable _ _ (fun _ ha => h _ (fun u hu => s.stable_mem _ _ ha u (hx u hu)))

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderBarr

section P01BuilderModel

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Model

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  (m : s.Model)
variable {A B C : O}

@[simp] private theorem identityAction (point : O) :
    m.act (P.id point) = AddMonoidHom.id _ := m.act_id point

private def actHom (A B) : Hom A B →+ (m.El A →+ m.El B) :=
  AddMonoidHom.mk' m.act m.act_add

@[simp] private theorem act_zero (A B) : m.act (0 : Hom A B) = 0 :=
  (m.actHom A B).map_zero

private theorem act_neg (f : Hom A B) : m.act (-f) = -m.act f :=
  (m.actHom A B).map_neg f

private theorem act_act (f : Hom B C) (g : Hom A B) (x) :
    m.act f (m.act g x) = m.act (P.comp f g) x := by rw [act_comp]; rfl

private def pair (A B) : m.El A × m.El B ≃+ m.El (P.plus A B) where
  toFun z := m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2
  invFun z := (m.act (P.fst A B) z, m.act (P.snd A B) z)
  left_inv z := by simp [act_act]
  right_inv z := by
    dsimp only
    rw [act_act, act_act, ← AddMonoidHom.add_apply, ← m.act_add]
    simp [P.biprod]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, pOneAddition]
    exact add_add_add_comm ..

private theorem pair_apply (A B z) :
    m.pair A B z = m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2 := rfl

@[simp] private theorem fst_pair (A B z) : m.act (P.fst A B) (m.pair A B z) = z.1 :=
  congrArg Prod.fst ((m.pair A B).symm_apply_apply z)

@[simp] private theorem snd_pair (A B z) : m.act (P.snd A B) (m.pair A B z) = z.2 :=
  congrArg Prod.snd ((m.pair A B).symm_apply_apply z)

@[simp] private theorem pair_zero_right (A B x) :
    m.pair A B (x, 0) = m.act (P.inl A B) x := by simp [pair_apply]

@[simp] private theorem pair_zero_left (A B y) :
    m.pair A B (0, y) = m.act (P.inr A B) y := by simp [pair_apply]

private theorem subsingleton_el (h : (⊤ : Cut A) = ⊥) : Subsingleton (m.El A) := by
  have e (x : m.El A) : x = 0 := by
    have e : x ∈ m.sub ⊤ := by rw [sub_top]; trivial
    rwa [h, sub_bot] at e
  exact ⟨fun x y => (e x).trans (e y).symm⟩

end Seed.Model

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderModel

section P01BuilderRaw

namespace Conjectures.Bsd.SeedC03.Builder

private structure Raw (O : Type 1) (E : O → Type 1) [∀ A, AddCommGroup (E A)] where
  zero : O
  plus : O → O → O
  pair (A B) : E A × E B ≃+ E (plus A B)
  wire (A B) : AddSubgroup (E A →+ E B)
  good {A} : AddSubgroup (E A) → Prop

  zero_subsingleton : Subsingleton (E zero)
  wire_id (A) : AddMonoidHom.id _ ∈ wire A A
  wire_comp {A B C} {f : E B →+ E C} {g : E A →+ E B}
      (hf : f ∈ wire B C) (hg : g ∈ wire A B) :
    f.comp g ∈ wire A C
  wire_inl (A B) :
    (pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) ∈ wire A (plus A B)
  wire_inr (A B) :
    (pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) ∈ wire B (plus A B)
  wire_fst (A B) :
    (AddMonoidHom.fst _ _).comp (pair A B).symm.toAddMonoidHom ∈ wire (plus A B) A
  wire_snd (A B) :
    (AddMonoidHom.snd _ _).comp (pair A B).symm.toAddMonoidHom ∈ wire (plus A B) B

  good_top (A) : good (⊤ : AddSubgroup (E A))
  good_bot (A) : good (⊥ : AddSubgroup (E A))
  good_inf {A} {U V : AddSubgroup (E A)} (hu : good U) (hv : good V) :
    good (U ⊓ V)
  good_map {A B} {f : E A →+ E B} {U : AddSubgroup (E A)}
      (hf : f ∈ wire A B) (hu : good U) : good (U.map f)
  good_comap {A B} {f : E A →+ E B} {V : AddSubgroup (E B)}
      (hf : f ∈ wire A B) (hv : good V) : good (V.comap f)

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderRaw

section P01BuilderRawBasic

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

private def inl (A B) : E A →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _)

private def inr (A B) : E B →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _)

private def fst (A B) : E (r.plus A B) →+ E A :=
  (AddMonoidHom.fst _ _).comp (r.pair A B).symm.toAddMonoidHom

private def snd (A B) : E (r.plus A B) →+ E B :=
  (AddMonoidHom.snd _ _).comp (r.pair A B).symm.toAddMonoidHom

private def both (f : E C →+ E A) (g : E C →+ E B) : E C →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (f.prod g)

private theorem inl_apply (A B) (x) : r.inl A B x = r.pair A B (x, 0) := rfl
private theorem inr_apply (A B) (y) : r.inr A B y = r.pair A B (0, y) := rfl
private theorem both_apply (f : E C →+ E A) (g : E C →+ E B) (z) :
    r.both f g z = r.pair A B (f z, g z) := rfl

@[simp] private theorem fst_pair (A B) (z) : r.fst A B (r.pair A B z) = z.1 :=
  congrArg Prod.fst ((r.pair A B).symm_apply_apply z)

@[simp] private theorem snd_pair (A B) (z) : r.snd A B (r.pair A B z) = z.2 :=
  congrArg Prod.snd ((r.pair A B).symm_apply_apply z)

@[simp] private theorem pair_fst_snd (A B) (x) :
    r.pair A B (r.fst A B x, r.snd A B x) = x :=
  (r.pair A B).apply_symm_apply x

private theorem inl_add_inr (A B) (x y) :
    r.inl A B x + r.inr A B y = r.pair A B (x, y) := by
  rw [inl_apply, inr_apply, ← map_add]
  simp

private theorem inl_wire (A B) : r.inl A B ∈ r.wire _ _ := r.wire_inl A B
private theorem inr_wire (A B) : r.inr A B ∈ r.wire _ _ := r.wire_inr A B
private theorem fst_wire (A B) : r.fst A B ∈ r.wire _ _ := r.wire_fst A B
private theorem snd_wire (A B) : r.snd A B ∈ r.wire _ _ := r.wire_snd A B

private theorem both_wire {f : E C →+ E A} {g : E C →+ E B}
    (hf : f ∈ r.wire C A) (hg : g ∈ r.wire C B) :
    r.both f g ∈ r.wire _ _ := by
  have h : r.both f g = (r.inl A B).comp f + (r.inr A B).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [h]
  exact (r.wire _ _).add_mem (r.wire_comp (r.inl_wire ..) hf) (r.wire_comp (r.inr_wire ..) hg)

private def PP (p : E A → Prop) : Prop := ∃ U, r.good U ∧ ∀ x, p x ↔ x ∈ U

private theorem pp_iff (U : AddSubgroup (E A)) : r.PP (· ∈ U) ↔ r.good U := by
  refine ⟨?_, fun h => ⟨U,h,fun _ => .rfl⟩⟩
  rintro ⟨V,hv,e⟩
  exact (show U = V from SetLike.ext e) ▸ hv

private theorem pp_mem {U : AddSubgroup (E B)} (h : r.good U)
    {f} (hf : f ∈ r.wire A B) : r.PP (fun x => f x ∈ U) :=
  ⟨_, r.good_comap hf h, fun _ => .rfl⟩

variable {r}

private theorem PP.congr {p q : E A → Prop} (hp : r.PP p) (e : ∀ x, p x ↔ q x) : r.PP q :=
  (show p = q from funext fun x => propext (e x)) ▸ hp

private theorem PP.and {p q : E A → Prop} (hp : r.PP p) (hq : r.PP q) :
    r.PP (fun x => p x ∧ q x) := by
  obtain ⟨U,hu,ep⟩ := hp
  obtain ⟨V,hv,eq⟩ := hq
  exact ⟨_, r.good_inf hu hv, fun x => and_congr (ep x) (eq x)⟩

variable (r)

private theorem pp_ex (p : E A → E B → Prop)
    (h : r.PP (fun z => p (r.fst A B z) (r.snd A B z))) :
    r.PP (fun x => ∃ y, p x y) := by
  obtain ⟨U,hu,e⟩ := h
  refine ⟨_, r.good_map (r.fst_wire A B) hu, fun x => ?_⟩
  constructor
  · rintro ⟨y,hxy⟩
    exact ⟨r.pair A B (x, y), (e _).mp (by simpa), by simp⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_, (e z).mpr hz⟩

private theorem good_sup {U V : AddSubgroup (E A)} (hu : r.good U) (hv : r.good V) :
    r.good (U ⊔ V) := by
  rw [← pp_iff]
  refine (r.pp_ex (fun x y => y ∈ U ∧ x - y ∈ V)
    ((r.pp_mem hu (r.snd_wire ..)).and
      (r.pp_mem hv ((r.wire _ _).sub_mem (r.fst_wire ..) (r.snd_wire ..))))).congr ?_
  intro x
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,hy,hv⟩
    exact ⟨y,hy,_,hv,add_sub_cancel y x⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,by simpa⟩

private def graph (f : E A →+ E B) : AddSubgroup (E (r.plus A B)) :=
  (⊥ : AddSubgroup (E B)).comap (f.comp (r.fst A B) - r.snd A B)

private theorem mem_graph (f : E A →+ E B) (z) :
    z ∈ r.graph f ↔ f (r.fst A B z) = r.snd A B z := sub_eq_zero

@[simp] private theorem pair_mem_graph (f : E A →+ E B) (x y) :
    r.pair A B (x, y) ∈ r.graph f ↔ f x = y := by simp [mem_graph]

private theorem graph_eq_map (f : E A →+ E B) :
    r.graph f = (⊤ : AddSubgroup (E A)).map (r.both (AddMonoidHom.id _) f) := by
  ext z
  constructor
  · intro hz
    refine ⟨r.fst A B z, trivial, ?_⟩
    simp [both_apply, (r.mem_graph f z).mp hz]
  · rintro ⟨x,_,rfl⟩
    simp [both_apply]

private def Admits (f : E A →+ E B) : Prop := r.good (r.graph f)

private theorem admits_wire {f} (hf : f ∈ r.wire A B) : r.Admits f :=
  r.good_comap ((r.wire _ _).sub_mem (r.wire_comp hf (r.fst_wire A B)) (r.snd_wire A B))
    (r.good_bot _)

private theorem admits_id (A) : r.Admits (AddMonoidHom.id (E A)) := r.admits_wire (r.wire_id A)

private theorem admits_zero (A B) : r.Admits (0 : E A →+ E B) :=
  r.admits_wire (r.wire A B).zero_mem

variable {r}
namespace Admits
variable {f : E A →+ E B}

private theorem pp (hf : r.Admits f) {p q}
    (hp : p ∈ r.wire C A) (hq : q ∈ r.wire C B) :
    r.PP (fun x => f (p x) = q x) :=
  (r.pp_mem hf (r.both_wire hp hq)).congr fun _ => r.pair_mem_graph ..

private theorem map (hf : r.Admits f) {U} (hu : r.good U) : r.good (U.map f) :=
  (r.pp_iff _).mp <|
    r.pp_ex (fun y x => x ∈ U ∧ f x = y)
      ((r.pp_mem hu (r.snd_wire ..)).and (hf.pp (r.snd_wire ..) (r.fst_wire ..)))

private theorem comap (hf : r.Admits f) {V} (hv : r.good V) : r.good (V.comap f) := by
  rw [← pp_iff]
  refine (r.pp_ex (fun x y => f x = y ∧ y ∈ V)
    ((hf.pp (r.fst_wire ..) (r.snd_wire ..)).and (r.pp_mem hv (r.snd_wire ..)))).congr ?_
  intro x
  simp

private theorem neg (hf : r.Admits f) : r.Admits (-f) := by
  rw [Admits, ← pp_iff]
  refine (hf.pp (r.fst_wire ..) ((r.wire _ _).neg_mem (r.snd_wire ..))).congr ?_
  intro z
  rw [mem_graph]
  exact neg_eq_iff_eq_neg.symm

private theorem add (hf : r.Admits f) {g : E A →+ E B} (hg : r.Admits g) :
    r.Admits (f + g) := by
  rw [Admits, ← pp_iff]
  refine (r.pp_ex (fun z y =>
    f (r.fst A B z) = y ∧ g (r.fst A B z) = r.snd A B z - y) ?_).congr ?_
  · have hp := r.wire_comp (r.fst_wire A B) (r.fst_wire _ B)
    have hq := r.wire_comp (r.snd_wire A B) (r.fst_wire _ B)
    exact (hf.pp hp (r.snd_wire ..)).and
      (hg.pp hp ((r.wire _ _).sub_mem hq (r.snd_wire ..)))
  · intro z
    simp [mem_graph, eq_sub_iff_add_eq, add_comm]

private theorem comp (hf : r.Admits f) {g : E C →+ E A} (hg : r.Admits g) :
    r.Admits (f.comp g) := by
  rw [Admits, ← pp_iff]
  refine (r.pp_ex (fun z y =>
    g (r.fst C B z) = y ∧ f y = r.snd C B z) ?_).congr ?_
  · exact (hg.pp (r.wire_comp (r.fst_wire ..) (r.fst_wire ..)) (r.snd_wire ..)).and
      (hf.pp (r.snd_wire ..) (r.wire_comp (r.snd_wire ..) (r.fst_wire ..)))
  · intro z
    simp [mem_graph]

end Admits
end Raw

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderRawBasic

section P01BuilderRawSheet

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

private abbrev Amb (_r : Raw O E) := ∀ A, E A

open Classical in
private def inj (A) : E A →+ r.Amb := AddMonoidHom.single E A

private def atObj (A) : r.Amb →+ E A := Pi.evalAddMonoidHom E A

private def pr (A : O) : r.Amb →+ r.Amb := (r.inj A).comp (r.atObj A)

private def embed (U : AddSubgroup (E A)) : AddSubgroup r.Amb := U.map (r.inj A)

private def down (A) (U : AddSubgroup r.Amb) : AddSubgroup (E A) := U.map (r.atObj A)

private def fiber (A : O) : AddSubgroup r.Amb := r.embed (⊤ : AddSubgroup (E A))

private theorem pr_apply (A x) : r.pr A x = r.inj A (r.atObj A x) := rfl

private theorem amb_ext {x y : r.Amb} (h : ∀ A, r.atObj A x = r.atObj A y) : x = y := funext h

open Classical in
@[simp] private theorem atObj_inj (A x) : r.atObj A (r.inj A x) = x := Pi.single_eq_same A x

open Classical in
private theorem atObj_inj_ne (h : A ≠ B) (x) : r.atObj A (r.inj B x) = 0 :=
  Pi.single_eq_of_ne h x

private theorem inj_injective (A) : Function.Injective (r.inj A) :=
  Function.LeftInverse.injective (r.atObj_inj A)

@[simp] private theorem inj_mem_embed (U : AddSubgroup (E A)) (x) :
    r.inj A x ∈ r.embed U ↔ x ∈ U := by
  simp [embed, AddSubgroup.mem_map, (r.inj_injective A).eq_iff]

private theorem inj_mem (A x) : r.inj A x ∈ r.fiber A := ⟨x, trivial, rfl⟩

private theorem pr_self (A) {x} (hx : x ∈ r.fiber A) : r.pr A x = x := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj]

private theorem pr_ne (e : A ≠ B) {x} (hx : x ∈ r.fiber B) : r.pr A x = 0 := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj_ne _ e, map_zero]

@[simp] private theorem down_embed (U : AddSubgroup (E A)) : r.down A (r.embed U) = U := by
  have e : (r.atObj A).comp (r.inj A) = AddMonoidHom.id _ := by ext; simp
  simp [down, embed, AddSubgroup.map_map, e]

private theorem down_embed_ne (e : A ≠ B) (U : AddSubgroup (E B)) :
    r.down A (r.embed U) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
  exact r.atObj_inj_ne e x

private theorem fiber_zero : r.fiber r.zero = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨x,_,rfl⟩
  rw [r.zero_subsingleton.allEq x 0, map_zero]
  rfl

private structure Adm (U : AddSubgroup r.Amb) : Prop where
  closed : ∀ A, ∀ x ∈ U, r.pr A x ∈ U
  down_good : ∀ A, r.good (r.down A U)
  small : ∃ s : Finset O, ∀ x ∈ U, ∀ A ∉ s, r.atObj A x = 0

private theorem adm_embed {U : AddSubgroup (E A)} (h : r.good U) : r.Adm (r.embed U) where
  closed B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [pr_apply]
    by_cases e : B = A
    · subst B
      simpa
    · rw [atObj_inj_ne _ e, map_zero]
      exact AddSubgroup.zero_mem _
  down_good B := by
    by_cases e : B = A
    · subst B
      simpa
    · rw [down_embed_ne _ e]
      exact r.good_bot B
  small := by
    refine ⟨{A},?_⟩
    rintro _ ⟨x,_,rfl⟩ B e
    exact r.atObj_inj_ne (by simpa using e) x

private theorem adm_bot : r.Adm ⊥ := by
  simpa [embed] using r.adm_embed (r.good_bot r.zero)

namespace Adm
variable {r} {U V : AddSubgroup r.Amb}

private theorem mem_down (h : r.Adm U) (A x) : x ∈ r.down A U ↔ r.inj A x ∈ U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h.closed A x hx
  · intro hx
    exact ⟨_, hx, r.atObj_inj A x⟩

private theorem finite (h : r.Adm U) :
    ∃ s : Finset O, ∀ x ∈ U, ∑ A ∈ s, r.pr A x = x := by
  obtain ⟨s,hs⟩ := h.small
  refine ⟨s, fun x hx => r.amb_ext fun A => ?_⟩
  rw [map_sum, Finset.sum_eq_single A]
  · simp [pr_apply]
  · exact fun _ _ e => r.atObj_inj_ne (Ne.symm e) _
  · intro ha
    exact (r.atObj_inj A _).trans (hs x hx A ha)

private theorem down_inf (hu : r.Adm U) (hv : r.Adm V) (A) :
    r.down A (U ⊓ V) = r.down A U ⊓ r.down A V := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨⟨y,h.1,rfl⟩, ⟨y,h.2,rfl⟩⟩
  · rintro ⟨u,v⟩
    exact ⟨r.inj A x, ⟨(hu.mem_down ..).mp u, (hv.mem_down ..).mp v⟩, r.atObj_inj A x⟩

private theorem inf (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊓ V) where
  closed A x hx := ⟨hu.closed A x hx.1, hv.closed A x hx.2⟩
  down_good A := by
    rw [hu.down_inf hv]
    exact r.good_inf (hu.down_good A) (hv.down_good A)
  small := by
    obtain ⟨s,hs⟩ := hu.small
    exact ⟨s, fun x hx => hs x hx.1⟩

private theorem sup (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊔ V) where
  closed A x hx := by
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr
      ⟨_, hu.closed A y hy, _, hv.closed A z hz, (map_add ..).symm⟩
  down_good A := by
    rw [down, AddSubgroup.map_sup]
    exact r.good_sup (hu.down_good A) (hv.down_good A)
  small := by
    classical
    obtain ⟨s,hs⟩ := hu.small
    obtain ⟨t,ht⟩ := hv.small
    refine ⟨s ∪ t, fun x hx A ha => ?_⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [Finset.mem_union, not_or] at ha
    rw [map_add, hs y hy A ha.1, ht z hz A ha.2, add_zero]

end Adm

private def block (f : E A →+ E B) : r.Amb →+ r.Amb :=
  (r.inj B).comp (f.comp (r.atObj A))

private theorem block_apply (f : E A →+ E B) (x) :
    r.block f x = r.inj B (f (r.atObj A x)) := rfl

private theorem block_id (A) : r.block (AddMonoidHom.id (E A)) = r.pr A := rfl

private theorem block_zero (A B) : r.block (0 : E A →+ E B) = 0 := by
  apply AddMonoidHom.ext; simp [block_apply]

private theorem block_add (f g : E A →+ E B) : r.block (f + g) = r.block f + r.block g := by
  apply AddMonoidHom.ext; simp [block_apply]

private theorem block_neg (f : E A →+ E B) : r.block (-f) = -r.block f := by
  apply AddMonoidHom.ext; simp [block_apply]

private theorem block_comp (f : E B →+ E C) (g : E A →+ E B) :
    r.block (f.comp g) = (r.block f).comp (r.block g) := by
  apply AddMonoidHom.ext; simp [block_apply]

private def entry (A B) (g : r.Amb →+ r.Amb) : E A →+ E B :=
  (r.atObj B).comp (g.comp (r.inj A))

private theorem block_entry (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B) :
    r.block (r.entry A B g) = g := by
  apply AddMonoidHom.ext
  intro x
  exact (r.pr_self B (ht (r.pr A x))).trans (hs x)

private theorem map_block (U) (f : E A →+ E B) :
    AddSubgroup.map (r.block f) U = r.embed ((r.down A U).map f) := by
  rw [embed, down, AddSubgroup.map_map _ f, AddSubgroup.map_map]
  rfl

private theorem comap_block {V} (hv : r.Adm V) (f : E A →+ E B) :
    r.fiber A ⊓ V.comap (r.block f) = r.embed ((r.down B V).comap f) := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨r.atObj A x, (hv.mem_down ..).mpr hy, r.pr_self A hx⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨r.inj_mem A x, ?_⟩
    change r.block f (r.inj A x) ∈ V
    rw [block_apply, atObj_inj]
    exact (hv.mem_down ..).mp hx

private theorem block_pair (A B) (x y) :
    r.block (r.inl A B) x + r.block (r.inr A B) y =
      r.inj _ (r.pair A B (r.atObj A x, r.atObj B y)) := by
  rw [block_apply, block_apply, ← map_add, inl_add_inr]

private theorem block_graph (f : E A →+ E B) :
    (r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp (r.block f)) =
      r.embed (r.graph f) := by
  have e : r.inl A B + (r.inr A B).comp f = r.both (AddMonoidHom.id _) f := by
    ext; simp [both_apply, inl_add_inr]
  rw [← block_comp, ← block_add, e, map_block, fiber, down_embed, graph_eq_map]

private def arrows (A B : O) : AddSubgroup (r.Amb →+ r.Amb) := by
  refine { carrier := {g | ∃ f : E A →+ E B, r.Admits f ∧ r.block f = g},
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact by
      rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
      exact ⟨_, hf.add hg, r.block_add f g⟩
  · exact ⟨_, r.admits_zero A B, r.block_zero A B⟩
  · exact by
      rintro _ ⟨f,hf,rfl⟩
      exact ⟨_, hf.neg, r.block_neg f⟩

private theorem graph_rule (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B)
    (h : r.Adm ((r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp g))) :
    g ∈ r.arrows A B := by
  have e := r.block_entry A B g hs ht
  refine ⟨_, ?_, e⟩
  rw [← e, block_graph] at h
  simpa [Admits] using h.down_good (r.plus A B)

private def sheet : Sheet where
  Ob := O
  El := r.Amb
  adm := r.Adm
  fiber := r.fiber
  pr := r.pr
  arrows := r.arrows
  zero := r.zero
  plus := r.plus
  fst A B := r.block (r.fst A B)
  snd A B := r.block (r.snd A B)
  inl A B := r.block (r.inl A B)
  inr A B := r.block (r.inr A B)
  adm_bot := r.adm_bot
  adm_inf := Adm.inf
  adm_sup := Adm.sup
  adm_fiber A := r.adm_embed (r.good_top A)
  pr_mem A x := r.inj_mem A _
  pr_self := r.pr_self
  pr_ne e hx := r.pr_ne e hx
  adm_closed := Adm.closed
  adm_finite := Adm.finite
  src_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    simp [block_apply, pr_apply]
  tgt_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    exact r.inj_mem _ _
  adm_map := by
    rintro A B _ U ⟨f,hf,rfl⟩ hu
    rw [map_block]
    exact r.adm_embed (hf.map (hu.down_good A))
  adm_comap := by
    rintro A B _ V ⟨f,hf,rfl⟩ hv
    rw [comap_block _ hv]
    exact r.adm_embed (hf.comap (hv.down_good B))
  id_rule A := ⟨_, r.admits_id A, r.block_id A⟩
  comp_rule := by
    rintro A B C _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, hg.comp hf, r.block_comp g f⟩
  fiber_zero := r.fiber_zero
  fst_rule A B := ⟨_, r.admits_wire (r.fst_wire A B), rfl⟩
  snd_rule A B := ⟨_, r.admits_wire (r.snd_wire A B), rfl⟩
  inl_rule A B := ⟨_, r.admits_wire (r.inl_wire A B), rfl⟩
  inr_rule A B := ⟨_, r.admits_wire (r.inr_wire A B), rfl⟩
  fst_pair A B x y := by rw [block_pair, block_apply, atObj_inj, fst_pair]; rfl
  snd_pair A B x y := by rw [block_pair, block_apply, atObj_inj, snd_pair]; rfl
  pair_fst_snd A B z := by
    rw [block_pair]
    simp [block_apply, pr_apply]
  graph_rule := r.graph_rule

end Raw

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderRawSheet

section P01BuilderRawAPI

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

open Sheet

private def obj (A : O) : r.sheet.Ob := A

private def lab (X : r.sheet.Ob) : O := X

private theorem obj_injective : Function.Injective r.obj := fun _ _ h => h
private theorem obj_surjective : Function.Surjective r.obj := fun X => ⟨r.lab X, rfl⟩

private theorem obj_plus (A B) : r.obj (r.plus A B) = (Sheet.HasPlus.plus (r.obj A) (r.obj B)) := rfl

private def single (A) : E A →+ r.sheet.El := r.inj A

private def eval (A) : r.sheet.El →+ E A := r.atObj A

@[simp] private theorem eval_single (A x) : r.eval A (r.single A x) = x := r.atObj_inj A x

private theorem single_injective (A) : Function.Injective (r.single A) := r.inj_injective A

@[simp] private theorem single_mem (A x) : r.single A x ∈ (r.obj A).full := r.inj_mem A x

private theorem single_eval_of_mem {x} (hx : x ∈ (r.obj A).full) :
    r.single A (r.eval A x) = x := Ob.id_apply hx

private theorem mem_full (A x) : x ∈ (r.obj A).full ↔ ∃ y, r.single A y = x :=
  ⟨fun h => ⟨_, r.single_eval_of_mem h⟩, by rintro ⟨y,rfl⟩; exact r.single_mem A y⟩

private theorem obj_zip (A B x y) :
    (r.obj A).zip (r.obj B) x y = r.single _ (r.pair A B (r.eval A x, r.eval B y)) :=
  r.block_pair A B x y

private def cut (U : AddSubgroup (E A)) (h : r.good U) : r.sheet.Cut :=
  ⟨r.embed U, r.adm_embed h⟩

private def piece (A) (U : r.sheet.Cut) : AddSubgroup (E A) := r.down A U.sg

section Cuts
variable (U V : AddSubgroup (E A))

@[simp] private theorem single_mem_cut (h : r.good U) (x) :
    r.single A x ∈ r.cut U h ↔ x ∈ U := r.inj_mem_embed U x

private theorem cut_le {U : AddSubgroup (E A)} (h : r.good U) :
    r.cut U h ≤ (r.obj A).full := AddSubgroup.map_mono le_top

@[simp] private theorem cut_top (A) : r.cut _ (r.good_top A) = (r.obj A).full := rfl

@[simp] private theorem cut_bot (A) : r.cut _ (r.good_bot A) = ⊥ :=
  Cut.sg_injective (AddSubgroup.map_bot (r.single A))

private theorem cut_inf (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_inf hu hv) = r.cut U hu ⊓ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_inf U V _ (r.single_injective A))

private theorem cut_congr {U V : AddSubgroup (E A)} {hu : r.good U} {hv : r.good V}
    (e : U = V) : r.cut U hu = r.cut V hv := by subst e; rfl

private theorem piece_good (A S) : r.good (r.piece A S) :=
  (show r.Adm S.sg from S.adm).down_good A

private theorem mem_piece (A S x) : x ∈ r.piece A S ↔ r.single A x ∈ S :=
  (show r.Adm S.sg from S.adm).mem_down A x

private theorem eval_mem_piece (A) {S x} (hx : x ∈ S) : r.eval A x ∈ r.piece A S := ⟨x,hx,rfl⟩

private theorem piece_mono (A) : Monotone (r.piece A) := fun _ _ h => AddSubgroup.map_mono h

@[simp] private theorem piece_cut (h : r.good U) : r.piece A (r.cut U h) = U := r.down_embed U

private theorem cut_le_iff (h : r.good U) (S) : r.cut U h ≤ S ↔ U ≤ r.piece A S := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simpa using r.piece_mono A e
  · rintro _ ⟨x,hx,rfl⟩
    exact (r.mem_piece A S x).mp (e hx)

@[simp] private theorem cut_le_cut (hu : r.good U) (hv : r.good V) :
    r.cut U hu ≤ r.cut V hv ↔ U ≤ V := by rw [cut_le_iff, piece_cut]

@[simp] private theorem cut_inj (hu : r.good U) (hv : r.good V) :
    r.cut U hu = r.cut V hv ↔ U = V := by simp [le_antisymm_iff]

private theorem cut_piece (A S) :
    r.cut _ (r.piece_good A S) = S ⊓ (r.obj A).full := by
  refine le_antisymm (le_inf ((r.cut_le_iff ..).mpr le_rfl) (r.cut_le _)) ?_
  rintro x ⟨hx,xa⟩
  exact ⟨_, r.eval_mem_piece A hx, r.single_eval_of_mem xa⟩

private theorem cut_piece_of_le {S} (h : S ≤ (r.obj A).full) :
    r.cut _ (r.piece_good A S) = S := (r.cut_piece A S).trans (inf_eq_left.mpr h)

private theorem exists_cut {S} (h : S ≤ (r.obj A).full) :
    ∃ (U : AddSubgroup (E A)) (hu : r.good U), r.cut U hu = S :=
  ⟨_, _, r.cut_piece_of_le h⟩

end Cuts

private def arrow (f : E A →+ E B) (h : r.Admits f) : r.sheet.Arr :=
  ⟨r.obj A, r.obj B, r.block f, ⟨f,h,rfl⟩⟩

section Arrows
variable (f : E A →+ E B) (hf : r.Admits f)

@[simp] private theorem src_arrow : (r.arrow f hf).src = r.obj A := rfl
private theorem arrow_on : (Sheet.Arr.On (r.arrow f hf) (r.obj A) (r.obj B)) := ⟨rfl,rfl⟩

private theorem arrow_apply (x) : r.arrow f hf x = r.single B (f (r.eval A x)) := rfl

private theorem arrow_congr {f g : E A →+ E B} {hf : r.Admits f} {hg : r.Admits g}
    (e : f = g) : r.arrow f hf = r.arrow g hg := by subst e; rfl

@[simp] private theorem arrow_id (A) :
    r.arrow _ (r.admits_id A) = (r.obj A).id := rfl

private theorem arrow_add (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow _ (hf.add hg) = r.arrow f hf + r.arrow g hg := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.add_apply ((r.arrow_on f hf).par (r.arrow_on g hg))]
  simp [arrow_apply]

private theorem arrow_comp (g : E C →+ E A) (hg : r.Admits g) :
    r.arrow _ (hf.comp hg) = (Sheet.Arr.comp (r.arrow f hf) (r.arrow g hg)) := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [arrow_apply]

@[simp] private theorem arrow_inl (A B) :
    r.arrow _ (r.admits_wire (r.inl_wire A B)) = (r.obj A).inl (r.obj B) := rfl

@[simp] private theorem arrow_inr (A B) :
    r.arrow _ (r.admits_wire (r.inr_wire A B)) = (r.obj A).inr (r.obj B) := rfl

private theorem map_arrow (S) :
    (r.arrow f hf).map S = r.cut _ (hf.map (r.piece_good A S)) :=
  Cut.sg_injective (r.map_block S.sg f)

private theorem comap_arrow (T) :
    (r.arrow f hf).comap T = r.cut _ (hf.comap (r.piece_good B T)) :=
  Cut.sg_injective (r.comap_block T.adm f)

private theorem cut_map (U) (hu : r.good U) :
    r.cut _ (hf.map hu) = (r.arrow f hf).map (r.cut U hu) := by
  rw [map_arrow]
  exact r.cut_congr (by simp)

private theorem cut_comap (V) (hv : r.good V) :
    r.cut _ (hf.comap hv) = (r.arrow f hf).comap (r.cut V hv) := by
  rw [comap_arrow]
  exact r.cut_congr (by simp)

private theorem im_arrow :
    (r.arrow f hf).im = r.cut _ (hf.map (r.good_top A)) :=
  (r.cut_map f hf _ (r.good_top A)).symm

private theorem Admits.both {r : Raw O E} {f : E A →+ E B} (hf : r.Admits f) {g : E A →+ E C} (hg : r.Admits g) :
    r.Admits (r.both f g) := by
  have e : r.both f g = (r.inl B C).comp f + (r.inr B C).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [e]
  exact ((r.admits_wire (r.inl_wire ..)).comp hf).add ((r.admits_wire (r.inr_wire ..)).comp hg)

private theorem arrow_both (g : E A →+ E C) (hg : r.Admits g) :
    r.arrow _ (hf.both hg) = (r.arrow f hf).pair (r.arrow g hg) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [(r.arrow_on f hf).pair_apply (r.arrow_on g hg)]
  simp [arrow_apply, both_apply, obj_zip]

private theorem cut_graph :
    r.cut (r.graph f) hf = (r.arrow f hf).graph := by
  rw [Arr.graph, src_arrow, ← arrow_id, ← arrow_both, im_arrow]
  exact r.cut_congr (r.graph_eq_map f)

end Arrows
end Raw

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderRawAPI

section P01BuilderModelRaw

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Model

universe v w
variable {O : Type 1} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut} (m : Model.{1,v,w,1} s)
  (Z : O) (hz : (⊤ : Cut Z) = ⊥)
variable {A B C : O}

private theorem pair_inl (A B) :
    m.act (P.inl A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_right ..).symm

private theorem pair_inr (A B) :
    m.act (P.inr A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_left ..).symm

private def wires (A B) : AddSubgroup (m.El A →+ m.El B) := by
  refine { carrier := Set.range m.act,
           zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · exact by
      rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
      exact ⟨_, m.act_add f g⟩
  · exact ⟨0, m.act_zero A B⟩
  · exact by
      rintro _ ⟨f,rfl⟩
      exact ⟨_, m.act_neg f⟩

private def raw (Z : O) (hz : (⊤ : Cut Z) = ⊥) : Raw O m.El where
  zero := Z
  plus := P.plus
  pair := m.pair
  wire := m.wires
  good U := U ∈ Set.range m.sub
  zero_subsingleton := m.subsingleton_el hz
  wire_id A := ⟨_, m.act_id A⟩
  wire_comp := by
    rintro A B C _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_, m.act_comp f g⟩
  wire_inl A B := ⟨_, m.pair_inl A B⟩
  wire_inr A B := ⟨_, m.pair_inr A B⟩
  wire_fst A B := ⟨P.fst A B, rfl⟩
  wire_snd A B := ⟨P.snd A B, rfl⟩
  good_top A := ⟨_, m.sub_top A⟩
  good_bot A := ⟨_, m.sub_bot A⟩
  good_inf := by
    rintro A _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, m.sub_inf u v⟩
  good_map := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_map f u⟩
  good_comap := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_comap f u⟩

private theorem admits (f : Hom A B) : (m.raw Z hz).Admits (m.act f) := (m.raw Z hz).admits_wire ⟨f,rfl⟩

private theorem good (u : Cut A) : (m.raw Z hz).good (m.sub u) := ⟨u,rfl⟩

private def display : s.Display (m.raw Z hz).sheet where
  obj := (m.raw Z hz).obj
  arr f := (m.raw Z hz).arrow _ (m.admits Z hz f)
  cut u := (m.raw Z hz).cut _ (m.good Z hz u)
  arr_on _ := (m.raw Z hz).arrow_on ..
  arr_id A :=
    ((m.raw Z hz).arrow_congr (m.act_id A)).trans ((m.raw Z hz).arrow_id _)
  arr_comp g f :=
    ((m.raw Z hz).arrow_congr (m.act_comp g f)).trans
      ((m.raw Z hz).arrow_comp _ (m.admits Z hz g) _ (m.admits Z hz f))
  arr_add f g :=
    ((m.raw Z hz).arrow_congr (m.act_add f g)).trans
      ((m.raw Z hz).arrow_add _ (m.admits Z hz f) _ (m.admits Z hz g))
  cut_top A :=
    ((m.raw Z hz).cut_congr (m.sub_top A)).trans ((m.raw Z hz).cut_top _)
  cut_bot A :=
    ((m.raw Z hz).cut_congr (m.sub_bot A)).trans ((m.raw Z hz).cut_bot _)
  cut_inf u v :=
    ((m.raw Z hz).cut_congr (m.sub_inf u v)).trans ((m.raw Z hz).cut_inf _ _ (m.good Z hz u) (m.good Z hz v))
  cut_map f u :=
    ((m.raw Z hz).cut_congr (m.sub_map f u)).trans ((m.raw Z hz).cut_map _ (m.admits Z hz f) _ (m.good Z hz u))
  cut_comap f v :=
    ((m.raw Z hz).cut_congr (m.sub_comap f v)).trans ((m.raw Z hz).cut_comap _ (m.admits Z hz f) _ (m.good Z hz v))

private theorem simulation : (m.display Z hz).Simulation where
  obj_plus _ _ := rfl
  arr_inl A B := by
    refine Eq.trans ?_ ((m.raw Z hz).arrow_inl A B)
    exact (m.raw Z hz).arrow_congr (hf := m.admits Z hz _) (m.pair_inl A B)
  arr_inr A B := by
    refine Eq.trans ?_ ((m.raw Z hz).arrow_inr A B)
    exact (m.raw Z hz).arrow_congr (hf := m.admits Z hz _) (m.pair_inr A B)
  arr_fst _ _ := rfl
  arr_snd _ _ := rfl
  cut_le u v :=
    ((m.raw Z hz).cut_le_cut _ _ (m.good Z hz u) (m.good Z hz v)).trans (m.sub_le u v)
  cut_surj {A} {_} h := by
    obtain ⟨U,hU,rfl⟩ := (m.raw Z hz).exists_cut (A := A) h
    obtain ⟨u,rfl⟩ := hU
    exact ⟨u,rfl⟩
  obj_bij := ⟨(m.raw Z hz).obj_injective, (m.raw Z hz).obj_surjective⟩

private theorem display_zero : (m.display Z hz).obj Z = 0 := rfl

private theorem intersection (h : m.Intersection) : (m.display Z hz).Intersection := by
  intro A v S hv x hx hall
  obtain ⟨x,rfl⟩ := ((m.raw Z hz).mem_full A x).mp hx
  refine ((m.raw Z hz).single_mem_cut _ (m.good Z hz v) _).mpr (h v S hv x ?_)
  exact fun w hw => ((m.raw Z hz).single_mem_cut _ (m.good Z hz w) _).mp (hall w hw)

end Seed.Model

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderModelRaw

section P01BuilderSimulation

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
variable {O : Type 1} {Hom : O → O → Type 1} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type 1}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}

private theorem WeakPB.exists_simulation (pb : s.WeakPB)
    (Z : O) (hz : (⊤ : Cut Z) = ⊥) :
    ∃ (C : Sheet) (F : s.Display C),
      F.Simulation ∧ F.obj Z = 0 ∧ F.Intersection := by
  obtain ⟨m,h⟩ := pb.exists_model
  exact ⟨_, _, m.simulation Z hz, m.display_zero Z hz, m.intersection Z hz h⟩

end Seed

end Conjectures.Bsd.SeedC03.Builder

end P01BuilderSimulation

end

namespace WavebC14BackRulesAux

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Builder

variable {C : Sheet}

private structure OHom (X Y : C.Ob) where
  arr : C.Arr
  on : Arr.On arr X Y

namespace OHom

variable {W X Y Z : C.Ob} {f g : OHom X Y}

private theorem ext (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

private theorem par (f g : OHom X Y) : f.arr.Par g.arr := f.on.par g.on

private def comp (g : OHom Y Z) (f : OHom X Y) : OHom X Z :=
  ⟨Arr.comp g.arr f.arr, g.on.comp f.on⟩

private theorem comp_assoc (h : OHom Y Z) (g : OHom X Y) (f : OHom W X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

private instance : Zero (OHom X Y) := ⟨⟨X.zero Y, ⟨rfl, rfl⟩⟩⟩
private instance : Add (OHom X Y) := ⟨fun f g => ⟨f.arr + g.arr, ⟨f.on.src, f.on.tgt⟩⟩⟩
private instance : Neg (OHom X Y) := ⟨fun f => ⟨-f.arr, f.on.neg⟩⟩

private theorem arr_zero : (0 : OHom X Y).arr = X.zero Y := rfl
private theorem arr_add (f g : OHom X Y) : (f + g).arr = f.arr + g.arr := rfl
private theorem arr_neg (f : OHom X Y) : (-f).arr = -f.arr := rfl

private def one (X : C.Ob) : OHom X X := ⟨X.id, ⟨rfl, rfl⟩⟩

private instance : AddCommGroup (OHom X Y) :=
  { nsmul := nsmulRec, add_assoc := fun f g h => ext (Arr.add_assoc_of (f.par g) (g.par h))
    zsmul := zsmulRec, add_comm := fun f g => ext (Arr.add_comm_of (f.par g))
    zero_add := fun f => ext ((Arr.add_comm_of (par 0 f)).trans (Arr.add_zero_arr f.arr _ _)), add_zero := fun f => ext (Arr.add_zero_arr f.arr _ _)
    neg_add_cancel := fun f => by
      apply ext
      rw [arr_add, Arr.add_comm_of (par (-f) f), arr_neg, Arr.add_neg_arr, arr_zero,
        f.on.src, f.on.tgt] }

private theorem arr_sub (f g : OHom X Y) : (f - g).arr = f.arr - g.arr := rfl

private theorem one_comp (f : OHom X Y) : (one Y).comp f = f :=
  ext (Arr.id_comp f.on.tgt)

private theorem comp_one (f : OHom X Y) : f.comp (one X) = f :=
  ext (Arr.comp_id f.on.src)

private theorem add_comp (g g' : OHom Y Z) (f : OHom X Y) :
    (g + g').comp f = g.comp f + g'.comp f :=
  ext (Arr.add_comp (g.par g') _)

private theorem comp_add (g : OHom Y Z) (f f' : OHom X Y) :
    g.comp (f + f') = g.comp f + g.comp f' :=
  ext (Arr.comp_add _ (f.par f'))

end OHom

namespace Opposite

open Ob Arr

variable {D : Sheet} {A B : C.Ob}

private abbrev Hom (A B : C.Ob) := OHom B A

private abbrev L (A : C.Ob) := (Set.Iic A.full)ᵒᵈ

private def P (C : Sheet) : Preadd C.Ob (Hom (C := C)) where
  id A := OHom.one A
  comp g f := f.comp g
  plus := fun X Y => Sheet.HasPlus.plus X Y
  inl A B := ⟨A.fst B, ⟨rfl, rfl⟩⟩
  inr A B := ⟨A.snd B, ⟨rfl, rfl⟩⟩
  fst A B := ⟨A.inl B, ⟨rfl, rfl⟩⟩
  snd A B := ⟨A.inr B, ⟨rfl, rfl⟩⟩
  id_comp := OHom.comp_one
  comp_id := OHom.one_comp
  comp_assoc _ _ _ := rfl
  comp_add _ _ _ := OHom.add_comp ..
  distributeAfter _ _ _ := OHom.comp_add ..
  fst_inl _ _ := OHom.ext (Ob.fst_inl ..)
  fst_inr _ _ := OHom.ext (Ob.snd_inl ..)
  snd_inl _ _ := OHom.ext (Ob.fst_inr ..)
  snd_inr _ _ := OHom.ext (Ob.snd_inr ..)
  biprod _ _ := OHom.ext (Arr.inl_fst_add_inr_snd ..)

private theorem full_le (u : L A) : u.1 ≤ A.full := u.2

private def seed (C : Sheet) : Seed (P C) (fun A : C.Ob => L A) where
  map f u := ⟨f.arr.comap u.1,
    (f.arr.comap_le_full _).trans (congrArg Ob.full f.on.src).le⟩
  comap f v := ⟨f.arr.map v.1,
    (f.arr.map_le_full _).trans (congrArg Ob.full f.on.tgt).le⟩
  gc f u v := (map_le_iff_le_comap (f.on.src.symm ▸ full_le v)).symm
  map_id u := Subtype.ext ((comap_id ..).trans (inf_eq_left.mpr (full_le u)))
  map_comp f g u := Subtype.ext (comap_comp (f.on.tgt.trans g.on.src.symm) _)
  map_zero _ _ _ := Subtype.ext (comap_zero_arr ..)
  map_sub f g u := by
    change f.arr.comap u.1 ⊓ g.arr.comap u.1 ≤ (f.arr - g.arr).comap u.1
    intro x hx
    rw [mem_comap]
    refine ⟨hx.1.1, ?_⟩
    rw [sub_apply (f.par g)]
    exact u.1.sub_mem hx.1.2 hx.2.2

private theorem weakPB (C : Sheet) : (seed C).WeakPB := by
  intro A B T f g u v h
  change g.arr.comap v.1 ≤ f.arr.comap u.1 at h
  let i := A.inl B
  let j := A.inr B
  let d := Arr.comp i f.arr - Arr.comp j g.arr
  have hd : Arr.On d T (Sheet.HasPlus.plus A B) := ⟨f.on.src, rfl⟩
  let W := i.map u.1 ⊔ j.map v.1 ⊔ d.map T.full
  refine ⟨Sheet.HasPlus.plus A B, (P C).fst A B, (P C).snd A B,
    ⟨W, sup_le (sup_le (i.map_le_full _) (j.map_le_full _)) (d.map_le_full _)⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change i.comap W = u.1
    refine le_antisymm ?_ ((map_le_iff_le_comap (full_le u)).mp
      (le_sup_left.trans le_sup_left))
    intro x hx
    have hx' : x ∈ A.full := hx.1
    obtain ⟨z,hz,_,⟨t,ht,rfl⟩,e⟩ := Cut.mem_sup.mp (show i x ∈ W from hx.2)
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Cut.mem_sup.mp hz
    have par : (Arr.comp i f.arr).Par (Arr.comp j g.arr) := ⟨f.on.src.trans g.on.src.symm,rfl⟩
    rw [show d t = i (f.arr t) - j (g.arr t) from sub_apply par t] at e
    have e₁ : a + f.arr t = x := by
      simpa [i,j, id_apply hx', id_apply (full_le u ha), id_apply (f.on.apply_mem t)] using congrArg (A.fst B) e
    have e₂ : b = g.arr t := by
      simpa [i,j, id_apply (full_le v hb), id_apply (g.on.apply_mem t), ← sub_eq_add_neg, sub_eq_zero]
        using congrArg (A.snd B) e
    have : t ∈ g.arr.comap v.1 := mem_comap.mpr ⟨by rw [g.on.src]; exact ht, e₂ ▸ hb⟩
    exact e₁ ▸ u.1.add_mem ha (h this).2
  · change v.1 ≤ j.comap W
    exact (map_le_iff_le_comap (full_le v)).mp (le_sup_right.trans le_sup_left)
  · apply Subtype.ext
    change d.comap W = T.full
    refine le_antisymm ((d.comap_le_full _).trans (congrArg Ob.full hd.src).le)
      ((map_le_iff_le_comap (congrArg Ob.full hd.src).ge).mp le_sup_right)

private def cos (A : C.Ob) (f : C.Arr) : C.Cut := (A.id.copair f).ker

section
variable {f : C.Arr} (hf : Arr.On f B A)
include hf

private theorem cos_le : cos A f ≤ (Sheet.HasPlus.plus A B).full :=
  (ker_le_full _).trans (by simp [hf.src])

private theorem mem_cos {x y : C.El} (hx : x ∈ A.full) :
    A.zip B x y ∈ cos A f ↔ x + f y = 0 := by
  rw [cos, mem_ker, Arr.copair_apply (show A.id.tgt = f.tgt from hf.tgt.symm)]
  simp [hf.src, id_apply hx, Arr.apply_id hf.src]

private theorem comap_cos : (A.inl B).comap (cos A f) = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  have : A.zip B x 0 ∈ cos A f := by rw [zip_zero_right]; exact hx.2
  simpa using (mem_cos hf hx.1).mp this

private theorem cos_graph (y : C.El) : A.zip B (-f y) y ∈ cos A f :=
  (mem_cos hf (Cut.neg_mem _ (hf.apply_mem _))).mpr (neg_add_cancel _)

private theorem map_cos : (A.snd B).map (cos A f) = B.full :=
  le_antisymm (map_le_full ..) fun y hy =>
    ⟨_, cos_graph hf y, by rw [snd_zip, id_apply hy]⟩

private theorem eq_of_cos {g : C.Arr} (hg : Arr.On g B A) (e : cos A f = cos A g) : f = g := by
  refine hf.ext hg fun y _ => ?_
  exact neg_add_eq_zero.mp ((mem_cos hg (Cut.neg_mem _ (hf.apply_mem y))).mp
    (e ▸ cos_graph hf y))
end

variable (F : (seed C).Display D) (h : F.Simulation)
include h

private theorem cut_graph (f : Hom B A) (u : L ((P C).plus A B))
    (e : u.1 = f.arr.graph) :
    F.cut u = cos (F.obj A) (F.arr f) := by
  have e' : u = (seed C).comap ((P C).copair ((P C).id A) f) ⊥ := by
    apply Subtype.ext
    rw [e, Arr.graph, Arr.im, f.on.src, Arr.pair, f.on.tgt]
    rfl
  rw [e', F.cut_comap, F.cut_bot, h.arr_copair, F.arr_id]; rfl

private theorem arr_surj {g : D.Arr} (hg : Arr.On g (F.obj B) (F.obj A)) :
    ∃ f : Hom B A, F.arr f = g := by
  obtain ⟨u,hu⟩ := h.cut_surj
    (show cos (F.obj A) g ≤ (F.obj ((P C).plus A B)).full by
      rw [h.obj_plus]; exact cos_le hg)
  have graph : A.IsGraph B u.1 := by
    refine ⟨u.2, ?_, ?_⟩
    · have : (seed C).comap ((P C).inl A B) u = ⊥ := by
        rw [← h.cut_inj, F.cut_comap, hu, F.cut_bot, h.arr_inl]
        exact comap_cos hg
      exact congrArg (fun v => v.1) this
    · have : (seed C).map ((P C).snd A B) u = ⊤ := by
        rw [← h.cut_inj, F.cut_map, hu, F.cut_top, h.arr_snd]
        exact map_cos hg
      exact congrArg (fun v => v.1) this
  obtain ⟨f,hf,e⟩ := graph.exists_arr
  let f' : Hom B A := ⟨f,hf⟩
  exact ⟨f', eq_of_cos (F.arr_on f') hg ((cut_graph F h f' u e.symm).symm.trans hu)⟩

private theorem arr_inj (f g : Hom B A) (e : F.arr f = F.arr g) : f.arr = g.arr := by
  let u (f : Hom B A) : L ((P C).plus A B) :=
    ⟨_, f.on.graph_le_full⟩
  have : u f = u g := by
    rw [← h.cut_inj, cut_graph F h f _ rfl, cut_graph F h g _ rfl, e]
  exact (graph_inj (f.par g)).mp (congrArg (fun v => v.1) this)

omit h
private def flip (f : C.Arr) : D.Arr := F.arr (A := f.tgt) (B := f.src) ⟨f,f.on_self⟩

private theorem flip_on (f : C.Arr) : Arr.On (flip F f) (F.obj f.tgt) (F.obj f.src) :=
  F.arr_on _

private theorem flip_eq {f : C.Arr} (hf : Arr.On f A B) :
    flip F f = F.arr (A := B) (B := A) ⟨f,hf⟩ := by
  obtain ⟨rfl,rfl⟩ := hf
  rfl

private theorem flip_zero (A B : C.Ob) : flip F (A.zero B) = (F.obj B).zero (F.obj A) :=
  F.arr_zero B A

private theorem flip_add {f g : C.Arr} (p : f.Par g) : flip F (f + g) = flip F f + flip F g := by
  rw [flip_eq F (f := g) p.symm]
  exact F.arr_add (A := f.tgt) (B := f.src) ⟨f,f.on_self⟩ ⟨g,p.symm⟩

include h
private theorem flip_comp (g f : C.Arr) : flip F (Arr.comp g f) = Arr.comp (flip F f) (flip F g) := by
  by_cases e : g.src = f.tgt
  · have hg : Arr.On g f.tgt g.tgt := ⟨e,rfl⟩
    rw [flip_eq F hg]
    exact F.arr_comp (A := g.tgt) (B := f.tgt) (D := f.src) ⟨f,f.on_self⟩ ⟨g,hg⟩
  · have : (flip F f).src ≠ (flip F g).tgt := by
      rw [(flip_on F f).src, (flip_on F g).tgt]
      exact fun he => e (h.obj_bij.1 he.symm)
    rw [comp_of_ne e, flip_zero, comp_of_ne this, (flip_on F f).tgt, (flip_on F g).src]

private theorem flip_bij : Function.Bijective (flip F) := by
  constructor
  · intro f g e
    have hg : Arr.On g f.src f.tgt := by
      constructor
      · apply h.obj_bij.1; rw [← (flip_on F f).tgt, e, (flip_on F g).tgt]
      · apply h.obj_bij.1; rw [← (flip_on F f).src, e, (flip_on F g).src]
    rw [flip_eq F f.on_self, flip_eq F hg] at e
    exact arr_inj F h _ _ e
  · intro g
    obtain ⟨B,e⟩ := h.obj_bij.2 g.src
    obtain ⟨A,d⟩ := h.obj_bij.2 g.tgt
    obtain ⟨f,rfl⟩ := arr_surj F h (show Arr.On g (F.obj B) (F.obj A) from ⟨e.symm,d.symm⟩)
    exact ⟨_, flip_eq F f.on⟩

omit h
private theorem exists_simulation (C : Sheet) :
    ∃ D, ∃ F : (seed C).Display D, F.Simulation ∧ F.obj 0 = 0 := by
  obtain ⟨D,F,hs,hz,-⟩ := (weakPB C).exists_simulation 0 (Subtype.ext Ob.full_zero.symm)
  exact ⟨D,F,hs,hz⟩

end Opposite

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet

structure MLaws {C D : Sheet} (ob : C.Ob ≃ D.Ob) (arr : C.Arr ≃ D.Arr)
    (perp : C.Ob → C.Cut → D.Cut) (orth : C.Ob → D.Cut → C.Cut) : Prop where
  arr_on (f : C.Arr) : Arr.On (arr f) (ob f.tgt) (ob f.src)
  ob_zero : ob 0 = 0
  ob_plus (X Y : C.Ob) : ob (Ob.plus X Y) = Ob.plus (ob X) (ob Y)
  arr_id (X : C.Ob) : arr X.id = (ob X).id
  arr_comp {f g : C.Arr} : f.tgt = g.src → arr (Arr.comp g f) = Arr.comp (arr f) (arr g)
  arr_add {f g : C.Arr} : f.Par g → arr (f + g) = arr f + arr g
  arr_fst (X Y : C.Ob) : arr (Ob.fst X Y) = Ob.inl (ob X) (ob Y)
  arr_snd (X Y : C.Ob) : arr (Ob.snd X Y) = Ob.inr (ob X) (ob Y)
  perp_le (X U) : perp X U ≤ (ob X).full
  orth_le (X V) : orth X V ≤ X.full
  perp_orth (X V) : perp X (orth X V) = V ⊓ (ob X).full
  orth_perp (X U) : orth X (perp X U) = U ⊓ X.full
  perp_anti (X) : Antitone (perp X)
  orth_anti (X) : Antitone (orth X)
  perp_comap (f : C.Arr) {U} : U ≤ f.tgt.full →
    perp f.src (f.comap U) = (arr f).map (perp f.tgt U)

open Opposite Conjectures.Bsd.SeedC03.Builder in
theorem mirrorBase (C : Sheet) : ∃ (D : Sheet) (ob : C.Ob ≃ D.Ob) (arr : C.Arr ≃ D.Arr)
    (perp : C.Ob → C.Cut → D.Cut) (orth : C.Ob → D.Cut → C.Cut), MLaws ob arr perp orth := by
  obtain ⟨D,F,h,hz⟩ := Opposite.exists_simulation C
  let clip (X : C.Ob) (U : C.Cut) : L X := ⟨U ⊓ X.full, Set.mem_Iic.mpr inf_le_right⟩
  refine ⟨D, Equiv.ofBijective F.obj h.obj_bij, Equiv.ofBijective (flip F) (flip_bij F h),
    fun X U => F.cut (clip X U), fun X U => (h.back X U).1, ?_⟩
  exact {

    arr_on := flip_on F
    ob_zero := hz
    ob_plus := h.obj_plus
    arr_id := F.arr_id
    arr_comp := fun _ => flip_comp F h _ _
    arr_add := flip_add F
    arr_fst := h.arr_inl
    arr_snd := h.arr_inr
    perp_le := fun X U => F.cut_full (clip X U)
    orth_le := fun X V => (h.back X V).2
    perp_orth := fun X V => by
      have : clip X (h.back X V).1 = h.back X V :=
        Subtype.ext (inf_eq_left.mpr (full_le _))
      exact (congrArg F.cut this).trans (h.cut_back ..)
    orth_perp := fun X U => congrArg (fun v => v.1) (h.back_cut (clip X U))
    perp_anti := fun X => by
      intro U V le
      exact F.cut_mono (show clip X V ≤ clip X U from inf_le_inf_right _ le)
    orth_anti := fun X => by
      intro U V le
      change h.back X U ≤ h.back X V
      rw [← h.cut_le, h.cut_back, h.cut_back]
      exact inf_le_inf_right _ le
    perp_comap := fun f U hu => by
      let g : Hom f.tgt f.src := ⟨f,f.on_self⟩
      have : clip f.src (f.comap U) = (seed C).map g (clip f.tgt U) := by
        apply Subtype.ext
        change f.comap U ⊓ f.src.full = f.comap (U ⊓ f.tgt.full)
        rw [inf_eq_left.mpr (f.comap_le_full _), inf_eq_left.mpr hu]
      exact (congrArg F.cut this).trans (F.cut_map ..)
  }

end WavebC14BackRulesAux
