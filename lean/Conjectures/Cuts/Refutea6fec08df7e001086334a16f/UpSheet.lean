import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext
import Conjectures.Bsd.ClosureLowerWaveEV1

/-
Copy of the verified module Conjectures.Bsd.ClosureP01SheetUpTheory.Sheet of this
repository (contributor yanshaokai), which is adapted from OpenAI, openai/math,
family 386, Apache-2.0, lean/OAI/NumberTheory/BSD/RADCOM/Cat (Cat/Length and
Cat/UP), revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://www.apache.org/licenses/LICENSE-2.0

The original module cannot be loaded together with ClosureExportRadcomP10P12Sig,
because both declare the same helper names. In this copy every helper name that
is also declared in a module that ClosureExportRadcomP10P12Sig depends on carries
the suffix _up; statements and proofs are otherwise unchanged.
-/

noncomputable section

section P01Basic

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Cut

@[simp] theorem mem_sg : x ∈ U.sg ↔ x ∈ U := Iff.rfl

theorem le_def_up : U ≤ V ↔ ∀ ⦃x : C.El⦄, x ∈ U → x ∈ V := Iff.rfl

theorem mem_of_le_up (h : U ≤ V) (hx : x ∈ U) : x ∈ V := h hx

theorem ext_up (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (AddSubgroup.ext h)

@[simp] theorem zero_mem_up (U : C.Cut) : (0:C.El) ∈ U := U.sg.zero_mem

theorem add_mem_up (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U := U.sg.add_mem hx hy

theorem neg_mem_up (U : C.Cut) (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx

theorem sub_mem_up (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U := U.sg.sub_mem hx hy

@[simp] theorem neg_mem_iff_up : -x ∈ U ↔ x ∈ U :=
  ⟨fun h => by simpa only [neg_neg] using U.neg_mem_up h, U.neg_mem_up⟩

@[simp] theorem mem_bot_up : x ∈ (⊥ : C.Cut) ↔ x = 0 := Iff.rfl

@[simp] theorem mem_inf_up : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem mem_sup_up : x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x :=
  AddSubgroup.mem_sup

theorem mem_sup_left_up (hx : x ∈ U) : x ∈ U ⊔ V := mem_of_le_up le_sup_left hx

theorem mem_sup_right_up (hx : x ∈ V) : x ∈ U ⊔ V := mem_of_le_up le_sup_right hx

theorem add_mem_sup_up (hx : x ∈ U) (hy : y ∈ V) : x + y ∈ U ⊔ V :=
  mem_sup_up.mpr ⟨_, hx, _, hy, rfl⟩

end Cut

namespace Arr

@[simp] theorem on_iff_up : ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ↔ f.src = X ∧ f.tgt = Y :=
  ⟨fun h => ⟨h.src, h.tgt⟩, fun h => ⟨h.1, h.2⟩⟩

theorem on_self_up (f : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f f.src f.tgt) := ⟨rfl, rfl⟩

@[simp] theorem par_iff_up : f.Par g ↔ f.src = g.src ∧ f.tgt = g.tgt := on_iff_up

theorem On.par_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g X Y)) : f.Par g :=
  ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩

theorem Par.refl_up (f : C.Arr) : f.Par f := f.on_self_up
theorem Par.symm_up (h : f.Par g) : g.Par f := ⟨h.src.symm, h.tgt.symm⟩
theorem Par.trans_up (h₁ : f.Par g) (h₂ : g.Par h) : f.Par h :=
  ⟨h₁.src.trans h₂.src, h₁.tgt.trans h₂.tgt⟩

theorem ext_up (src : f.src = g.src) (tgt : f.tgt = g.tgt)
    (he : ∀ x : C.El, f x = g x) : f = g := by
  have eq : f.run = g.run := AddMonoidHom.ext he
  cases f; cases g
  cases src; cases tgt; cases eq; rfl

theorem congr_apply_up (h : f = g) (x : C.El) : f x = g x := h ▸ rfl

theorem apply_mem_up (f : C.Arr) (x : C.El) : f x ∈ f.tgt.full := C.tgt_rule f.good x

theorem On.apply_mem_up (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (x : C.El) : f x ∈ Y.full := h.tgt ▸ f.apply_mem_up x

theorem ext_mem_up (par : f.Par g)
    (he : ∀ x ∈ f.src.full, f x = g x) : f = g := by
  apply ext_up par.src par.tgt
  intro x
  rw [← C.src_rule f.good x, he _ (C.pr_mem _ _), par.src, C.src_rule g.good x]

theorem On.ext_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g X Y))
    (he : ∀ x ∈ X.full, f x = g x) : f = g := by
  apply ext_mem_up (hf.par_up hg)
  rwa [hf.src]

end Arr

namespace Ob

@[simp] theorem full_zero_up : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

@[simp] theorem src_id_up (X : C.Ob) : X.id.src = X := rfl
@[simp] theorem tgt_id_up (X : C.Ob) : X.id.tgt = X := rfl
@[simp] theorem src_zero_up (X Y : C.Ob) : (X.zero Y).src = X := rfl
@[simp] theorem tgt_zero_up (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl
@[simp] theorem zero_apply_up (X Y : C.Ob) (x : C.El) : X.zero Y x = 0 := rfl

theorem id_mem_up (X : C.Ob) (x : C.El) : X.id x ∈ X.full := X.id.apply_mem_up x

theorem id_apply_up (hx : x ∈ X.full) : X.id x = x := C.pr_self X hx

theorem id_apply_iff_up : X.id x = x ↔ x ∈ X.full :=
  ⟨fun e => e ▸ X.id_mem_up x, id_apply_up⟩

theorem id_mem_of_mem_up (X : C.Ob) (hx : x ∈ U) : X.id x ∈ U :=
  C.adm_closed U.adm X x hx

theorem id_apply_of_ne_up (h : X ≠ Y) (hx : x ∈ Y.full) : X.id x = 0 :=
  C.pr_ne h hx

theorem full_disjoint_up (h : X ≠ Y) : Disjoint X.full Y.full := by
  intro T hX hY x hx
  rw [← id_apply_up (hX hx), id_apply_of_ne_up h (hY hx)]
  exact Cut.zero_mem_up _

end Ob

namespace Arr

@[simp] theorem src_comp_up (g f : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).src = f.src := rfl
@[simp] theorem tgt_comp_up (g f : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).tgt = g.tgt := rfl
@[simp] theorem comp_apply_up (g f : C.Arr) (x : C.El) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) x = g (f x) := rfl

theorem comp_assoc_up (h g f : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g)) f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) := rfl

theorem On.comp_up (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y Z)) (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) X Z) :=
  ⟨hf.src, hg.tgt⟩

@[simp] theorem apply_id_up (h : f.src = X) (x : C.El) : f (X.id x) = f x :=
  h ▸ C.src_rule f.good x

@[simp] theorem id_apply_apply_up (h : f.tgt = X) (x : C.El) : X.id (f x) = f x :=
  h ▸ Ob.id_apply_up (f.apply_mem_up x)

@[simp] theorem comp_id_up (h : f.src = X) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f X.id) = f := ext_up h.symm rfl (apply_id_up h)
@[simp] theorem id_comp_up (h : f.tgt = X) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp X.id f) = f := ext_up rfl h.symm (id_apply_apply_up h)

@[simp] theorem comp_zero_up (f : C.Arr) (X Y : C.Ob) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.zero Y)) = X.zero f.tgt :=
  ext_up rfl rfl fun _ => map_zero f.run

@[simp] theorem zero_comp_up (X Y : C.Ob) (f : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.zero Y) f) = f.src.zero Y :=
  ext_up rfl rfl fun _ => rfl

theorem apply_eq_zero_of_ne_up (h : f.src ≠ X) (hx : x ∈ X.full) : f x = 0 := by
  rw [← apply_id_up (f := f) rfl x, Ob.id_apply_of_ne_up h hx, map_zero]

theorem comp_of_ne_up (h : g.src ≠ f.tgt) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = f.src.zero g.tgt :=
  ext_up rfl rfl fun x => g.apply_eq_zero_of_ne_up h (f.apply_mem_up x)

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Basic

section P01Arr

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

@[simp] theorem src_neg_up (f : C.Arr) : (-f).src = f.src := rfl
@[simp] theorem tgt_neg_up (f : C.Arr) : (-f).tgt = f.tgt := rfl
@[simp] theorem src_add_up (f g : C.Arr) : (f + g).src = f.src := rfl
@[simp] theorem tgt_add_up (f g : C.Arr) : (f + g).tgt = f.tgt := rfl
@[simp] theorem src_sub_up (f g : C.Arr) : (f - g).src = f.src := rfl
@[simp] theorem tgt_sub_up (f g : C.Arr) : (f - g).tgt = f.tgt := rfl

@[simp] theorem neg_apply_up (f : C.Arr) (x : C.El) : (-f) x = -(f x) := rfl

@[simp] theorem add_apply_up (p : f.Par g) (x : C.El) :
    (f + g) x = f x + g x := by
  change f x + f.tgt.id (g (f.src.id x)) = _
  rw [apply_id_up p.symm_up.src, id_apply_apply_up p.symm_up.tgt]

@[simp] theorem sub_apply_up (p : f.Par g) (x : C.El) :
    (f - g) x = f x - g x := by
  change (f + -g) x = _
  rw [add_apply_up (show f.Par (-g) from p), neg_apply_up, sub_eq_add_neg]

theorem On.neg_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (-f) X Y) := ⟨hf.src,hf.tgt⟩

theorem add_comm_of_up (p : f.Par g) : f + g = g + f :=
  ext_up p.src p.tgt fun x => by rw [add_apply_up p, add_apply_up p.symm_up, add_comm]

theorem add_assoc_of_up (p : f.Par g) (q : g.Par h) :
    f + g + h = f + (g + h) :=
  ext_up rfl rfl fun x => by
    simp [p.src,p.tgt,q.src,q.tgt,add_assoc]

theorem add_zero_arr_up (f : C.Arr) (X Y : C.Ob) : f + X.zero Y = f := by
  refine ext_up rfl rfl fun x => ?_
  change f x + f.tgt.id ((X.zero Y) _) = _
  simp

theorem add_neg_arr_up (f : C.Arr) : f + -f = f.src.zero f.tgt :=
  ext_up rfl rfl fun _ => by simp

@[simp] theorem neg_comp_up (f g : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (-f) g) = -((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g)) := rfl

@[simp] theorem comp_neg_up (f g : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (-g)) = -((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g)) :=
  ext_up rfl rfl fun x => map_neg f.run (g x)

theorem comp_add_up (h : C.Arr) (p : f.Par g) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h (f + g)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h f) + (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g) := by
  refine ext_up rfl rfl fun x => ?_
  simp [p.src,p.tgt]

theorem add_comp_up (p : f.Par g) (h : C.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f + g) h) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f h) + (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g h) := by
  refine ext_up rfl rfl fun x => ?_
  simp [p.src,p.tgt]

theorem mem_map_up :
    y ∈ f.map U ↔ ∃ x ∈ U, f x = y := Iff.rfl

theorem mem_map_of_mem_up (f : C.Arr) (hx : x ∈ U) :
    f x ∈ f.map U := mem_map_up.mpr ⟨x,hx,rfl⟩

theorem mem_map' :
    y ∈ f.map U ↔ ∃ x ∈ f.src.full, x ∈ U ∧ f x = y := by
  rw [mem_map_up]
  refine ⟨?_, by rintro ⟨x,_,hu,e⟩; exact ⟨x,hu,e⟩⟩
  rintro ⟨x,hu,rfl⟩
  exact ⟨_, f.src.id_mem_up x, f.src.id_mem_of_mem_up hu, f.apply_id_up rfl _⟩

theorem mem_comap_up :
    x ∈ f.comap U ↔ x ∈ f.src.full ∧ f x ∈ U := Iff.rfl

theorem map_le_iff_up :
    f.map U ≤ V ↔ ∀ x ∈ U, f x ∈ V :=
  ⟨fun h _ hx => h (f.mem_map_of_mem_up hx), by
   intro h y hy; obtain ⟨x,hx,rfl⟩ := mem_map_up.mp hy; exact h _ hx⟩

theorem map_le_full_up (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full :=
  map_le_iff_up.mpr fun x _ => f.apply_mem_up x

theorem comap_le_full_up (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => hx.1

theorem map_mono_up (f : C.Arr) (h : U ≤ V) : f.map U ≤ f.map V :=
  map_le_iff_up.mpr fun _ hx => f.mem_map_of_mem_up (h hx)

theorem comap_mono_up (f : C.Arr) (h : U ≤ V) : f.comap U ≤ f.comap V :=
  fun _ hx => ⟨hx.1,h hx.2⟩

theorem map_le_iff_le_comap_up (hu : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  rw [map_le_iff_up]
  exact ⟨fun h _ hx => ⟨hu hx,h _ hx⟩, fun h _ hx => (h hx).2⟩

theorem mem_ker_up :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f x = 0 := Iff.rfl

theorem mem_im_up :
    y ∈ f.im ↔ ∃ x ∈ f.src.full, f x = y := Iff.rfl

theorem ker_le_full_up (f : C.Arr) : f.ker ≤ f.src.full := f.comap_le_full_up _
theorem im_le_full_up (f : C.Arr) : f.im ≤ f.tgt.full := f.map_le_full_up _

theorem apply_mem_im_up (f : C.Arr) (x : C.El) : f x ∈ f.im :=
  mem_im_up.mpr ⟨_, f.src.id_mem_up x, f.apply_id_up rfl _⟩

theorem map_le_im_up (f : C.Arr) (U : C.Cut) : f.map U ≤ f.im :=
  map_le_iff_up.mpr fun x _ => f.apply_mem_im_up x

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Arr

section P01Cut

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {x y z : C.El}

namespace Cut

instance instIsModularLattice_up : IsModularLattice C.Cut where
  sup_inf_le_assoc_of_le := by
    intro U V W h x hx
    obtain ⟨hx, hxW⟩ := mem_inf_up.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup_up.mp hx
    refine add_mem_sup_up hy ⟨hz, ?_⟩
    simpa using W.sub_mem_up hxW (h hy)

theorem sum_mem_up {ι : Type*} (U : C.Cut) {s : Finset ι} {a : ι → C.El}
    (h : ∀ i ∈ s, a i ∈ U) : ∑ i ∈ s, a i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact U.zero_mem_up
  | @insert i s hn ih =>
    rw [Finset.sum_insert hn]
    exact U.add_mem_up (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sup_inf_full_distrib_up (U V : C.Cut) (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = (U ⊓ X.full) ⊔ (V ⊓ X.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup_up.mp hx.1
    rw [← Ob.id_apply_up hx.2, map_add]
    exact add_mem_sup_up ⟨X.id_mem_of_mem_up hy, X.id_mem_up y⟩ ⟨X.id_mem_of_mem_up hz, X.id_mem_up z⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

theorem finset_sup_inf_full_distrib_up {ι : Type*} (s : Finset ι) (U : ι → C.Cut) (X : C.Ob) :
    s.sup U ⊓ X.full = s.sup (fun i => U i ⊓ X.full) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, sup_inf_full_distrib_up, ih]

theorem le_of_inf_full_le_up (h : ∀ X : C.Ob, U ⊓ X.full ≤ V) : U ≤ V := by
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  intro x hx
  rw [← hs x hx]
  exact V.sum_mem_up fun X _ => h X ⟨X.id_mem_of_mem_up hx, X.id_mem_up x⟩

theorem le_iff_inf_full_le_up :
    U ≤ V ↔ ∀ X : C.Ob, U ⊓ X.full ≤ V ⊓ X.full :=
  ⟨fun h _ => inf_le_inf_right _ h, fun h => le_of_inf_full_le_up fun X => (h X).trans inf_le_left⟩

theorem eq_of_inf_full_eq_up (h : ∀ X : C.Ob, U ⊓ X.full = V ⊓ X.full) : U = V :=
  le_antisymm (le_iff_inf_full_le_up.mpr fun X => (h X).le)
    (le_iff_inf_full_le_up.mpr fun X => (h X).ge)

theorem exists_support_up (U : C.Cut) :
    ∃ s : Finset C.Ob, ∀ X, X ∈ s ↔ U ⊓ X.full ≠ ⊥ := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.filter fun X => U ⊓ X.full ≠ ⊥, fun X => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  by_contra hn
  apply h
  apply bot_unique
  intro x hx
  rw [← hs x hx.1]
  exact mem_bot_up.mpr (Finset.sum_eq_zero fun Y hY =>
    Ob.id_apply_of_ne_up (X := Y) (Y := X) (by rintro rfl; contradiction) hx.2)

def support_up (U : C.Cut) : Finset C.Ob := (exists_support_up U).choose

theorem mem_support_up : X ∈ U.support_up ↔ U ⊓ X.full ≠ ⊥ :=
  (exists_support_up U).choose_spec X

theorem not_mem_support_up : X ∉ U.support_up ↔ U ⊓ X.full = ⊥ := by
  rw [mem_support_up, not_ne_iff]

theorem support_mono_up (h : U ≤ V) : U.support_up ⊆ V.support_up := by
  intro X
  rw [mem_support_up, mem_support_up]
  exact fun hu hv => hu <| bot_unique ((inf_le_inf_right _ h).trans hv.le)

@[simp] theorem support_bot_up : (⊥ : C.Cut).support_up = ∅ := by
  ext X; simp [mem_support_up]

@[simp] theorem support_sup_up [DecidableEq C.Ob] (U V : C.Cut) :
    (U ⊔ V).support_up = U.support_up ∪ V.support_up := by
  ext X
  rw [Finset.mem_union, mem_support_up, mem_support_up, mem_support_up,
      sup_inf_full_distrib_up, Ne, sup_eq_bot_iff, not_and_or]

theorem inf_full_ne_up (h : U ≤ X.full) (hne : X ≠ Y) : U ⊓ Y.full = ⊥ :=
  bot_unique ((X.full_disjoint_up hne) (inf_le_left.trans h) inf_le_right)

theorem support_singleton_up (h : U ≤ X.full) : U.support_up ⊆ {X} := by
  intro Y hY
  rw [Finset.mem_singleton]
  by_contra hne
  exact mem_support_up.mp hY (inf_full_ne_up h (Ne.symm hne))

theorem sup_inf_full_of_subset_up {s : Finset C.Ob} (h : U.support_up ⊆ s) :
    (s.sup fun X => U ⊓ X.full) = U := by
  apply le_antisymm
  · exact Finset.sup_le fun _ _ => inf_le_left
  · apply le_of_inf_full_le_up
    intro X
    by_cases hx : X ∈ U.support_up
    · exact Finset.le_sup (f := fun X => U ⊓ X.full) (h hx)
    · rw [not_mem_support_up.mp hx]; exact bot_le

theorem sup_inf_full_up (U : C.Cut) :
    (U.support_up.sup fun X => U ⊓ X.full) = U :=
  sup_inf_full_of_subset_up (fun _ => id)

theorem induction_sup_up {P : C.Cut → Prop} (single : ∀ (X : C.Ob) U, U ≤ X.full → P U)
    (sup : ∀ U V, P U → P V → P (U ⊔ V)) (U : C.Cut) : P U := by
  classical
  rw [← U.sup_inf_full_up]
  induction U.support_up using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact single 0 ⊥ bot_le
  | insert X s h ih =>
    rw [Finset.sup_insert]
    exact sup _ _ (single X _ inf_le_right) ih

section

variable {L : Type*} [SemilatticeSup L] [OrderBot L]
variable (f : C.Ob → C.Cut → L)

def extend_up (U : C.Cut) : L :=
  U.support_up.sup fun X => f X (U ⊓ X.full)

@[simp] theorem extend_bot_up : extend_up f ⊥ = ⊥ := by rw [extend_up, support_bot_up, Finset.sup_empty]

variable (h : ∀ X, f X ⊥ = ⊥)
include h

theorem extend_le_up {l : L} :
    extend_up f U ≤ l ↔ ∀ X, f X (U ⊓ X.full) ≤ l := by
  rw [extend_up, Finset.sup_le_iff]
  refine ⟨fun h' X => ?_, fun h' X _ => h' X⟩
  by_cases hx : X ∈ U.support_up
  · exact h' X hx
  rw [not_mem_support_up.mp hx, h]; exact bot_le

theorem extend_single_up (hu : U ≤ X.full) :
    extend_up f U = f X U := by
  apply le_antisymm
  · rw [extend_le_up f h]
    intro Y
    by_cases he : X = Y
    · subst Y; rw [inf_of_le_left hu]
    · rw [inf_full_ne_up hu he, h]; exact bot_le
  · simpa only [inf_of_le_left hu] using (extend_le_up f h (U := U)).mp le_rfl X

theorem extend_sup_up
    (hm : ∀ (X : C.Ob) U V, U ≤ X.full → V ≤ X.full →
      f X (U ⊔ V) = f X U ⊔ f X V)
    (U V : C.Cut) : extend_up f (U ⊔ V) = extend_up f U ⊔ extend_up f V := by
  apply eq_of_forall_ge_iff
  intro t
  rw [sup_le_iff, extend_le_up f h, extend_le_up f h, extend_le_up f h, ← forall_and]
  apply forall_congr'
  intro X
  rw [sup_inf_full_distrib_up, hm _ _ _ inf_le_right inf_le_right, sup_le_iff]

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

theorem map_comp_up (g f : C.Arr) (U : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).map U = g.map (f.map U) := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro y
  simp only [mem_map_up,comp_apply_up]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩; exact ⟨x,hx,rfl⟩

theorem comap_comp_up (mid : f.tgt = g.src) (U : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).comap U = f.comap (g.comap U) := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro x
  rw [mem_comap_up, mem_comap_up, mem_comap_up, ← mid]
  exact ⟨fun h => ⟨h.1, f.apply_mem_up x, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem map_le_iff_inf_le_comap_up :
    f.map U ≤ V ↔ U ⊓ f.src.full ≤ f.comap V := by
  constructor
  · intro h x hx
    exact ⟨hx.2,h (mem_map_of_mem_up f hx.1)⟩
  · intro h y hy
    obtain ⟨x,hx,hx',rfl⟩ := mem_map'.mp hy
    exact (h (x := x) ⟨hx',hx⟩).2

theorem map_inf_src_up (f : C.Arr) (U : C.Cut) :
    f.map (U ⊓ f.src.full) = f.map U :=
  le_antisymm (map_mono_up f inf_le_left)
    (map_le_iff_inf_le_comap_up.mpr ((map_le_iff_le_comap_up inf_le_right).mp le_rfl))

theorem comap_inf_tgt_up (f : C.Arr) (U : C.Cut) :
    f.comap (U ⊓ f.tgt.full) = f.comap U :=
  le_antisymm (comap_mono_up f inf_le_left)
    (fun x hx => ⟨hx.1,hx.2,f.apply_mem_up x⟩)

theorem im_comp_up (g f : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).im = g.map f.im := map_comp_up ..
theorem ker_comp_up (mid : f.tgt = g.src) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).ker = f.comap g.ker :=
  comap_comp_up mid ⊥

@[simp] theorem map_bot_up (f : C.Arr) : f.map ⊥ = ⊥ :=
  bot_unique ((map_le_iff_le_comap_up bot_le).mpr bot_le)

@[simp] theorem comap_bot_up (f : C.Arr) : f.comap ⊥ = f.ker := rfl

@[simp] theorem map_full_up (h : f.src = X) : f.map X.full = f.im := h ▸ rfl

@[simp] theorem comap_full_up (h : f.tgt = X) : f.comap X.full = f.src.full :=
  le_antisymm (f.comap_le_full_up _) (fun x hx => ⟨hx,h ▸ f.apply_mem_up x⟩)

theorem map_eq_bot_iff_up (h : U ≤ f.src.full) :
    f.map U = ⊥ ↔ U ≤ f.ker :=
  (le_bot_iff.symm.trans (map_le_iff_le_comap_up h))

@[simp] theorem map_ker_up (f : C.Arr) : f.map f.ker = ⊥ :=
  (map_eq_bot_iff_up f.ker_le_full_up).mpr le_rfl

@[simp] theorem comap_im_up (f : C.Arr) : f.comap f.im = f.src.full :=
  le_antisymm (f.comap_le_full_up _) (fun x hx => ⟨hx,f.apply_mem_im_up x⟩)

theorem ker_le_comap_up (f : C.Arr) (V : C.Cut) : f.ker ≤ f.comap V :=
  f.comap_mono_up bot_le

theorem map_sup_up (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊔ V) = f.map U ⊔ f.map V := by
  apply eq_of_forall_ge_iff; intro W
  rw [sup_le_iff, map_le_iff_inf_le_comap_up, map_le_iff_inf_le_comap_up,
    map_le_iff_inf_le_comap_up, sup_inf_full_distrib_up, sup_le_iff]

theorem comap_inf_up (f : C.Arr) (U V : C.Cut) :
    f.comap (U ⊓ V) = f.comap U ⊓ f.comap V :=
  le_antisymm (le_inf (f.comap_mono_up inf_le_left) (f.comap_mono_up inf_le_right))
    (fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩)

theorem map_finset_sup_up {ι : Type*} (f : C.Arr) (s : Finset ι) (U : ι → C.Cut) :
    f.map (s.sup U) = s.sup (fun i => f.map (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, map_sup_up, ih, Finset.sup_insert]

theorem map_inf_comap_up (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro y
  rw [mem_map_up,mem_inf_up,mem_map']
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨⟨x,hx'.1,hx,rfl⟩,hx'.2⟩
  · rintro ⟨⟨x,hx,hx',rfl⟩,hy⟩
    exact ⟨x,⟨hx',hx,hy⟩,rfl⟩

theorem map_comap_up (f : C.Arr) (V : C.Cut) :
    f.map (f.comap V) = f.im ⊓ V := by
  rw [← map_full_up (f := f) rfl, ← map_inf_comap_up, inf_eq_right.mpr (f.comap_le_full_up _)]

theorem map_comap_of_le_up (h : V ≤ f.im) :
    f.map (f.comap V) = V := by rw [map_comap_up, inf_eq_right.mpr h]

theorem comap_sup_map_up (f : C.Arr) (V U : C.Cut) :
    f.comap (V ⊔ f.map U) = f.comap V ⊔ (U ⊓ f.src.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,z,hz,h⟩ := mem_sup_up.mp hx.2
    obtain ⟨w,hw,hw',rfl⟩ := mem_map'.mp hz
    refine mem_sup_up.mpr ⟨x - w, ⟨Cut.sub_mem_up _ hx.1 hw, ?_⟩, w, ⟨hw',hw⟩, sub_add_cancel ..⟩
    change f (x - w) ∈ V
    rw [map_sub, ← h, add_sub_cancel_right]
    exact hy
  · exact sup_le (f.comap_mono_up le_sup_left)
      (map_le_iff_inf_le_comap_up.mp le_sup_right)

theorem comap_map_up (f : C.Arr) (U : C.Cut) :
    f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) :=
  by simpa only [bot_sup_eq,comap_bot_up] using comap_sup_map_up f ⊥ U

theorem comap_map_of_le_up (hl : f.ker ≤ U) (hu : U ≤ f.src.full) :
    f.comap (f.map U) = U := by
  rw [comap_map_up, inf_eq_left.mpr hu, sup_eq_right.mpr hl]

theorem map_inf_up (h : f.ker ≤ V) (U : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  rw [← map_inf_comap_up, comap_map_up, sup_eq_right.mpr (le_inf h f.ker_le_full_up),
      ← inf_assoc, map_inf_src_up]

theorem comap_sup_up (h : V ≤ f.im) (U : C.Cut) :
    f.comap (U ⊔ V) = f.comap U ⊔ f.comap V := by
  calc
    _ = f.comap (U ⊔ f.map (f.comap V)) := by rw [map_comap_of_le_up h]
    _ = _ := by rw [comap_sup_map_up, inf_eq_left.mpr (f.comap_le_full_up V)]

end Arr

namespace Ob
open Cut Arr

theorem map_id_up (X : C.Ob) (U : C.Cut) : X.id.map U = U ⊓ X.full := by
  apply le_antisymm
  · exact map_le_iff_up.mpr fun x hx => ⟨X.id_mem_of_mem_up hx,X.id_mem_up x⟩
  · intro x hx; exact mem_map_up.mpr ⟨x,hx.1,id_apply_up hx.2⟩

theorem comap_id_up (X : C.Ob) (U : C.Cut) : X.id.comap U = U ⊓ X.full := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro x
  rw [mem_comap_up,mem_inf_up,src_id_up,and_comm (a := x ∈ U)]
  exact and_congr_right fun hx => by rw [id_apply_up hx]

@[simp] theorem ker_id_up (X : C.Ob) : X.id.ker = ⊥ := by
  rw [ker, comap_id_up, bot_inf_eq]

@[simp] theorem im_id_up (X : C.Ob) : X.id.im = X.full := by
  rw [im,map_id_up,src_id_up,inf_idem]

@[simp] theorem map_zero_arr_up (X Y : C.Ob) (U : C.Cut) : (X.zero Y).map U = ⊥ :=
  bot_unique (map_le_iff_up.mpr fun _ _ => mem_bot_up.mpr rfl)

@[simp] theorem comap_zero_arr_up (X Y : C.Ob) (U : C.Cut) : (X.zero Y).comap U = X.full :=
  le_antisymm (comap_le_full_up ..) (fun _ hx => ⟨hx,U.zero_mem_up⟩)

@[simp] theorem ker_zero_up (X Y : C.Ob) : (X.zero Y).ker = X.full := comap_zero_arr_up ..
@[simp] theorem im_zero_up (X Y : C.Ob) : (X.zero Y).im = ⊥ := map_zero_arr_up ..

end Ob

namespace Arr
open Cut

theorem eq_zero_iff_im_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    f = X.zero Y ↔ f.im = ⊥ := by
  constructor
  · rintro rfl; exact Ob.im_zero_up ..
  · intro h
    exact ext_up hf.src hf.tgt fun x => mem_bot_up.mp (h ▸ f.apply_mem_im_up x)

theorem eq_zero_iff_ker_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    f = X.zero Y ↔ f.ker = X.full := by
  rw [eq_zero_iff_im_up hf, im, map_eq_bot_iff_up le_rfl, ← hf.src]
  exact ⟨le_antisymm f.ker_le_full_up, fun h => h.ge⟩

theorem comp_eq_zero_iff_up (mid : f.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = f.src.zero g.tgt ↔ f.im ≤ g.ker := by
  rw [eq_zero_iff_im_up (by exact ⟨rfl,rfl⟩), im_comp_up,
      map_eq_bot_iff_up (by rw [← mid]; exact f.im_le_full_up)]

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Image

section P01Cancel

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

theorem mono_iff_up :
    f.Mono ↔ ∀ ⦃x : C.El⦄, x ∈ f.src.full → f x = 0 → x = 0 :=
  ⟨fun h _ hx e => mem_bot_up.mp (mem_of_le_up (le_of_eq h) (mem_ker_up.mpr ⟨hx,e⟩)),
   fun h => bot_unique fun _ hx => mem_bot_up.mpr (h hx.1 hx.2)⟩

theorem Mono.inj_up (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full)
    (e : f x = f y) : x = y :=
  sub_eq_zero.mp <| mono_iff_up.mp m (Cut.sub_mem_up _ hx hy) (by rw [map_sub,e,sub_self])

theorem Mono.inj_iff_up (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full) :
    f x = f y ↔ x = y :=
  ⟨m.inj_up hx hy, congrArg f.run⟩

theorem Mono.ker_up (m : f.Mono) : f.ker = ⊥ := m

theorem epi_iff_up :
    f.Epi ↔ ∀ ⦃y : C.El⦄, y ∈ f.tgt.full → ∃ x ∈ f.src.full, f x = y :=
  ⟨fun e _ hy => mem_im_up.mp (mem_of_le_up (ge_of_eq e) hy),
   fun h => le_antisymm f.im_le_full_up (fun _ hy => mem_im_up.mpr (h hy))⟩

theorem Epi.surj_up (e : f.Epi) (hy : y ∈ f.tgt.full) : ∃ x ∈ f.src.full, f x = y :=
  epi_iff_up.mp e hy

theorem Epi.im_up (e : f.Epi) : f.im = f.tgt.full := e

theorem Iso.mono_up (i : f.Iso) : f.Mono := i.1
theorem Iso.epi_up (i : f.Iso) : f.Epi := i.2

theorem Mono.cancel_up (m : h.Mono)
    (mf : f.tgt = h.src) (mg : g.tgt = h.src)
    (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g)) : f = g :=
  ext_up (by simpa only [src_comp_up] using congrArg Arr.src e) (mf.trans mg.symm)
    (fun x => m.inj_up (mf ▸ f.apply_mem_up x) (mg ▸ g.apply_mem_up x) (congr_apply_up e x))

theorem Epi.cancel_up (epi : h.Epi)
    (mf : h.tgt = f.src) (mg : h.tgt = g.src)
    (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f h) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g h)) : f = g := by
  apply ext_mem_up ⟨mf.symm.trans mg, by simpa only [tgt_comp_up] using congrArg Arr.tgt e⟩
  rw [← mf]
  intro y hy; obtain ⟨x,_,rfl⟩ := epi.surj_up hy
  exact congr_apply_up e x

theorem Mono.cancel_iff_up (m : h.Mono) (mf : f.tgt = h.src) (mg : g.tgt = h.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g) ↔ f = g := ⟨m.cancel_up mf mg, by rintro rfl; rfl⟩

theorem Epi.cancel_iff_up (epi : h.Epi) (mf : h.tgt = f.src) (mg : h.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f h) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g h) ↔ f = g := ⟨epi.cancel_up mf mg, by rintro rfl; rfl⟩

theorem ker_le_ker_comp_up (g f : C.Arr) : f.ker ≤ ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).ker := by
  intro x hx
  obtain ⟨hx,e⟩ := mem_ker_up.mp hx
  exact mem_ker_up.mpr ⟨hx, by simp [e]⟩

theorem im_comp_le_im_up (g f : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).im ≤ g.im := by
  rw [im_comp_up]; exact map_le_im_up ..

theorem Mono.of_comp_up (m : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Mono) : f.Mono :=
  bot_unique ((ker_le_ker_comp_up g f).trans m.ker_up.le)

theorem Epi.of_comp_up (e : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Epi) : g.Epi :=
  le_antisymm g.im_le_full_up (e.im_up.ge.trans (im_comp_le_im_up g f))

theorem Mono.ker_comp_up (m : g.Mono) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).ker = f.ker := by
  rw [Arr.ker_comp_up mid,m.ker_up,comap_bot_up]

theorem Epi.im_comp_up (e : f.Epi) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).im = g.im := by
  rw [Arr.im_comp_up,e.im_up,mid,map_full_up rfl]

theorem Mono.comp_up (mg : g.Mono) (mf : f.Mono) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Mono := (mg.ker_comp_up mid).trans mf

theorem Epi.comp_up (eg : g.Epi) (ef : f.Epi) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Epi := (ef.im_comp_up mid).trans eg

theorem Iso.comp_up (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).Iso :=
  ⟨ig.mono_up.comp_up i.mono_up mid,ig.epi_up.comp_up i.epi_up mid⟩

theorem Mono.comap_map_up (m : f.Mono) (h : U ≤ f.src.full) :
    f.comap (f.map U) = U := comap_map_of_le_up (m.ker_up.le.trans bot_le) h

theorem Epi.map_comap_up (e : f.Epi) (h : U ≤ f.tgt.full) :
    f.map (f.comap U) = U := map_comap_of_le_up (h.trans e.im_up.ge)

theorem Mono.map_le_map_iff_up (m : f.Mono) (h : U ≤ f.src.full) :
    f.map U ≤ f.map V ↔ U ≤ V := by
  rw [map_le_iff_le_comap_up h, Arr.comap_map_up, m.ker_up, bot_sup_eq, le_inf_iff, and_iff_left h]

theorem Epi.comap_le_comap_iff_up (e : f.Epi) (h : U ≤ f.tgt.full) :
    f.comap U ≤ f.comap V ↔ U ≤ V := by
  rw [← map_le_iff_le_comap_up (comap_le_full_up ..), e.map_comap_up h]

theorem Mono.map_inj_up (m : f.Mono) (hu : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    f.map U = f.map V ↔ U = V := by
  rw [le_antisymm_iff, m.map_le_map_iff_up hu, m.map_le_map_iff_up hv, ← le_antisymm_iff]

theorem Epi.comap_inj_up (e : f.Epi) (hu : U ≤ f.tgt.full) (hv : V ≤ f.tgt.full) :
    f.comap U = f.comap V ↔ U = V := by
  rw [le_antisymm_iff,e.comap_le_comap_iff_up hu,e.comap_le_comap_iff_up hv,← le_antisymm_iff]

theorem Mono.map_inf_up (m : f.Mono) (U V : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V :=
  Arr.map_inf_up (m.ker_up.le.trans bot_le) U

theorem Epi.comap_sup_up (e : f.Epi) (U V : C.Cut) :
    f.comap (U ⊔ V) = f.comap U ⊔ f.comap V := by
  rw [← comap_inf_tgt_up, sup_inf_full_distrib_up,
      Arr.comap_sup_up (by rw [e.im_up]; exact inf_le_right), comap_inf_tgt_up, comap_inf_tgt_up]

theorem Mono.apply_mem_map_iff_up (m : f.Mono) (hx : x ∈ f.src.full) :
    f x ∈ f.map U ↔ x ∈ U := by
  have hc := (mem_comap_up (x := x) (f := f) (U := f.map U))
  rw [Arr.comap_map_up, m.ker_up, bot_sup_eq, mem_inf_up, and_iff_left hx, and_iff_right hx] at hc
  exact hc.symm

end Arr

namespace Ob

@[simp] theorem mono_id_up (X : C.Ob) : X.id.Mono := ker_id_up X
@[simp] theorem epi_id_up (X : C.Ob) : X.id.Epi := im_id_up X
@[simp] theorem iso_id_up (X : C.Ob) : X.id.Iso := ⟨X.mono_id_up,X.epi_id_up⟩

end Ob

namespace Arr

theorem mono_of_left_inv_up (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = f.src.id) : f.Mono :=
  Mono.of_comp_up (g := g) (by rw [e]; exact Ob.mono_id_up _)

theorem epi_of_right_inv_up (e : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g) = f.tgt.id) : f.Epi :=
  Epi.of_comp_up (f := g) (by rw [e]; exact Ob.epi_id_up _)

end Arr

namespace Exact
open Arr

theorem comp (p : Exact f g) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f) = f.src.zero g.tgt :=
  (comp_eq_zero_iff_up p.mid).mpr p.eq.le

theorem apply_apply (p : Exact f g) (x : C.El) : g (f x) = 0 :=
  congr_apply_up p.comp x

theorem lift (p : Exact f g) (hy : y ∈ g.src.full) (h : g y = 0) :
    ∃ x ∈ f.src.full, f x = y :=
  mem_im_up.mp (p.eq.symm ▸ mem_ker_up.mpr ⟨hy,h⟩)

theorem of_el (mid : f.tgt = g.src)
    (zero : ∀ x ∈ f.src.full, g (f x) = 0)
    (lift : ∀ y ∈ g.src.full, g y = 0 → ∃ x ∈ f.src.full, f x = y) :
    Exact f g := by
  refine ⟨mid, Cut.ext_up fun y => ?_⟩
  rw [mem_im_up,mem_ker_up]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨mid ▸ f.apply_mem_up _, zero _ hx⟩,
         fun h => lift _ h.1 h.2⟩

theorem pre (p : Exact f g) (epi : h.Epi) (mid : h.tgt = f.src) : Exact ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f h)) g :=
  ⟨p.mid, (epi.im_comp_up mid).trans p.eq⟩

theorem post (p : Exact f g) (mono : h.Mono) (mid : g.tgt = h.src) : Exact f ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp h g)) :=
  ⟨p.mid, p.eq.trans (mono.ker_comp_up mid).symm⟩

end Exact
end Conjectures.Bsd.SeedC03.Sheet

end P01Cancel

section P01Plus

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

@[simp] theorem src_fst_up (X Y : C.Ob) : (X.fst Y).src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) := rfl
@[simp] theorem tgt_fst_up (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
@[simp] theorem src_snd_up (X Y : C.Ob) : (X.snd Y).src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) := rfl
@[simp] theorem tgt_snd_up (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
@[simp] theorem src_inl_up (X Y : C.Ob) : (X.inl Y).src = X := rfl
@[simp] theorem tgt_inl_up (X Y : C.Ob) : (X.inl Y).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) := rfl
@[simp] theorem src_inr_up (X Y : C.Ob) : (X.inr Y).src = Y := rfl
@[simp] theorem tgt_inr_up (X Y : C.Ob) : (X.inr Y).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) := rfl

variable (X Y)

theorem fst_mem_up (z : C.El) : X.fst Y z ∈ X.full := (X.fst Y).apply_mem_up _
theorem snd_mem_up (z : C.El) : X.snd Y z ∈ Y.full := (X.snd Y).apply_mem_up _

def zip_up (x y : C.El) : C.El := X.inl Y x + X.inr Y y

@[simp] theorem zip_mem_up (x y : C.El) : X.zip_up Y x y ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full :=
  Cut.add_mem_up _ ((X.inl Y).apply_mem_up _) ((X.inr Y).apply_mem_up _)

@[simp] theorem fst_zip_up (x y : C.El) : X.fst Y (X.zip_up Y x y) = X.id x := C.fst_pair _ _ _ _
@[simp] theorem snd_zip_up (x y : C.El) : X.snd Y (X.zip_up Y x y) = Y.id y := C.snd_pair _ _ _ _

@[simp] theorem zip_fst_snd_up (z : C.El) :
    X.zip_up Y (X.fst Y z) (X.snd Y z) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id z := C.pair_fst_snd _ _ _

@[simp] theorem zip_zero_right_up (x : C.El) : X.zip_up Y x 0 = X.inl Y x := by simp [zip_up]
@[simp] theorem zip_zero_left_up (y : C.El) : X.zip_up Y 0 y = X.inr Y y := by simp [zip_up]

theorem zip_zero_zero_up : X.zip_up Y 0 0 = 0 := by simp

@[simp] theorem id_zip_up (x y : C.El) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id (X.zip_up Y x y) = X.zip_up Y x y :=
  id_apply_up (zip_mem_up ..)

@[simp] theorem zip_id_left_up (x y : C.El) : X.zip_up Y (X.id x) y = X.zip_up Y x y := by
  rw [zip_up, apply_id_up (src_inl_up X Y)]; rfl
@[simp] theorem zip_id_right_up (x y : C.El) : X.zip_up Y x (Y.id y) = X.zip_up Y x y := by
  rw [zip_up, apply_id_up (src_inr_up X Y)]; rfl

theorem zip_add_up (x x' y y' : C.El) :
    X.zip_up Y (x+x') (y+y') = X.zip_up Y x y + X.zip_up Y x' y' := by
  simp only [zip_up, map_add]
  exact add_add_add_comm ..

theorem zip_neg_up (x y : C.El) : X.zip_up Y (-x) (-y) = -X.zip_up Y x y := by
  rw [zip_up, zip_up, map_neg, map_neg, neg_add]

theorem zip_sub_up (x x' y y' : C.El) :
    X.zip_up Y (x-x') (y-y') = X.zip_up Y x y - X.zip_up Y x' y' := by
  simp only [sub_eq_add_neg, zip_add_up, zip_neg_up]

@[simp] theorem fst_inl_apply_up (x : C.El) :
    X.fst Y (X.inl Y x) = X.id x := by
  rw [← zip_zero_right_up, fst_zip_up]

@[simp] theorem fst_inl_up : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) (X.inl Y)) = X.id :=
  Arr.ext_up rfl rfl (fst_inl_apply_up X Y)

@[simp] theorem fst_inr_apply_up (x : C.El) :
    X.fst Y (X.inr Y x) = 0 := by
  rw [← zip_zero_left_up, fst_zip_up, map_zero]

@[simp] theorem fst_inr_up : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) (X.inr Y)) = Y.zero X :=
  Arr.ext_up rfl rfl (fst_inr_apply_up X Y)

@[simp] theorem snd_inl_apply_up (x : C.El) :
    X.snd Y (X.inl Y x) = 0 := by
  rw [← zip_zero_right_up, snd_zip_up, map_zero]

@[simp] theorem snd_inl_up : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) (X.inl Y)) = X.zero Y :=
  Arr.ext_up rfl rfl (snd_inl_apply_up X Y)

@[simp] theorem snd_inr_apply_up (x : C.El) :
    X.snd Y (X.inr Y x) = Y.id x := by
  rw [← zip_zero_left_up, snd_zip_up]

@[simp] theorem snd_inr_up : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) (X.inr Y)) = Y.id :=
  Arr.ext_up rfl rfl (snd_inr_apply_up X Y)

variable {X Y}

theorem unzip_up (hz : z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) : X.zip_up Y (X.fst Y z) (X.snd Y z) = z := by
  rw [zip_fst_snd_up, id_apply_up hz]

theorem exists_zip_up (hz : z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip_up Y x y = z :=
  ⟨_, fst_mem_up .., _, snd_mem_up .., unzip_up hz⟩

theorem plus_ext (hx : x ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) (hy : y ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full)
    (h : X.fst Y x = X.fst Y y) (k : X.snd Y x = X.snd Y y) : x = y :=
  (unzip_up hx).symm.trans ((congrArg₂ _ h k).trans (unzip_up hy))

theorem zip_eq_iff_up (hx : x ∈ X.full) (hy : y ∈ Y.full)
    (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip_up Y x y = X.zip_up Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · simpa only [fst_zip_up, id_apply_up hx, id_apply_up hx'] using congrArg (X.fst Y).run h
    · simpa only [snd_zip_up, id_apply_up hy, id_apply_up hy'] using congrArg (X.snd Y).run h
  · rintro ⟨rfl, rfl⟩; rfl

end Ob

namespace Arr

@[simp] theorem src_pair_up (f g : C.Arr) : (f.pair g).src = f.src := rfl
@[simp] theorem tgt_pair_up (f g : C.Arr) : (f.pair g).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.tgt g.tgt) := rfl
@[simp] theorem src_copair_up (f g : C.Arr) : (f.copair g).src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src g.src) := rfl
@[simp] theorem tgt_copair_up (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl
@[simp] theorem src_plus_up (f g : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src g.src) := rfl
@[simp] theorem tgt_plus_up (f g : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.tgt g.tgt) := rfl

theorem On.pair (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g X Z)) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f.pair g) X (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus Y Z)) := ⟨hf.src, by rw [tgt_pair_up, hf.tgt, hg.tgt]⟩

theorem On.copair (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y Z)) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f.copair g) (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) Z) := ⟨by simp [hf.src, hg.src], hf.tgt⟩

theorem On.plus {W : C.Ob} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y W)) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g) (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y) (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus Z W)) := by simp [hf.src, hg.src, hf.tgt, hg.tgt]

theorem pair_apply'_up (f g : C.Arr) (x : C.El) :
    f.pair g x = f.tgt.zip_up g.tgt (f x) (g (f.src.id x)) := by
  unfold zip_up
  exact congrArg (_ + ·) (id_apply_apply_up (f := f.tgt.inr g.tgt) rfl _)

theorem pair_apply_up (h : f.src = g.src) (x : C.El) :
    f.pair g x = f.tgt.zip_up g.tgt (f x) (g x) := by
  rw [pair_apply'_up, apply_id_up h.symm]

theorem On.pair_apply (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g X Z)) (x : C.El) :
    f.pair g x = Y.zip_up Z (f x) (g x) := by
  rw [Arr.pair_apply_up (hf.src.trans hg.src.symm), hf.tgt, hg.tgt]

theorem copair_apply' (f g : C.Arr) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
  congrArg (fun t => _ + f.tgt.id (g t)) (apply_id_up (f := f.src.snd g.src) rfl z)

theorem copair_apply (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z) := by
  rw [copair_apply', id_apply_apply_up h.symm]

@[simp] theorem copair_zip (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (x y : C.El) : f.copair g (X.zip_up Y x y) = f x + g y := by
  rw [copair_apply h, hf, hg, fst_zip_up, snd_zip_up, apply_id_up hf, apply_id_up hg]

theorem plus_apply_up (f g : C.Arr) (z : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) z = f.tgt.zip_up g.tgt (f (f.src.fst g.src z)) (g (f.src.snd g.src z)) :=
  pair_apply_up (f := (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst g.src))) (g := (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (f.src.snd g.src))) rfl _

@[simp] theorem plus_zip (hf : f.src = X) (hg : g.src = Y) (x y : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.zip_up Y x y) = f.tgt.zip_up g.tgt (f x) (g y) := by
  rw [plus_apply_up, hf, hg, fst_zip_up, snd_zip_up, apply_id_up hf, apply_id_up hg]

theorem On.plus_zip {W : C.Ob} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y W)) (x y : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.zip_up Y x y) = Z.zip_up W (f x) (g y) := by
  rw [Arr.plus_zip hf.src hg.src, hf.tgt, hg.tgt]

@[simp] theorem fst_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (f.pair g x) = f x := by
  subst X Y
  simp [pair_apply'_up]

@[simp] theorem fst_comp_pair_up (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) (f.pair g)) = f :=
  Arr.ext_up rfl hf.symm (fst_comp_pair_apply hf hg)

@[simp] theorem copair_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    f.copair g (X.inl Y x) = f x := by
  subst X Y
  simp [copair_apply']

@[simp] theorem copair_inl (hf : f.src = X) (hg : g.src = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.copair g) (X.inl Y)) = f :=
  Arr.ext_up hf.symm rfl (copair_inl_apply hf hg)

@[simp] theorem fst_plus_apply_up (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) x) = f (f.src.fst g.src x) := by
  subst X Y
  simp [plus_apply_up]

@[simp] theorem fst_plus_up (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g))) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst g.src)) :=
  Arr.ext_up rfl hf.symm (fst_plus_apply_up hf hg)

@[simp] theorem plus_inl_apply_up (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.inl Y x) = f.tgt.inl g.tgt (f x) := by
  subst X Y
  simp [plus_apply_up]

@[simp] theorem plus_inl_up (hf : f.src = X) (hg : g.src = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.inl Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inl g.tgt) f) :=
  Arr.ext_up hf.symm rfl (plus_inl_apply_up hf hg)

@[simp] theorem snd_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) (x : C.El) :
    X.snd Y (f.pair g x) = g x := by
  subst X Y
  simp [pair_apply_up h]

@[simp] theorem snd_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) (f.pair g)) = g :=
  Arr.ext_up h hg.symm (snd_comp_pair_apply hf hg h)

@[simp] theorem copair_inr_apply (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x : C.El) :
    f.copair g (X.inr Y x) = g x := by
  subst X Y
  simp [copair_apply h]

@[simp] theorem copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.copair g) (X.inr Y)) = g :=
  Arr.ext_up hg.symm h (copair_inr_apply hf hg h)

@[simp] theorem snd_plus_apply_up (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.snd Y (((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) x) = g (f.src.snd g.src x) := by
  subst X Y
  simp [plus_apply_up]

@[simp] theorem snd_plus_up (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g))) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (f.src.snd g.src)) :=
  Arr.ext_up rfl hg.symm (snd_plus_apply_up hf hg)

@[simp] theorem plus_inr_apply_up (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.inr Y x) = f.tgt.inr g.tgt (g x) := by
  subst X Y
  simp [plus_apply_up]

@[simp] theorem plus_inr_up (hf : f.src = X) (hg : g.src = Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (X.inr Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inr g.tgt) g) :=
  Arr.ext_up hg.symm rfl (plus_inr_apply_up hf hg)

@[simp] theorem pair_fst_snd_id (X Y : C.Ob) : (X.fst Y).pair (X.snd Y) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id := by
  refine Arr.ext_up rfl rfl ?_
  intro z
  rw [pair_apply_up, tgt_fst_up, tgt_snd_up, zip_fst_snd_up]
  rfl

@[simp] theorem copair_inl_inr (X Y : C.Ob) : (X.inl Y).copair (X.inr Y) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id := by
  refine Arr.ext_up rfl rfl ?_
  intro z
  rw [copair_apply]
  · exact zip_fst_snd_up ..
  · rfl

theorem inl_fst_add_inr_snd (X Y : C.Ob) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.inl Y) (X.fst Y)) + (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.inr Y) (X.snd Y)) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id :=
  pair_fst_snd_id X Y

@[simp] theorem id_plus_id (X Y : C.Ob) : (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X.id Y.id) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).id := by
  refine Arr.ext_up rfl rfl ?_
  simp [plus_apply_up]

theorem pair_comp (h : f.src = g.src) (a : C.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.pair g) a) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)).pair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g a)) := by
  refine Arr.ext_up rfl rfl ?_
  intro x
  rw [comp_apply_up, pair_apply_up h, pair_apply_up] <;> rfl

theorem comp_copair (a : C.Arr) (h : f.tgt = g.tgt) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp a (f.copair g)) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp a f)).copair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp a g)) := by
  refine Arr.ext_up rfl rfl ?_
  intro x
  rw [comp_apply_up, copair_apply h, copair_apply, map_add] <;> rfl

@[simp] theorem plus_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) (a.pair b)) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)).pair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g b)) := by
  refine Arr.ext_up rfl rfl ?_
  intro x
  rw [comp_apply_up, pair_apply'_up, pair_apply'_up, plus_zip ha.symm hb.symm]
  rfl

@[simp] theorem copair_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.copair g) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b))) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)).copair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g b)) := by
  refine Arr.ext_up rfl rfl ?_
  intro x
  rw [comp_apply_up, copair_apply', copair_apply',
    fst_plus_apply_up ha hb, snd_plus_apply_up ha hb]
  rfl

@[simp] theorem plus_comp_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b))) = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)) ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g b))) := by
  refine Arr.ext_up rfl rfl ?_
  intro x
  rw [comp_apply_up, plus_apply_up ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a)), plus_apply_up a, plus_zip ha.symm hb.symm]
  rfl

theorem copair_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.copair g) (a.pair b)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f a) + (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g b) := by
  refine Arr.ext_up rfl rfl ?_
  intro x
  rw [comp_apply_up, copair_apply', pair_apply'_up, ha, hb, fst_zip_up, snd_zip_up,
    apply_id_up rfl, apply_id_up rfl]
  rfl

@[simp] theorem pair_eta (h : f.tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) f)).pair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) f)) = f := by
  rw [← pair_comp, pair_fst_snd_id, id_comp_up h]
  rfl

@[simp] theorem copair_eta (h : f.src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.inl Y))).copair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.inr Y))) = f := by
  rw [← comp_copair, copair_inl_inr, comp_id_up h]
  rfl

theorem tgt_plus_ext (hf : f.tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) (hg : g.tgt = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y))
    (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.fst Y) g)) (k : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.snd Y) g)) : f = g :=
  (pair_eta hf).symm.trans ((congrArg₂ _ h k).trans (pair_eta hg))

theorem src_plus_ext (hf : f.src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)) (hg : g.src = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y))
    (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.inl Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (X.inl Y))) (k : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.inr Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (X.inr Y))) : f = g :=
  (copair_eta hf).symm.trans ((congrArg₂ _ h k).trans (copair_eta hg))

theorem plus_eq_pair (f g : C.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst g.src))).pair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g (f.src.snd g.src))) := rfl

theorem plus_eq_copair (f g : C.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g) = ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inl g.tgt) f)).copair ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inr g.tgt) g)) := rfl

theorem pair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.pair (X.zero Y) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.inl Y) f) := by
  refine Arr.ext_up rfl rfl ?_
  simp [pair_apply'_up]

theorem pair_zero_left (Y : C.Ob) (h : f.src = X) :
    (X.zero Y).pair f = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (Y.inr f.tgt) f) := by
  refine Arr.ext_up h.symm rfl ?_
  simp [pair_apply'_up, h]

theorem copair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.copair (X.zero Y) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.fst X)) := by
  refine Arr.ext_up rfl rfl ?_
  simp [copair_apply']

theorem copair_zero_left (X : C.Ob) (h : f.tgt = Y) :
    (X.zero Y).copair f = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.snd f.src)) := by
  refine Arr.ext_up rfl h.symm ?_
  simp [copair_apply', h]

@[simp] theorem pair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).pair (Z.zero W) = X.zero ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus Y W)) := by simp [pair_zero_right]

@[simp] theorem copair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).copair (Z.zero W) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Z)).zero Y := by simp [copair_zero_right]

@[simp] theorem zero_plus_zero (X Y Z W : C.Ob) :
    (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (X.zero Y) (Z.zero W)) = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Z)).zero ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus Y W)) := by simp [plus_eq_pair]

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Plus

section P01Graph

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

theorem Cut.le_of_zip (hu : U ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip_up Y x y ∈ U → X.zip_up Y x y ∈ V) : U ≤ V := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip_up (hu hz)
  exact h _ hx _ hy hz

theorem Cut.ext_zip_up (hu : U ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) (hv : V ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip_up Y x y ∈ U ↔ X.zip_up Y x y ∈ V) : U = V :=
  le_antisymm (le_of_zip hu fun _ hx _ hy => (h _ hx _ hy).mp)
    (le_of_zip hv fun _ hx _ hy => (h _ hx _ hy).mpr)

namespace Arr

theorem mem_graph_up : z ∈ f.graph ↔ z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src f.tgt)).full ∧
    f (f.src.fst f.tgt z) = f.src.snd f.tgt z := by
  change (∃ x ∈ f.src.full, f.src.id.pair f x = z) ↔ _
  constructor
  · rintro ⟨x, _, rfl⟩
    rw [pair_apply_up (f := f.src.id) (g := f) rfl, tgt_id_up, Ob.zip_id_left_up]
    exact ⟨Ob.zip_mem_up _ _ _ _, by rw [Ob.fst_zip_up, Ob.snd_zip_up, apply_id_up (f := f) rfl, id_apply_apply_up (f := f) rfl]⟩
  · rintro ⟨hz, he⟩
    refine ⟨_, fst_mem_up _ f.tgt z, ?_⟩
    rw [pair_apply_up, he, tgt_id_up, zip_id_left_up, unzip_up hz]
    rfl

theorem On.mem_graph_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : z ∈ f.graph ↔ z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full ∧
    f (X.fst Y z) = X.snd Y z := by rw [Arr.mem_graph_up, hf.src, hf.tgt]

theorem graph_le_full_up (f : C.Arr) : f.graph ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f.src f.tgt)).full :=
  fun _ hz => (mem_graph_up.mp hz).1

theorem On.graph_le_full_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : f.graph ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full := by
  rw [← hf.src, ← hf.tgt]
  exact f.graph_le_full_up

theorem On.zip_mem_graph_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hy : y ∈ Y.full) :
    X.zip_up Y x y ∈ f.graph ↔ f x = y := by
  rw [hf.mem_graph_up, and_iff_right (zip_mem_up ..), fst_zip_up, snd_zip_up, apply_id_up hf.src,
    id_apply_up hy]

theorem zip_mem_graph_up (hy : y ∈ f.tgt.full) :
    f.src.zip_up f.tgt x y ∈ f.graph ↔ f x = y := f.on_self_up.zip_mem_graph_up hy

theorem On.mem_graph_apply_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (x : C.El) : X.zip_up Y x (f x) ∈ f.graph :=
  (hf.zip_mem_graph_up (hf.apply_mem_up _)).mpr rfl

@[simp] theorem mem_graph_apply_up (f : C.Arr) (x : C.El) :
    f.src.zip_up f.tgt x (f x) ∈ f.graph := f.on_self_up.mem_graph_apply_up x

theorem graph_le_iff_up (h : f.Par g) : f.graph ≤ g.graph ↔ f = g := by
  constructor
  · intro hle
    exact ext_up h.src h.tgt fun x =>
      ((zip_mem_graph_up (On.apply_mem_up h x)).mp (hle (On.mem_graph_apply_up h x))).symm
  · rintro rfl; exact le_rfl

theorem graph_inj_up (h : f.Par g) : f.graph = g.graph ↔ f = g :=
  ⟨fun he => (graph_le_iff_up h).mp he.le, congrArg _⟩

end Arr
namespace Ob

theorem exists_arr_up (X Y : C.Ob) (hu : U ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip_up Y x y ∈ U) :
    ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip_up Y x y ∈ U := by
    simpa only [zip_id_left_up] using hg _ (X.id_mem_up x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip_up Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip_up Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem_up _) (by simp)
    map_add' := fun x x' => uniq (Cut.add_mem_up _ (mem x) (mem x')) (by
      rw [zip_add_up]
      exact U.add_mem_up (zipval x) (zipval x'))
  }

  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro x
      exact uniq (x := X.id x) (mem x) (by rw [zip_id_left_up]; exact zipval x)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip_up Y x (val x) = z) ↔ z ∈ U
        constructor
        · rintro ⟨x, _, rfl⟩
          exact zipval x
        · intro hz
          obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip_up (hu hz)
          exact ⟨x, hx, by rw [uniq hy hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y) := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip_up hf.graph_le_full_up hu ?_⟩
  intro x _ y hy
  rw [hf.zip_mem_graph_up hy]
  exact ⟨fun e => e ▸ zipval x, uniq hy⟩

structure IsGraph_up (X Y : C.Ob) (U : C.Cut) : Prop where
  le_full : U ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full
  total : (X.fst Y).map U = X.full
  single : (X.inr Y).comap U = ⊥

theorem IsGraph_up.exists_unique (h : X.IsGraph_up Y U) (hx : x ∈ X.full) :
    ∃! y, y ∈ Y.full ∧ X.zip_up Y x y ∈ U := by
  have : x ∈ (X.fst Y).map U := h.total.symm ▸ hx
  obtain ⟨z, hz, rfl⟩ := this
  have hzip : X.zip_up Y (X.fst Y z) (X.snd Y z) ∈ U := by
    rw [unzip_up (h.le_full hz)]
    exact hz
  refine ⟨_, ⟨snd_mem_up X Y z, hzip⟩, ?_⟩
  rintro y ⟨hy, hzip'⟩
  have hsub := U.sub_mem_up hzip' hzip
  rw [← zip_sub_up, sub_self, zip_zero_left_up] at hsub
  have : y - X.snd Y z ∈ (X.inr Y).comap U :=
    ⟨Cut.sub_mem_up Y.full hy (snd_mem_up X Y z), hsub⟩
  rwa [h.single, Cut.mem_bot_up, sub_eq_zero] at this

theorem IsGraph_up.exists_arr (h : X.IsGraph_up Y U) : ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ f.graph = U :=
  Ob.exists_arr_up X Y h.le_full fun _ hx => h.exists_unique hx

end Ob
namespace Arr

theorem On.isGraph_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : X.IsGraph_up Y f.graph := by
  refine ⟨hf.graph_le_full_up, le_antisymm ?_ ?_, le_bot_iff.mp ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact fst_mem_up X Y z
  · intro x hx
    exact ⟨_, hf.mem_graph_apply_up x, by rw [fst_zip_up, id_apply_up hx]⟩
  · intro y hy
    have hz : X.inr Y y ∈ f.graph := hy.2
    rw [← zip_zero_left_up, hf.zip_mem_graph_up hy.1, map_zero] at hz
    exact hz.symm

theorem isGraph_up (f : C.Arr) : f.src.IsGraph_up f.tgt f.graph := f.on_self_up.isGraph_up

end Arr

theorem Ob.isGraph_iff_up : X.IsGraph_up Y U ↔ ∃ f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ f.graph = U := by
  refine ⟨IsGraph_up.exists_arr, ?_⟩
  rintro ⟨f, hf, rfl⟩
  exact hf.isGraph_up

namespace Ob

open scoped Classical in

def ofGraph_up (X Y : C.Ob) (U : C.Cut) : C.Arr :=
  if h : X.IsGraph_up Y U then h.exists_arr.choose else X.zero Y

theorem on_ofGraph_up (X Y : C.Ob) (U : C.Cut) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.ofGraph_up Y U) X Y) := by
  unfold ofGraph_up
  split
  · rename_i h; exact h.exists_arr.choose_spec.1
  · exact ⟨rfl, rfl⟩

@[simp] theorem src_ofGraph_up (X Y : C.Ob) (U : C.Cut) : (X.ofGraph_up Y U).src = X :=
  (on_ofGraph_up ..).src

@[simp] theorem tgt_ofGraph_up (X Y : C.Ob) (U : C.Cut) : (X.ofGraph_up Y U).tgt = Y :=
  (on_ofGraph_up ..).tgt

theorem graph_ofGraph_up (h : X.IsGraph_up Y U) : (X.ofGraph_up Y U).graph = U := by
  rw [ofGraph_up, dite_eq_left h]
  exact h.exists_arr.choose_spec.2

@[simp] theorem ofGraph_graph_up (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) : X.ofGraph_up Y f.graph = f :=
  (graph_inj_up ((on_ofGraph_up ..).par_up hf)).mp (graph_ofGraph_up hf.isGraph_up)

theorem ofGraph_apply_up (h : X.IsGraph_up Y U) (hy : y ∈ Y.full) :
    X.ofGraph_up Y U x = y ↔ X.zip_up Y x y ∈ U := by
  rw [← (on_ofGraph_up X Y U).zip_mem_graph_up hy, graph_ofGraph_up h]

end Ob
end Conjectures.Bsd.SeedC03.Sheet

end P01Graph

section P01Box

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

theorem mem_box_iff_exists_up : z ∈ X.box Y U V ↔ ∃ x ∈ U, ∃ y ∈ V, X.zip_up Y x y = z := by
  rw [box, Cut.mem_sup_up]
  simp only [mem_map_up]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

theorem zip_mem_box_of_mem_up (X Y : C.Ob) (hx : x ∈ U) (hy : y ∈ V) :
    X.zip_up Y x y ∈ X.box Y U V :=
  mem_box_iff_exists_up.mpr ⟨x, hx, y, hy, rfl⟩

theorem mem_box_up : z ∈ X.box Y U V ↔ z ∈ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full ∧ X.fst Y z ∈ U ∧ X.snd Y z ∈ V := by
  constructor
  · rw [mem_box_iff_exists_up]
    rintro ⟨x, hx, y, hy, rfl⟩
    rw [fst_zip_up, snd_zip_up]
    exact ⟨zip_mem_up .., X.id_mem_of_mem_up hx, Y.id_mem_of_mem_up hy⟩
  · rintro ⟨hz, hx, hy⟩
    exact mem_box_iff_exists_up.mpr ⟨_, hx, _, hy, unzip_up hz⟩

theorem zip_mem_box_up (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip_up Y x y ∈ X.box Y U V ↔ x ∈ U ∧ y ∈ V := by
  rw [mem_box_up, and_iff_right (zip_mem_up ..), fst_zip_up, snd_zip_up, id_apply_up hx, id_apply_up hy]

variable (X Y)

theorem box_le_full_up (U V : C.Cut) : X.box Y U V ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full :=
  fun _ h => (mem_box_up.mp h).1

theorem box_eq_up (U V : C.Cut) :
    X.box Y U V = (X.fst Y).comap U ⊓ (X.snd Y).comap V := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro z
  rw [mem_box_up, Cut.mem_inf_up, mem_comap_up, mem_comap_up, src_fst_up, src_snd_up,
    and_and_and_comm, and_self]

theorem box_mono_up {U' V' : C.Cut} (hu : U ≤ U') (hv : V ≤ V') :
    X.box Y U V ≤ X.box Y U' V' :=
  sup_le_sup (map_mono_up _ hu) (map_mono_up _ hv)

theorem box_inf_up (U U' V V' : C.Cut) :
    X.box Y (U ⊓ U') (V ⊓ V') = X.box Y U V ⊓ X.box Y U' V' := by
  simp only [box_eq_up, comap_inf_up]
  exact inf_inf_inf_comm ..

theorem box_sup_up (U U' V V' : C.Cut) :
    X.box Y (U ⊔ U') (V ⊔ V') = X.box Y U V ⊔ X.box Y U' V' := by
  simp only [box, map_sup_up]
  exact sup_sup_sup_comm ..

@[simp] theorem box_bot_bot_up : X.box Y ⊥ ⊥ = ⊥ := by simp [box]

@[simp] theorem box_full_full_up : X.box Y X.full Y.full = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full := by
  rw [box_eq_up, Arr.comap_full_up (f := X.fst Y) (X := X) rfl, Arr.comap_full_up (f := X.snd Y) (X := Y) rfl]
  exact inf_idem _

theorem box_bot_right_up (U : C.Cut) : X.box Y U ⊥ = (X.inl Y).map U := by simp [box]
theorem box_bot_left_up (V : C.Cut) : X.box Y ⊥ V = (X.inr Y).map V := by simp [box]

theorem box_full_right_up (U : C.Cut) : X.box Y U Y.full = (X.fst Y).comap U := by
  rw [box_eq_up, comap_full_up, src_snd_up, inf_eq_left]
  · exact comap_le_full_up (X.fst Y) _
  · rfl

theorem box_full_left_up (V : C.Cut) : X.box Y X.full V = (X.snd Y).comap V := by
  rw [box_eq_up, comap_full_up, src_fst_up, inf_eq_right]
  · exact comap_le_full_up (X.snd Y) _
  · rfl

theorem box_inf_full_left (U V : C.Cut) :
    X.box Y (U ⊓ X.full) V = X.box Y U V := by
  erw [box, box, map_inf_src_up (X.inl Y)]

theorem map_fst_box (U V : C.Cut) :
    (X.fst Y).map (X.box Y U V) = U ⊓ X.full := by
  simp [box, map_sup_up, ← map_comp_up, map_id_up]

theorem comap_inl_box (U V : C.Cut) :
    (X.inl Y).comap (X.box Y U V) = U ⊓ X.full := by
  rw [box_eq_up, comap_inf_up, ← comap_comp_up, ← comap_comp_up, fst_inl_up, snd_inl_up,
    comap_id_up, comap_zero_arr_up, inf_eq_left.mpr inf_le_right] <;> rfl

@[simp] theorem mono_inl_up : (X.inl Y).Mono := mono_of_left_inv_up (fst_inl_up ..)
@[simp] theorem epi_fst_up : (X.fst Y).Epi := epi_of_right_inv_up (fst_inl_up ..)

@[simp] theorem ker_inl : (X.inl Y).ker = ⊥ := mono_inl_up X Y
@[simp] theorem im_fst : (X.fst Y).im = X.full := epi_fst_up X Y

theorem box_inf_full_right (U V : C.Cut) :
    X.box Y U (V ⊓ Y.full) = X.box Y U V := by
  erw [box, box, map_inf_src_up (X.inr Y)]

theorem map_snd_box (U V : C.Cut) :
    (X.snd Y).map (X.box Y U V) = V ⊓ Y.full := by
  simp [box, map_sup_up, ← map_comp_up, map_id_up]

theorem comap_inr_box (U V : C.Cut) :
    (X.inr Y).comap (X.box Y U V) = V ⊓ Y.full := by
  rw [box_eq_up, comap_inf_up, ← comap_comp_up, ← comap_comp_up, snd_inr_up, fst_inr_up,
    comap_id_up, comap_zero_arr_up, inf_eq_right.mpr inf_le_right] <;> rfl

@[simp] theorem mono_inr_up : (X.inr Y).Mono := mono_of_left_inv_up (snd_inr_up ..)
@[simp] theorem epi_snd_up : (X.snd Y).Epi := epi_of_right_inv_up (snd_inr_up ..)

@[simp] theorem ker_inr : (X.inr Y).ker = ⊥ := mono_inr_up X Y
@[simp] theorem im_snd : (X.snd Y).im = Y.full := epi_snd_up X Y

theorem im_inl_up : (X.inl Y).im = X.box Y X.full ⊥ := (box_bot_right_up ..).symm
theorem ker_snd_up : (X.snd Y).ker = X.box Y X.full ⊥ := (box_full_left_up ..).symm

theorem shortExact_inl_snd_up : ShortExact (X.inl Y) (X.snd Y) where
  mid := rfl
  eq := (im_inl_up ..).trans (ker_snd_up ..).symm
  mono := mono_inl_up ..
  epi := epi_snd_up ..

theorem im_inr_up : (X.inr Y).im = X.box Y ⊥ Y.full := (box_bot_left_up ..).symm
theorem ker_fst_up : (X.fst Y).ker = X.box Y ⊥ Y.full := (box_full_right_up ..).symm

theorem shortExact_inr_fst_up : ShortExact (X.inr Y) (X.fst Y) where
  mid := rfl
  eq := (im_inr_up ..).trans (ker_fst_up ..).symm
  mono := mono_inr_up ..
  epi := epi_fst_up ..

theorem disjoint_im_inl_inr_up : Disjoint (X.inl Y).im (X.inr Y).im := by
  rw [disjoint_iff, im_inl_up, im_inr_up, ← box_inf_up]
  simp

theorem sup_im_inl_inr_up : (X.inl Y).im ⊔ (X.inr Y).im = ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full :=
  box_full_full_up ..

variable {X Y}

theorem le_box_iff {W : C.Cut} (hw : W ≤ ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus X Y)).full) :
    W ≤ X.box Y U V ↔ (X.fst Y).map W ≤ U ∧ (X.snd Y).map W ≤ V := by
  rw [box_eq_up, le_inf_iff, map_le_iff_le_comap_up, map_le_iff_le_comap_up] <;> exact hw

theorem box_le_iff {W : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ W ↔ U ≤ (X.inl Y).comap W ∧ V ≤ (X.inr Y).comap W := by
  rw [box, sup_le_iff, map_le_iff_le_comap_up, map_le_iff_le_comap_up]
  · exact hv
  · exact hu

theorem box_le_box_iff {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ X.box Y W T ↔ U ≤ W ∧ V ≤ T := by
  rw [le_box_iff (box_le_full_up ..), map_fst_box, map_snd_box,
    inf_eq_left.mpr hu, inf_eq_left.mpr hv]

theorem box_inj {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ X.full) (ht : T ≤ Y.full) :
    X.box Y U V = X.box Y W T ↔ U = W ∧ V = T := by
  rw [le_antisymm_iff, box_le_box_iff hu hv, box_le_box_iff hw ht,
    and_and_and_comm, ← le_antisymm_iff, ← le_antisymm_iff]

end Ob

namespace Arr

theorem comap_pair_box (hf : f.tgt = X) (hg : g.tgt = Y) (h : f.src = g.src)
    (U V : C.Cut) :
    (f.pair g).comap (X.box Y U V) = f.comap U ⊓ g.comap V := by
  subst X Y
  rw [box_eq_up, comap_inf_up, ← comap_comp_up, ← comap_comp_up, fst_comp_pair_up, snd_comp_pair]
  all_goals first | assumption | rfl

theorem ker_pair_up (h : f.src = g.src) : (f.pair g).ker = f.ker ⊓ g.ker := by
  simpa using comap_pair_box rfl rfl h ⊥ ⊥

theorem map_copair_box (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (U V : C.Cut) :
    (f.copair g).map (X.box Y U V) = f.map U ⊔ g.map V := by
  rw [box, map_sup_up, ← map_comp_up, ← map_comp_up, copair_inl hf hg, copair_inr hf hg h]

theorem im_copair (h : f.tgt = g.tgt) : (f.copair g).im = f.im ⊔ g.im := by
  rw [im, src_copair_up, ← box_full_full_up, map_copair_box rfl rfl h]
  rfl

theorem map_plus_box_up (hf : f.src = X) (hg : g.src = Y) (U V : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).map (X.box Y U V) = f.tgt.box g.tgt (f.map U) (g.map V) := by
  rw [box, map_sup_up, ← map_comp_up, ← map_comp_up, plus_inl_up hf hg, plus_inr_up hf hg,
    map_comp_up, map_comp_up, box]

theorem comap_plus_box_up (hf : f.tgt = X) (hg : g.tgt = Y) (U V : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).comap (X.box Y U V) = f.src.box g.src (f.comap U) (g.comap V) := by
  subst X Y
  rw [box_eq_up, comap_inf_up, ← comap_comp_up, ← comap_comp_up, fst_plus_up, snd_plus_up,
    comap_comp_up, comap_comp_up, box_eq_up] <;> rfl

theorem On.map_plus_box {W : C.Ob} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y W)) (U V : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).map (X.box Y U V) = Z.box W (f.map U) (g.map V) := by
  rw [Arr.map_plus_box_up hf.src hg.src, hf.tgt, hg.tgt]

theorem On.comap_plus_box {W : C.Ob} (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Z)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y W)) (U V : C.Cut) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).comap (Z.box W U V) = X.box Y (f.comap U) (g.comap V) := by
  rw [Arr.comap_plus_box_up hf.tgt hg.tgt, hf.src, hg.src]

theorem im_plus_up (f g : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).im = f.tgt.box g.tgt f.im g.im := by
  rw [im, src_plus_up, ← box_full_full_up, map_plus_box_up rfl rfl]
  rfl

theorem ker_plus_up (f g : C.Arr) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).ker = f.src.box g.src f.ker g.ker := by
  rw [ker, ← box_bot_bot_up f.tgt g.tgt, comap_plus_box_up rfl rfl]
  rfl

@[simp] theorem mono_plus : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Mono ↔ f.Mono ∧ g.Mono := by
  rw [Mono, ker_plus_up, ← box_bot_bot_up f.src g.src,
    box_inj f.ker_le_full_up g.ker_le_full_up bot_le bot_le]
  rfl

@[simp] theorem epi_plus : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Epi ↔ f.Epi ∧ g.Epi := by
  rw [Epi, im_plus_up, tgt_plus_up, ← box_full_full_up,
    box_inj f.im_le_full_up g.im_le_full_up le_rfl le_rfl]
  rfl

@[simp] theorem iso_plus : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Iso ↔ f.Iso ∧ g.Iso := by
  rw [Iso, mono_plus, epi_plus, and_and_and_comm]
  rfl

theorem Mono.plus (hf : f.Mono) (hg : g.Mono) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Mono := mono_plus.mpr ⟨hf, hg⟩
theorem Epi.plus (hf : f.Epi) (hg : g.Epi) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Epi := epi_plus.mpr ⟨hf, hg⟩
theorem Iso.plus (hf : f.Iso) (hg : g.Iso) : ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)).Iso := iso_plus.mpr ⟨hf, hg⟩

theorem Mono.pair_left_up (hf : f.Mono) (g : C.Arr) : (f.pair g).Mono :=
  Mono.of_comp_up (g := f.tgt.fst g.tgt) (by simpa)

theorem Mono.pair_right_up (hg : g.Mono) (h : f.src = g.src) : (f.pair g).Mono := by
  rw [Mono, ker_pair_up h, hg.ker_up, inf_bot_eq]

theorem Epi.copair_left (hf : f.Epi) (g : C.Arr) : (f.copair g).Epi :=
  Epi.of_comp_up (f := f.src.inl g.src) (by simpa)

theorem Epi.copair_right (hg : g.Epi) (h : f.tgt = g.tgt) : (f.copair g).Epi :=
  Epi.of_comp_up (f := f.src.inr g.src) (by rwa [copair_inr rfl rfl h])

end Arr

theorem Exact.plus (p : Exact f a) (q : Exact g b) : Exact ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b)) where
  mid := by rw [tgt_plus_up, src_plus_up, p.mid, q.mid]
  eq := by rw [im_plus_up, ker_plus_up, p.eq, q.eq, p.mid, q.mid]

theorem ShortExact.plus (p : ShortExact f a) (q : ShortExact g b) :
    ShortExact ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus f g)) ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b)) :=
  ⟨p.toExact.plus q.toExact, p.mono.plus q.mono, p.epi.plus q.epi⟩

namespace Arr

theorem mono_copair (h : f.tgt = g.tgt) :
    (f.copair g).Mono ↔ f.Mono ∧ g.Mono ∧ Disjoint f.im g.im := by
  constructor
  · intro m
    have hl : f.im = (f.copair g).map (f.src.inl g.src).im := by
      rw [← im_comp_up, copair_inl rfl rfl]
    have hr : g.im = (f.copair g).map (f.src.inr g.src).im := by
      rw [← im_comp_up, copair_inr rfl rfl h]
    refine ⟨?_, ?_, ?_⟩
    · simpa using m.comp_up (mono_inl_up f.src g.src) rfl
    · simpa only [copair_inr rfl rfl h] using m.comp_up (mono_inr_up f.src g.src) rfl
    · rw [disjoint_iff, hl, hr, ← m.map_inf_up, disjoint_iff.mp (disjoint_im_inl_inr_up ..), map_bot_up]
  · rintro ⟨mf, mg, hd⟩
    apply mono_iff_up.mpr
    intro z hz he
    rw [src_copair_up] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip_up hz
    rw [copair_zip rfl rfl h] at he
    have hxy : f x ∈ f.im ⊓ g.im := by
      refine ⟨f.apply_mem_im_up x, ?_⟩
      rw [eq_neg_of_add_eq_zero_left he]
      exact Cut.neg_mem_up _ (g.apply_mem_im_up y)
    rw [disjoint_iff.mp hd, Cut.mem_bot_up] at hxy
    rw [hxy, zero_add] at he
    rw [mono_iff_up.mp mf hx hxy, mono_iff_up.mp mg hy he, zip_zero_zero_up]

theorem epi_pair (h : f.src = g.src) :
    (f.pair g).Epi ↔ f.Epi ∧ g.Epi ∧ f.ker ⊔ g.ker = f.src.full := by
  constructor
  · intro e
    have hl : f.ker = (f.pair g).comap (f.tgt.fst g.tgt).ker := by
      rw [← ker_comp_up, fst_comp_pair_up] <;> rfl
    have hr : g.ker = (f.pair g).comap (f.tgt.snd g.tgt).ker := by
      rw [← ker_comp_up, snd_comp_pair rfl rfl h]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa using (epi_fst_up f.tgt g.tgt).comp_up e rfl
    · simpa only [snd_comp_pair rfl rfl h] using (epi_snd_up f.tgt g.tgt).comp_up e rfl
    · rw [hl, hr, ← e.comap_sup_up, ker_fst_up, ker_snd_up, ← box_sup_up, bot_sup_eq, sup_bot_eq,
        box_full_full_up, comap_full_up, src_pair_up]
      rfl
  · rintro ⟨ef, eg, he⟩
    apply epi_iff_up.mpr
    intro z hz
    rw [tgt_pair_up] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip_up hz
    obtain ⟨s, hs, rfl⟩ := ef.surj_up hx
    obtain ⟨t, ht, rfl⟩ := eg.surj_up hy
    have : s - t ∈ f.ker ⊔ g.ker := he.symm ▸ Cut.sub_mem_up _ hs (h.symm ▸ ht)
    obtain ⟨u, hu, v, hv, hst⟩ := Cut.mem_sup_up.mp this
    obtain ⟨hu, hfu⟩ := mem_ker_up.mp hu
    obtain ⟨_, hgv⟩ := mem_ker_up.mp hv

    have heq : s - u = v + t := by
      rw [sub_eq_iff_eq_add, add_comm _ u, ← add_assoc, hst, sub_add_cancel]
    refine ⟨s-u, Cut.sub_mem_up _ hs hu, ?_⟩
    rw [pair_apply_up h, map_sub, hfu, sub_zero, heq, map_add, hgv, zero_add]

theorem map_graph_le_iff (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a f.src g.src)) (hb : (Conjectures.Bsd.SeedC03.Sheet.Arr.On b f.tgt g.tgt)) :
    ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b)).map f.graph ≤ g.graph ↔ (Conjectures.Bsd.SeedC03.Sheet.Arr.comp b f) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g a) := by
  constructor
  · intro h
    refine Arr.ext_up ha.src.symm hb.tgt fun x => ?_
    have hxy := h (mem_map_of_mem_up ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus a b)) (f.mem_graph_apply_up x))
    rw [ha.plus_zip hb, zip_mem_graph_up (hb.apply_mem_up _)] at hxy
    exact hxy.symm
  · intro h
    rw [map_le_iff_up]
    intro z hz
    obtain ⟨x, _, y, hy, rfl⟩ := exists_zip_up (f.graph_le_full_up hz)
    rw [zip_mem_graph_up hy] at hz
    rw [ha.plus_zip hb, zip_mem_graph_up (hb.apply_mem_up _), ← hz]
    exact congr_apply_up h.symm x

theorem map_via_graph (f : C.Arr) (U : C.Cut) :
    f.map U = (f.src.snd f.tgt).map (f.graph ⊓ (f.src.fst f.tgt).comap U) := by

  rw [graph, ← map_comap_up, ← map_comp_up, ← comap_comp_up, snd_comp_pair, fst_comp_pair_up, comap_id_up,
    map_inf_src_up] <;> rfl

theorem comap_via_graph (f : C.Arr) (V : C.Cut) :
    f.comap V = (f.src.fst f.tgt).map (f.graph ⊓ (f.src.snd f.tgt).comap V) := by
  rw [graph, ← map_comap_up, ← map_comp_up, ← comap_comp_up, snd_comp_pair, fst_comp_pair_up, map_id_up,
    inf_eq_left.mpr (comap_le_full_up ..)] <;> rfl

theorem im_via_graph (f : C.Arr) : f.im = (f.src.snd f.tgt).map f.graph := by
  rw [graph, ← im_comp_up, snd_comp_pair] <;> rfl

theorem ker_via_graph (f : C.Arr) : f.ker = (f.src.inl f.tgt).comap f.graph := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro x
  rw [mem_ker_up, mem_comap_up, src_inl_up, ← zip_zero_right_up, zip_mem_graph_up (Cut.zero_mem_up _)]

theorem graph_eq_ker (f : C.Arr) : f.graph = (f.copair (-f.tgt.id)).ker := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro z
  rw [mem_graph_up, mem_ker_up, copair_apply]
  · simp [← sub_eq_add_neg, sub_eq_zero, id_apply_apply_up (f := f.src.snd f.tgt) (X := f.tgt) rfl]
  · rfl

end Arr
end Conjectures.Bsd.SeedC03.Sheet

end P01Box

section P01Sub

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr

def pick_up (X Y : C.Ob) (P : C.Arr → Prop) : C.Arr := by
  classical
  exact if h : ∃! f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ P f then h.exists.choose else X.zero Y

theorem pick_on_up (X Y : C.Ob) (P : C.Arr → Prop) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (pick_up X Y P) X Y) := by
  unfold pick_up
  split
  next h => exact h.exists.choose_spec.1
  exact ⟨rfl,rfl⟩

theorem pick_spec_up {P : C.Arr → Prop} (h : ∃! f, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) ∧ P f) : P (pick_up X Y P) := by
  unfold pick_up
  rw [dite_eq_left h]
  exact h.exists.choose_spec.2

def into_up (f i : C.Arr) : C.Arr :=
  pick_up f.src i.src (fun g => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp i g) = f)

def outOf_up (f p : C.Arr) : C.Arr :=
  pick_up p.tgt f.tgt (fun g => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g p) = f)

def inv_up (f : C.Arr) : C.Arr :=
  f.tgt.id.into_up f

@[simp] theorem src_into_up (f i : C.Arr) : (f.into_up i).src = f.src := (pick_on_up ..).src
@[simp] theorem tgt_into_up (f i : C.Arr) : (f.into_up i).tgt = i.src := (pick_on_up ..).tgt
@[simp] theorem src_outOf_up (f p : C.Arr) : (f.outOf_up p).src = p.tgt := (pick_on_up ..).src
@[simp] theorem tgt_outOf_up (f p : C.Arr) : (f.outOf_up p).tgt = f.tgt := (pick_on_up ..).tgt
@[simp] theorem src_inv_up (f : C.Arr) : f.inv_up.src = f.tgt := src_into_up ..
@[simp] theorem tgt_inv_up (f : C.Arr) : f.inv_up.tgt = f.src := tgt_into_up ..

def subMap_up [C.Reg] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (f.src.incl U))).into_up (f.tgt.incl V)

def quotMap_up [C.Coker] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.proj V) f)).outOf_up (f.src.proj U)

@[simp] theorem src_subMap_up [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap_up U V).src = f.src.sub U := src_into_up ..
@[simp] theorem tgt_subMap_up [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap_up U V).tgt = f.tgt.sub V := tgt_into_up ..
@[simp] theorem src_quotMap_up [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap_up U V).src = f.src.quot U := src_outOf_up ..
@[simp] theorem tgt_quotMap_up [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap_up U V).tgt = f.tgt.quot V := tgt_outOf_up ..

end Arr

namespace Ob
open Arr Cut

section Reg
variable [C.Reg]

@[simp] theorem src_incl_up (X : C.Ob) (U : C.Cut) : (X.incl U).src = X.sub U := rfl
@[simp] theorem tgt_incl_up (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X := Reg.incl_tgt ..

theorem incl_on_up (X : C.Ob) (U : C.Cut) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.incl U) (X.sub U) X) :=
  ⟨rfl,tgt_incl_up ..⟩

@[simp] theorem mono_incl_up (X : C.Ob) (U : C.Cut) : (X.incl U).Mono := Reg.incl_mono ..

theorem im_incl_inf_up (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full := Reg.incl_im ..

theorem im_incl_up (hu : U ≤ X.full) : (X.incl U).im = U :=
  (im_incl_inf_up ..).trans (inf_eq_left.mpr hu)

theorem incl_apply_mem_up (X : C.Ob) (U : C.Cut) (x : C.El) : X.incl U x ∈ U :=
  mem_of_le_up (by rw [im_incl_inf_up]; exact inf_le_left) ((X.incl U).apply_mem_im_up x)

theorem incl_map_le_up (X : C.Ob) (U V : C.Cut) : (X.incl U).map V ≤ U :=
  map_le_iff_up.mpr fun _ _ => incl_apply_mem_up ..

@[simp] theorem incl_inf_up (X : C.Ob) (U : C.Cut) : X.incl (U ⊓ X.full) = X.incl U := by
  simp [incl]

@[simp] theorem sub_inf_up (X : C.Ob) (U : C.Cut) : X.sub (U ⊓ X.full) = X.sub U :=
  congrArg Arr.src (incl_inf_up ..)

theorem le_im_incl_iff_up :
    W ≤ (X.incl U).im ↔ W ≤ U ∧ W ≤ X.full := by rw [im_incl_inf_up, le_inf_iff]

@[simp] theorem iso_incl_full_up (X : C.Ob) : (X.incl X.full).Iso :=
  ⟨mono_incl_up .., by unfold Epi; rw [im_incl_up le_rfl,tgt_incl_up]⟩

end Reg

section Coker
variable [C.Coker]

@[simp] theorem src_proj_up (X : C.Ob) (U : C.Cut) : (X.proj U).src = X := Coker.proj_src ..
@[simp] theorem tgt_proj_up (X : C.Ob) (U : C.Cut) : (X.proj U).tgt = X.quot U := rfl

theorem proj_on_up (X : C.Ob) (U : C.Cut) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.proj U) X (X.quot U)) :=
  ⟨src_proj_up ..,rfl⟩

@[simp] theorem epi_proj_up (X : C.Ob) (U : C.Cut) : (X.proj U).Epi := Coker.proj_epi ..

theorem ker_proj_inf_up (X : C.Ob) (U : C.Cut) : (X.proj U).ker = U ⊓ X.full := Coker.proj_ker ..

theorem ker_proj_up (hu : U ≤ X.full) : (X.proj U).ker = U :=
  (ker_proj_inf_up ..).trans (inf_eq_left.mpr hu)

@[simp] theorem proj_inf_up (X : C.Ob) (U : C.Cut) : X.proj (U ⊓ X.full) = X.proj U := by
  simp [proj]

@[simp] theorem quot_inf_up (X : C.Ob) (U : C.Cut) : X.quot (U ⊓ X.full) = X.quot U :=
  congrArg Arr.tgt (proj_inf_up ..)

theorem proj_eq_zero_up (hx : x ∈ X.full) :
    X.proj U x = 0 ↔ x ∈ U := by
  have h := (mem_ker_up (f := X.proj U) (x := x))
  rw [ker_proj_inf_up, src_proj_up, mem_inf_up, and_iff_left hx, and_iff_right hx] at h
  exact h.symm

theorem proj_apply_eq_zero_up (X : C.Ob) (hx : x ∈ U) : X.proj U x = 0 := by
  rw [← Arr.apply_id_up (f := X.proj U) (src_proj_up ..)]
  exact (proj_eq_zero_up (X.id_mem_up x)).mpr (id_mem_of_mem_up X hx)

theorem proj_eq_proj_up (hx : x ∈ X.full) (hy : y ∈ X.full) :
    X.proj U x = X.proj U y ↔ x - y ∈ U := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero_up (Cut.sub_mem_up _ hx hy)]

@[simp] theorem map_proj_self_up (X : C.Ob) (U : C.Cut) : (X.proj U).map U = ⊥ :=
  bot_unique (map_le_iff_up.mpr fun _ hx => mem_bot_up.mpr (proj_apply_eq_zero_up _ hx))

@[simp] theorem iso_proj_bot_up (X : C.Ob) : (X.proj ⊥).Iso :=
  ⟨ker_proj_up bot_le,epi_proj_up ..⟩

end Coker

section
variable [C.Ab]

theorem exact_incl_proj_up (X : C.Ob) (U : C.Cut) : Exact (X.incl U) (X.proj U) :=
  ⟨by simp, by rw [im_incl_inf_up,ker_proj_inf_up]⟩

theorem shortExact_up (X : C.Ob) (U : C.Cut) : ShortExact (X.incl U) (X.proj U) :=
  ⟨exact_incl_proj_up ..,mono_incl_up ..,epi_proj_up ..⟩

@[simp] theorem proj_comp_incl_up (X : C.Ob) (U : C.Cut) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.proj U) (X.incl U)) = (X.sub U).zero (X.quot U) :=
  (X.exact_incl_proj_up U).comp

@[simp] theorem src_cls_up (X : C.Ob) (U V : C.Cut) : (X.cls U V).src = X.sub V := src_proj_up ..
@[simp] theorem tgt_cls_up (X : C.Ob) (U V : C.Cut) : (X.cls U V).tgt = X.cell U V := rfl
@[simp] theorem epi_cls_up (X : C.Ob) (U V : C.Cut) : (X.cls U V).Epi := epi_proj_up ..

theorem ker_cls_up (X : C.Ob) (U V : C.Cut) :
    (X.cls U V).ker = (X.incl V).comap U :=
  ker_proj_up (comap_le_full_up ..)

theorem map_ker_cls_up (h : U ≤ V) (hv : V ≤ X.full) :
    (X.incl V).map (X.cls U V).ker = U := by
  rw [ker_cls_up,map_comap_of_le_up]
  rw [im_incl_up hv]; exact h

end
end Ob
end Conjectures.Bsd.SeedC03.Sheet

end P01Sub

section P01ImageAdd

namespace Conjectures.Bsd.SeedC03.Sheet.Arr

variable {C : Sheet} {f g : C.Arr}

theorem map_neg_arr_up (f : C.Arr) (U : C.Cut) : (-f).map U = f.map U := by
  apply le_antisymm
  · exact map_le_iff_up.mpr fun _ hx => (f.map U).neg_mem_up (f.mem_map_of_mem_up hx)
  · exact map_le_iff_up.mpr fun _ hx => Cut.neg_mem_iff_up.mp ((-f).mem_map_of_mem_up hx)

theorem comap_neg_arr_up (f : C.Arr) (U : C.Cut) : (-f).comap U = f.comap U := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro point; simp [mem_comap_up]

theorem im_neg_up (f : C.Arr) : (-f).im = f.im := map_neg_arr_up ..
theorem ker_neg_up (f : C.Arr) : (-f).ker = f.ker := comap_neg_arr_up ..

theorem map_add_le_up (f g : C.Arr) (U : C.Cut) :
    (f + g).map U ≤ f.map U ⊔ g.map U :=
  map_le_iff_up.mpr fun _ hx =>
    Cut.add_mem_sup_up (f.mem_map_of_mem_up hx) (f.tgt.id_mem_of_mem_up
      (g.mem_map_of_mem_up (f.src.id_mem_of_mem_up hx)))

theorem map_sub_le_up (f g : C.Arr) (U : C.Cut) :
    (f - g).map U ≤ f.map U ⊔ g.map U := by
  rw [← map_neg_arr_up g]
  exact map_add_le_up ..

theorem im_add_le_up (f g : C.Arr) : (f + g).im ≤ f.im ⊔ g.im :=
  (map_add_le_up f g _).trans (sup_le_sup le_rfl (map_le_im_up ..))

theorem im_sub_le_up (f g : C.Arr) : (f - g).im ≤ f.im ⊔ g.im := by
  rw [← im_neg_up g]
  exact im_add_le_up ..

theorem le_comap_add_up (f g : C.Arr) (U : C.Cut) :
    f.comap U ⊓ g.comap U ≤ (f + g).comap U := by
  refine (map_le_iff_le_comap_up (f := f + g) (by rw [src_add_up]; exact inf_le_left.trans (comap_le_full_up ..))).mp ?_
  exact (map_add_le_up ..).trans <| sup_le
    ((map_le_iff_le_comap_up (inf_le_left.trans (comap_le_full_up ..))).mpr inf_le_left)
    ((map_le_iff_le_comap_up (inf_le_right.trans (comap_le_full_up ..))).mpr inf_le_right)

theorem le_comap_sub_up (f g : C.Arr) (U : C.Cut) :
    f.comap U ⊓ g.comap U ≤ (f - g).comap U := by
  rw [← comap_neg_arr_up g]
  exact le_comap_add_up ..

theorem le_ker_add_up (f g : C.Arr) : f.ker ⊓ g.ker ≤ (f + g).ker :=
  le_comap_add_up ..

theorem le_ker_sub_up (f g : C.Arr) : f.ker ⊓ g.ker ≤ (f - g).ker :=
  le_comap_sub_up ..

theorem ker_sub_eq_up (p : f.Par g) :
    (f - g).ker = (f.src.id.pair f).comap g.graph := by
  apply Conjectures.Bsd.SeedC03.Sheet.Cut.ext_up; intro x
  rw [mem_ker_up, mem_comap_up, src_sub_up, src_pair_up, Ob.src_id_up, pair_apply_up (f := f.src.id) (g := f) rfl,
    Ob.tgt_id_up, On.zip_mem_graph_up p.symm_up (f.apply_mem_up x),
    apply_id_up p.symm_up.src, sub_apply_up p, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

end Conjectures.Bsd.SeedC03.Sheet.Arr

end P01ImageAdd

end

/-
Adapted from OpenAI, openai/math, family 386, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM/Cat
Source modules under Cat. The proof uses the verified SeedC03 definitions,
expands the operators and replaces project tactics with explicit proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
