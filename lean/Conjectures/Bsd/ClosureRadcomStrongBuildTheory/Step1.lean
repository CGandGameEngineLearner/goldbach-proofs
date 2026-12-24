import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step0

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- Cat.Length.Basic
section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {f g : C.Arr} {U V : C.Cut} {X Y : C.Ob}

namespace Charge
variable (q : C.Charge)
@[simp] theorem eval_zero : q.eval ⊥ = 0 := q.zero
open Arr

theorem full (X : C.Ob) : q X.full = q.obj X := rfl
theorem im (f : C.Arr) : q f.im = q.arr f := rfl

@[simp] theorem obj_zero : q.obj 0 = 0 := by simp [obj]
@[simp] theorem arr_zero (X Y : C.Ob) : q.arr (X.zero Y) = 0 := by simp [arr]
@[simp] theorem arr_id (X : C.Ob) : q.arr X.id = q.obj X := by simp [arr, obj]

theorem sup (h : Disjoint U V) : q (U ⊔ V) = q U + q V := by
  simpa [h.eq_bot] using q.val U V

theorem arr_add_ker (f : C.Arr) : q.arr f + q f.ker = q.obj f.src := by
  simpa [arr, obj, inf_eq_right.mpr f.ker_le_full] using q.map f le_rfl

theorem map_eq_gap (h : U ≤ f.src.full) : q (f.map U) = q.gap U f.ker :=
  eq_sub_of_add_eq (q.map f h)

theorem gap_eq_sup (U V : C.Cut) : q.gap U V = q (U ⊔ V) - q V := by
  unfold gap; linarith [q.val U V]

theorem gap_map (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    q.gap (f.map U) V = q.gap U (f.comap V) := by
  rw [gap, ← map_inf_comap, q.map_eq_gap h, q.map_eq_gap (inf_le_left.trans h)]
  unfold gap
  rw [inf_assoc, inf_eq_right.mpr (f.ker_le_comap V)]
  abel

theorem comap (f : C.Arr) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) + q f.ker := by
  simpa [map_comap, inf_eq_right.mpr (f.ker_le_comap V)] using
    (q.map f (f.comap_le_full V)).symm

theorem map_mono_arr (m : f.Mono) (h : U ≤ f.src.full) : q (f.map U) = q U := by
  simpa [m.ker] using q.map f h

theorem comap_mono_arr (m : f.Mono) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) := by
  rw [q.comap, m.ker, q.zero, add_zero]

theorem arr_mono (m : f.Mono) : q.arr f = q.obj f.src :=
  q.map_mono_arr m le_rfl

theorem arr_epi (e : f.Epi) : q.arr f = q.obj f.tgt := by
  rw [arr, e.im, q.full]

theorem obj_iso (i : f.Iso) : q.obj f.src = q.obj f.tgt :=
  (q.arr_mono i.mono).symm.trans (q.arr_epi i.epi)

theorem arr_comp_mono (m : g.Mono) (h : f.tgt = g.src) : q.arr ((Arr.comp (g)  (f))) = q.arr f := by
  rw [arr, im_comp, q.map_mono_arr m (h ▸ f.im_le_full), q.im]

theorem arr_comp_epi (e : f.Epi) (h : f.tgt = g.src) : q.arr ((Arr.comp (g)  (f))) = q.arr g := by
  rw [arr, e.im_comp h, q.im]

theorem exact (h : Exact f g) : q.obj f.tgt = q.arr f + q.arr g := by
  rw [h.mid, add_comm, ← q.arr_add_ker, ← h.eq, q.im]

theorem shortExact (h : ShortExact f g) : q.obj f.tgt = q.obj f.src + q.obj g.tgt := by
  rw [q.exact h.toExact, q.arr_mono h.mono, q.arr_epi h.epi]

@[simp] theorem obj_plus (X Y : C.Ob) : q.obj ((HasPlus.plus (X)  (Y))) = q.obj X + q.obj Y :=
  q.shortExact (X.shortExact_inl_snd Y)

theorem box (hu : U ≤ X.full) (hv : V ≤ Y.full) : q (X.box Y U V) = q U + q V := by
  rw [Ob.box, q.sup ((X.disjoint_im_inl_inr Y).mono (map_le_im ..) (map_le_im ..)),
    q.map_mono_arr (X.mono_inl Y) hu, q.map_mono_arr (X.mono_inr Y) hv]

@[simp] theorem arr_plus (f g : C.Arr) : q.arr ((HasPlus.plus (f)  (g))) = q.arr f + q.arr g := by
  rw [arr, im_plus, q.box f.im_le_full g.im_le_full, q.im, q.im]

@[simp] theorem graph (f : C.Arr) : q f.graph = q.obj f.src :=
  q.arr_mono (f.src.mono_id.pair_left f)

theorem obj_sub [C.Reg] (hu : U ≤ X.full) : q.obj (X.sub U) = q U := by
  simpa [arr, Ob.im_incl hu] using (q.arr_mono (X.mono_incl U)).symm

theorem comap_incl [C.Reg] (hu : U ≤ X.full) (V : C.Cut) :
    q ((X.incl U).comap V) = q (U ⊓ V) := by
  rw [q.comap_mono_arr (X.mono_incl U), Ob.im_incl hu]

theorem obj_quot [C.Coker] (hu : U ≤ X.full) :
    q.obj (X.quot U) = q.obj X - q U := by
  simpa [q.arr_epi (X.epi_proj U), Ob.ker_proj hu]
    using eq_sub_of_add_eq (q.arr_add_ker (X.proj U))

theorem map_proj [C.Coker] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    q ((X.proj U).map V) = q.gap V U := by
  rw [q.map_eq_gap (by simpa using hv), Ob.ker_proj hu]

theorem cell_gap [C.Ab] (U : C.Cut) (hv : V ≤ X.full) :
    q.obj (X.cell U V) = q.gap V U := by
  rw [Ob.cell, q.obj_quot (X := X.sub V) ((X.incl V).comap_le_full U), q.obj_sub hv, q.comap_incl hv, gap]

theorem obj_cell [C.Ab] (h : U ≤ V) (hv : V ≤ X.full) :
    q.obj (X.cell U V) = q V - q U := by
  rw [q.cell_gap U hv, gap, inf_eq_right.mpr h]

end Charge

variable [C.Length]

@[simp] theorem Ob.rk_zero : (0 : C.Ob).rk = 0 :=
  (Length.charge C).obj_zero

@[simp] theorem Ob.len_zero (X Y : C.Ob) : len (X.zero Y) = 0 :=
  (Length.charge C).arr_zero X Y

@[simp] theorem Ob.len_id (X : C.Ob) : len X.id = Ob.rk X :=
  (Length.charge C).arr_id X

theorem Cut.len_sup (h : Disjoint U V) : len (U ⊔ V) = len U + len V :=
  (Length.charge C).sup h

theorem Arr.len_add_ker (f : C.Arr) : len f + len f.ker = Ob.rk f.src :=
  (Length.charge C).arr_add_ker f

theorem Arr.len_map (h : U ≤ f.src.full) : len (f.map U) = gap U f.ker :=
  (Length.charge C).map_eq_gap h

theorem Arr.gap_map (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    gap (f.map U) V = gap U (f.comap V) :=
  (Length.charge C).gap_map f h V

theorem Arr.len_comap (f : C.Arr) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) + len f.ker :=
  (Length.charge C).comap f V

theorem Arr.Mono.len_map (m : f.Mono) (h : U ≤ f.src.full) : len (f.map U) = len U :=
  (Length.charge C).map_mono_arr m h

theorem Arr.Mono.len_comap (m : f.Mono) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) :=
  (Length.charge C).comap_mono_arr m V

theorem Arr.Mono.len_eq (m : f.Mono) : len f = Ob.rk f.src :=
  (Length.charge C).arr_mono m

theorem Arr.Epi.len_eq (e : f.Epi) : len f = Ob.rk f.tgt :=
  (Length.charge C).arr_epi e

theorem Arr.Iso.rk_eq (i : f.Iso) : Ob.rk f.src = Ob.rk f.tgt :=
  (Length.charge C).obj_iso i

theorem Arr.Mono.len_comp (m : g.Mono) (h : f.tgt = g.src) : len ((Arr.comp (g)  (f))) = len f :=
  (Length.charge C).arr_comp_mono m h

theorem Arr.Epi.len_comp (e : f.Epi) (h : f.tgt = g.src) : len ((Arr.comp (g)  (f))) = len g :=
  (Length.charge C).arr_comp_epi e h

theorem Exact.rk_eq (h : Exact f g) : Ob.rk f.tgt = len f + len g :=
  (Length.charge C).exact h

theorem ShortExact.rk_eq (h : ShortExact f g) : Ob.rk f.tgt = Ob.rk f.src + Ob.rk g.tgt :=
  (Length.charge C).shortExact h

@[simp] theorem Ob.rk_plus (X Y : C.Ob) : Ob.rk ((HasPlus.plus (X)  (Y))) = Ob.rk X + Ob.rk Y :=
  (Length.charge C).obj_plus X Y

theorem Ob.len_box (hu : U ≤ X.full) (hv : V ≤ Y.full) : len (X.box Y U V) = len U + len V :=
  (Length.charge C).box hu hv

@[simp] theorem Arr.len_plus (f g : C.Arr) : len ((HasPlus.plus (f)  (g))) = len f + len g :=
  (Length.charge C).arr_plus f g

@[simp] theorem Arr.len_graph (f : C.Arr) : len f.graph = Ob.rk f.src :=
  (Length.charge C).graph f

theorem Ob.rk_sub [C.Reg] (hu : U ≤ X.full) : Ob.rk (X.sub U) = len U :=
  (Length.charge C).obj_sub hu

theorem Ob.len_comap_incl [C.Reg] (hu : U ≤ X.full) (V : C.Cut) :
    len ((X.incl U).comap V) = len (U ⊓ V) :=
  (Length.charge C).comap_incl hu V

theorem Ob.rk_quot [C.Coker] (hu : U ≤ X.full) :
    Ob.rk (X.quot U) = Ob.rk X - len U :=
  (Length.charge C).obj_quot hu

theorem Ob.len_map_proj [C.Coker] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    len ((X.proj U).map V) = gap V U :=
  (Length.charge C).map_proj hu hv

theorem Ob.rk_cell_gap [C.Ab] (U : C.Cut) (hv : V ≤ X.full) :
    Ob.rk (X.cell U V) = gap V U :=
  (Length.charge C).cell_gap U hv

theorem Ob.rk_cell [C.Ab] (h : U ≤ V) (hv : V ≤ X.full) :
    Ob.rk (X.cell U V) = len V - len U :=
  (Length.charge C).obj_cell h hv

theorem Cut.len_sup_le (U V : C.Cut) : len (U ⊔ V) ≤ len U + len V := by
  rw [← len_val]
  exact le_add_of_nonneg_left (Cut.len_nonneg _)

namespace Arr

theorem len_map_le (f : C.Arr) (U : C.Cut) : len (f.map U) ≤ len U := by
  rw [← map_inf_src, len_map inf_le_right, gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono inf_le_left)

theorem len_le_src (f : C.Arr) : len f ≤ f.src.rk := f.len_map_le _

theorem len_le_tgt (f : C.Arr) : len f ≤ f.tgt.rk := len_mono f.im_le_full

theorem Mono.rk_le (m : f.Mono) : f.src.rk ≤ f.tgt.rk :=
  m.len_eq ▸ f.len_le_tgt

theorem Epi.rk_le (e : f.Epi) : f.tgt.rk ≤ f.src.rk :=
  e.len_eq ▸ f.len_le_src

theorem len_comp_le_left (g f : C.Arr) : len ((Arr.comp (g)  (f))) ≤ len g :=
  len_mono (g.im_comp_le_im f)

theorem len_comp_le_right (g f : C.Arr) : len ((Arr.comp (g)  (f))) ≤ len f := by
  rw [← len_im, im_comp]
  exact g.len_map_le _

theorem gap_map_le (f : C.Arr) (U V : C.Cut) :
    gap (f.map U) (f.map V) ≤ gap U V := by
  rw [← f.map_inf_src U, f.gap_map inf_le_right]
  apply le_trans _ (gap_inf_right_le U V f.src.full)
  exact gap_anti_right _ (map_le_iff_inf_le_comap.mp le_rfl)

theorem gap_comap_le (f : C.Arr) (U V : C.Cut) :
    gap (f.comap U) (f.comap V) ≤ gap U V := by
  rw [← f.gap_map (comap_le_full ..), map_comap]
  exact gap_mono_left inf_le_right _

theorem dist_map_le (f : C.Arr) (U V : C.Cut) :
    dist (f.map U) (f.map V) ≤ dist U V :=
  (add_le_add (f.gap_map_le U V) (f.gap_map_le V U))

theorem dist_comap_le (f : C.Arr) (U V : C.Cut) :
    dist (f.comap U) (f.comap V) ≤ dist U V :=
  (add_le_add (f.gap_comap_le U V) (f.gap_comap_le V U))

theorem lipschitz_map (f : C.Arr) : LipschitzWith 1 f.map :=
  .of_dist_le_mul fun U V => by simpa using f.dist_map_le U V

theorem lipschitz_comap (f : C.Arr) : LipschitzWith 1 f.comap :=
  .of_dist_le_mul fun U V => by simpa using f.dist_comap_le U V

theorem continuous_map (f : C.Arr) : Continuous f.map :=
  f.lipschitz_map.continuous

theorem continuous_comap (f : C.Arr) : Continuous f.comap :=
  f.lipschitz_comap.continuous

end Arr

variable [C.Ranked]

theorem Cut.len_eq_zero : len U = 0 ↔ U = ⊥ := by
  rw [← Cut.len_bot (C := C)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg len⟩

theorem Ob.rk_eq_zero : X.rk = 0 ↔ X.full = ⊥ := Cut.len_eq_zero

namespace Arr

theorem len_eq_zero : len f = 0 ↔ f = f.src.zero f.tgt :=
  Cut.len_eq_zero.trans (eq_zero_iff_im f.on_self).symm

theorem mono_of_le (h : f.src.rk ≤ len f) : f.Mono := by
  rw [← f.len_add_ker, add_le_iff_nonpos_right] at h
  exact Cut.len_eq_zero.mp (le_antisymm h f.ker.len_nonneg)

theorem epi_of_le (h : f.tgt.rk ≤ len f) : f.Epi :=
  eq_of_len f.im_le_full h

theorem mono_iff_len : f.Mono ↔ len f = f.src.rk :=
  ⟨Mono.len_eq, fun h => mono_of_le h.ge⟩

theorem epi_iff_len : f.Epi ↔ len f = f.tgt.rk :=
  ⟨Epi.len_eq, fun h => epi_of_le h.ge⟩

theorem Mono.iso_of_le (m : f.Mono) (h : f.tgt.rk ≤ f.src.rk) : f.Iso :=
  ⟨m, epi_of_le (m.len_eq.symm ▸ h)⟩

theorem Epi.iso_of_le (e : f.Epi) (h : f.src.rk ≤ f.tgt.rk) : f.Iso :=
  ⟨mono_of_le (e.len_eq.symm ▸ h), e⟩

end Arr
end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Maps.Basic
section
namespace Conjectures.Bsd.SeedC03.Sheet

open Ob Arr
variable {C D E : Sheet}

namespace Map
variable (F : C.Map D)
variable {X Y : C.Ob} {f g : C.Arr}

@[simp] theorem api_src (f) : (F.arr f).src = F.ob f.src := F.src_arr f
@[simp] theorem api_tgt (f) : (F.arr f).tgt = F.ob f.tgt := F.tgt_arr f
@[simp] theorem api_dom : F.Dom 0 := F.dom_zero

@[simp] theorem dom_all [F.Total] (X) : F.Dom X := Total.all X

theorem arr_on (h : (Arr.On (f)  (X)  (Y))) : (Arr.On (F.arr f)  (F.ob X)  (F.ob Y)) := by
  simp [h.src, h.tgt]

theorem arr_par (h : f.Par g) : (F.arr f).Par (F.arr g) := by
  simp [h.src, h.tgt]

theorem arr_id (d : F.Dom X) : F.arr X.id = (F.ob X).id := F.arr_id' X d

theorem arr_add (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f + g) = F.arr f + F.arr g := F.arr_add' f g p d e

theorem arr_comp (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr ((Arr.comp (g)  (f))) = (Arr.comp (F.arr g)  (F.arr f)) := F.arr_comp' g f m d e k

theorem arr_zero (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have h := congr_apply (F.arr_add (Par.refl (X.zero Y)) d e) x
  rw [add_zero_arr, add_apply (Par.refl _)] at h
  simpa using h.symm

theorem arr_neg (d : F.Dom f.src) (e : F.Dom f.tgt) : F.arr (-f) = -F.arr f := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have p : f.Par (-f) := by simp
  have h := congr_apply (F.arr_add p d e) x
  rw [add_neg_arr, arr_zero F d e, zero_apply, add_apply (F.arr_par p)] at h
  rw [neg_apply]
  exact neg_eq_of_add_eq_zero_right h.symm |>.symm

theorem arr_sub (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f - g) = F.arr f - F.arr g := by
  change F.arr (f + -g) = F.arr f + -F.arr g
  rw [F.arr_add (by simp [p.src, p.tgt]) d e,
      F.arr_neg (p.src ▸ d) (p.tgt ▸ e)]

theorem dom_iso_iff (i : f.Iso) : F.Dom f.src ↔ F.Dom f.tgt :=
  ⟨F.dom_iso i, by simpa using F.dom_iso i.inv⟩

theorem iso_arr (i : f.Iso) (d : F.Dom f.src) : (F.arr f).Iso := by
  have e := F.dom_iso i d
  refine ⟨mono_of_left_inv (g := F.arr f.inv) ?_, epi_of_right_inv (g := F.arr f.inv) ?_⟩
  · rw [← arr_comp, i.inv_comp, arr_id F d, src_arr] <;> simp [d, e]
  · rw [← arr_comp, i.comp_inv, arr_id F e, tgt_arr] <;> simp [d, e]

theorem arr_inv (i : f.Iso) (d : F.Dom f.src) :
    F.arr f.inv = (F.arr f).inv := by
  have e := F.dom_iso i d
  refine ((F.iso_arr i d).inv_eq_of_left (by simp) ?_).symm
  rw [← arr_comp, i.inv_comp, arr_id F d, src_arr] <;> simp [d, e]

theorem full_ob_zero : (F.ob 0).full = ⊥ := by
  have h : (0 : C.Ob).id = (0 : C.Ob).zero 0 := by
    refine Arr.ext rfl rfl (fun x => ?_)
    simpa using (0 : C.Ob).id_mem x
  have k := congrArg F.arr h
  rw [arr_id F F.dom_zero, arr_zero F F.dom_zero F.dom_zero] at k
  apply le_bot_iff.mp
  intro x hx
  rw [← id_apply hx, k]
  simp

theorem zero_iso : ((F.ob 0).zero 0).Iso := by
  constructor
  · rw [mono_iff]; simp [full_ob_zero]
  · rw [epi_iff]; simp [full_ob_zero]

def addator (X Y : C.Ob) : D.Arr :=
  (F.arr (X.fst Y)).pair (F.arr (X.snd Y))

@[simp] theorem src_addator (X Y) : (F.addator X Y).src = F.ob ((HasPlus.plus (X)  (Y))) := by
  simp [addator]
@[simp] theorem tgt_addator (X Y) : (F.addator X Y).tgt = (HasPlus.plus (F.ob X)  (F.ob Y)) := by
  simp [addator]
@[simp] theorem fst_addator (X Y) :
    (Arr.comp ((F.ob X).fst (F.ob Y))  (F.addator X Y)) = F.arr (X.fst Y) := by simp [addator]
@[simp] theorem snd_addator (X Y) :
    (Arr.comp ((F.ob X).snd (F.ob Y))  (F.addator X Y)) = F.arr (X.snd Y) := by simp [addator]

theorem addator_inl (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp (F.addator X Y)  (F.arr (X.inl Y))) = (F.ob X).inl (F.ob Y) := by
  refine tgt_plus_ext ?_ rfl ?_ ?_
  · simp
  · rw [← comp_assoc, fst_addator, ← arr_comp, fst_inl, arr_id, fst_inl] <;>
      simp [d, F.dom_plus d e]
  · rw [← comp_assoc, snd_addator, ← arr_comp, snd_inl, arr_zero, snd_inl] <;>
      simp [d, e, F.dom_plus d e]

theorem addator_inr (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp (F.addator X Y)  (F.arr (X.inr Y))) = (F.ob X).inr (F.ob Y) := by
  refine tgt_plus_ext ?_ rfl ?_ ?_
  · simp
  · rw [← comp_assoc, fst_addator, ← arr_comp, fst_inr, arr_zero, fst_inr] <;>
      simp [d, e, F.dom_plus d e]
  · rw [← comp_assoc, snd_addator, ← arr_comp, snd_inr, arr_id, snd_inr] <;>
      simp [e, F.dom_plus d e]

theorem iso_addator (d : F.Dom X) (e : F.Dom Y) : (F.addator X Y).Iso := by
  let g := (F.arr (X.inl Y)).copair (F.arr (X.inr Y))
  refine ⟨mono_of_left_inv (g := g) ?_, epi_of_right_inv (g := g) ?_⟩
  · rw [src_addator]
    unfold g addator
    rw [copair_pair, ← arr_comp, ← arr_comp, ← arr_add, inl_fst_add_inr_snd, arr_id] <;>
      simp [d, e, F.dom_plus d e]
  · rw [tgt_addator]
    unfold g
    rw [comp_copair _ (by simp), addator_inl F d e, addator_inr F d e, copair_inl_inr]

section StrictAdd
variable [F.StrictAdd]
theorem ob_zero : F.ob 0 = 0 := StrictAdd.zero
theorem arr_fst (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) := StrictAdd.fst X Y d e
theorem arr_snd (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) := StrictAdd.snd X Y d e
theorem addator_eq_id (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y = ((HasPlus.plus (F.ob X)  (F.ob Y))).id := by
  rw [addator, arr_fst F d e, arr_snd F d e, pair_fst_snd_id]
theorem ob_plus (d : F.Dom X) (e : F.Dom Y) :
    F.ob ((HasPlus.plus (X)  (Y))) = (HasPlus.plus (F.ob X)  (F.ob Y)) := by
  simpa using congrArg Arr.src (F.arr_fst d e)
theorem arr_inl (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  simpa [addator_eq_id F d e, ob_plus F d e] using F.addator_inl d e
theorem arr_inr (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  simpa [addator_eq_id F d e, ob_plus F d e] using F.addator_inr d e
end StrictAdd

end Map

class AdditiveDomain (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P ((HasPlus.plus (X)  (Y)))
  iso {f : C.Arr} : f.Iso → P f.src → P f.tgt

instance (F : C.Map D) : AdditiveDomain F.Dom :=
  ⟨F.dom_zero, F.dom_plus, F.dom_iso⟩
instance : AdditiveDomain (C := C) (fun _ => True) :=
  ⟨trivial, fun _ _ => trivial, fun _ _ => trivial⟩

namespace Map
section
variable (P : C.Ob → Prop) [AdditiveDomain P]

def inclusion : C.Map C where
  Dom := P
  dom_zero := AdditiveDomain.zero
  dom_plus := AdditiveDomain.plus
  dom_iso := AdditiveDomain.iso
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

@[simp] theorem inclusion_dom (X) : (inclusion P).Dom X ↔ P X := Iff.rfl
@[simp] theorem inclusion_ob (X) : (inclusion P).ob X = X := rfl
@[simp] theorem inclusion_arr (f) : (inclusion P).arr f = f := rfl
instance : (inclusion P).StrictAdd where
  zero := rfl
  fst _ _ _ _ := rfl
  snd _ _ _ _ := rfl
end

abbrev incl (F : C.Map D) : C.Map C := inclusion F.Dom

end Map

abbrev idMap (C : Sheet) : C.Map C := Map.inclusion (fun _ => True)
instance : C.idMap.Total := ⟨fun _ => trivial⟩

namespace Map
variable (G : D.Map E) (F : C.Map D)

def comp : C.Map E where
  Dom X := F.Dom X ∧ G.Dom (F.ob X)
  dom_zero := by
    refine ⟨F.dom_zero, ?_⟩
    simpa using (G.dom_iso_iff F.zero_iso).mpr G.dom_zero
  dom_plus d e := by
    refine ⟨F.dom_plus d.1 e.1, ?_⟩
    have h := G.dom_iso_iff (F.iso_addator d.1 e.1)
    rw [src_addator, tgt_addator] at h
    exact h.mpr (G.dom_plus d.2 e.2)
  dom_iso i d := by
    refine ⟨F.dom_iso i d.1, ?_⟩
    have h := G.dom_iso (F.iso_arr i d.1)
    rw [src_arr, tgt_arr] at h
    exact h d.2
  ob X := G.ob (F.ob X)
  arr f := G.arr (F.arr f)
  src_arr _ := by simp
  tgt_arr _ := by simp
  arr_id' _ d := by rw [F.arr_id d.1, G.arr_id d.2]
  arr_add' _ _ p d e := by
    rw [F.arr_add p d.1 e.1, G.arr_add (F.arr_par p)] <;> simp [d.2, e.2]
  arr_comp' _ _ m d e k := by
    rw [F.arr_comp m d.1 e.1 k.1, G.arr_comp (by simp [m])] <;>
      simp [d.2, e.2, k.2]

@[simp] theorem comp_dom (X) : (G.comp F).Dom X ↔ F.Dom X ∧ G.Dom (F.ob X) := Iff.rfl
@[simp] theorem comp_ob (X) : (G.comp F).ob X = G.ob (F.ob X) := rfl
@[simp] theorem comp_arr (f) : (G.comp F).arr f = G.arr (F.arr f) := rfl

theorem comp_addator {X Y} (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    (G.comp F).addator X Y =
      (Arr.comp (G.addator (F.ob X) (F.ob Y))  (G.arr (F.addator X Y))) := by
  refine tgt_plus_ext (tgt_addator ..) (by simp) ?_ ?_
  · rw [fst_addator, comp_arr, ← comp_assoc]
    simp only [comp_ob]
    rw [fst_addator, ← arr_comp, fst_addator] <;>
      simp [((G.comp F).dom_plus d e).2, G.dom_plus d.2 e.2, d.2]
  · rw [snd_addator, comp_arr, ← comp_assoc]
    simp only [comp_ob]
    rw [snd_addator, ← arr_comp, snd_addator] <;>
      simp [((G.comp F).dom_plus d e).2, G.dom_plus d.2 e.2, e.2]

instance [F.Total] [G.Total] : (G.comp F).Total := ⟨by simp⟩

instance [F.StrictAdd] [G.StrictAdd] : (G.comp F).StrictAdd where
  zero := by simp [ob_zero]
  fst _ _ d e := by
    rw [comp_arr, F.arr_fst d.1 e.1, G.arr_fst d.2 e.2]
    rfl
  snd _ _ d e := by
    rw [comp_arr, F.arr_snd d.1 e.1, G.arr_snd d.2 e.2]
    rfl

end Map

end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Wt
section
namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}


namespace Arr


theorem src_pick (X Y : C.Ob) (P : C.Arr → Prop) :
    (pick X Y P).src = X := (pick_on ..).src

theorem tgt_pick (X Y : C.Ob) (P : C.Arr → Prop) :
    (pick X Y P).tgt = Y := (pick_on ..).tgt



end Arr

namespace Ob


end Ob

namespace Cut


theorem wt_bot_le (U : C.Cut) : (⊥ : C.Cut) ≤ U := bot_le

theorem wt_mem {U V : C.Cut} {x : C.El} (hx : x ∈ U) (h : U ≤ V) :
    x ∈ V := h hx

end Cut

end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Maps.Link
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr


variable {C D : Sheet} (F : C.Map D)
variable {f g : C.Arr}

namespace Link
variable {F}

@[simp] theorem src_iso (l : F.Link) : l.iso.src = F.ob l.src := l.iso_on.src
@[simp] theorem tgt_iso (l : F.Link) : l.iso.tgt = l.tgt := l.iso_on.tgt

theorem ext {l m : F.Link} (h : l.src = m.src) (e : l.iso = m.iso) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  cases l; cases m
  cases h; cases k; cases e
  rfl

def arr (l m : F.Link) (f : C.Arr) : D.Arr :=
  (Arr.comp (m.iso)  ((Arr.comp (F.arr f)  (l.iso.inv))))

@[simp] theorem src_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).src = l.tgt := by simp [arr]
@[simp] theorem tgt_arr (l m : F.Link) (f : C.Arr) :
    (l.arr m f).tgt = m.tgt := by simp [arr]
theorem arr_on (l m : F.Link) (f : C.Arr) : (Arr.On (l.arr m f)  (l.tgt)  (m.tgt)) := by simp

theorem arr_iso (l m : F.Link) (h : f.src = l.src) :
    (Arr.comp (l.arr m f)  (l.iso)) = (Arr.comp (m.iso)  (F.arr f)) := by
  (focus (rewrite [arr, comp_assoc, comp_assoc, l.isIso.inv_comp, comp_id]; rotate_left; exact Eq.trans (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) h)) (Eq.symm (src_iso l)); with_reducible rfl))

theorem arr_eq (l m : F.Link) (h : f.src = l.src)
    {g : D.Arr} (k : g.src = l.tgt)
    (e : (Arr.comp (g)  (l.iso)) = (Arr.comp (m.iso)  (F.arr f))) : l.arr m f = g := by
  apply l.isIso.epi.cancel (by exact Eq.trans (tgt_iso l) (Eq.symm (src_arr l m f))) (by exact Eq.trans (tgt_iso l) (Eq.symm k))
  (focus (rewrite [arr_iso, e]; rotate_left; exact h; with_reducible rfl))

@[simp] theorem arr_zero (l m : F.Link) :
    l.arr m (l.src.zero m.src) = l.tgt.zero m.tgt := by
  simp [arr, F.arr_zero l.dom m.dom]

@[simp] theorem arr_id (l : F.Link) :
    l.arr l l.src.id = l.tgt.id := by
  (focus (rewrite [arr, F.arr_id, id_comp, l.isIso.comp_inv, tgt_iso]; rotate_left; exact Eq.trans (tgt_inv (iso l)) (src_iso l); exact dom l; with_reducible rfl))

theorem arr_id_of (l : F.Link) {X} (h : X = l.src) :
    l.arr l X.id = l.tgt.id := h ▸ arr_id _
theorem arr_zero_of (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    l.arr m (X.zero Y) = l.tgt.zero m.tgt := by subst X Y; exact arr_zero ..

theorem arr_comp (l m n : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src))) (hg : (Arr.On (g)  (m.src)  (n.src))) :
    l.arr n ((Arr.comp (g)  (f))) = (Arr.comp (m.arr n g)  (l.arr m f)) := by
  apply arr_eq _ _ (by exact Eq.trans (src_comp g f) (And.left (Iff.mp on_iff hf))) (by exact Eq.trans (src_comp (arr m n g) (arr l m f)) (src_arr l m f))
  (focus (rewrite [comp_assoc, arr_iso, ← comp_assoc, arr_iso, comp_assoc, F.arr_comp]; rotate_left; exact Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (And.left (Iff.mp on_iff hg))); exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hf))) (dom m); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hg))) (dom n); exact And.left (Iff.mp on_iff hg); exact And.left (Iff.mp on_iff hf); with_reducible rfl))

theorem arr_add (l m : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src))) (hg : (Arr.On (g)  (l.src)  (m.src))) :
    l.arr m (f + g) = l.arr m f + l.arr m g := by
  apply arr_eq _ _ (by exact Eq.trans (src_add f g) (And.left (Iff.mp on_iff hf))) (by exact Eq.trans (src_add (arr l m f) (arr l m g)) (src_arr l m f))
  (focus (rewrite [add_comp, arr_iso, arr_iso, F.arr_add, comp_add]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hf)))) (Eq.symm (Eq.trans (Map.src_arr F g) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hg))))), Eq.trans (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hf)))) (Eq.symm (Eq.trans (Map.tgt_arr F g) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hg)))))⟩; exact Iff.mpr par_iff ⟨Eq.trans (And.left (Iff.mp on_iff hf)) (Eq.symm (And.left (Iff.mp on_iff hg))), Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (And.right (Iff.mp on_iff hg)))⟩; exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hf))) (dom m); exact And.left (Iff.mp on_iff hg); exact And.left (Iff.mp on_iff hf); exact Iff.mpr par_iff ⟨Eq.trans (src_arr l m f) (Eq.symm (src_arr l m g)), Eq.trans (tgt_arr l m f) (Eq.symm (tgt_arr l m g))⟩; with_reducible rfl))

theorem arr_neg (l m : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src))) :
    l.arr m (-f) = -l.arr m f := by
  (focus (rewrite [arr, arr, F.arr_neg, neg_comp, comp_neg]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hf))) (dom m); with_reducible rfl))

theorem arr_sub (l m : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src))) (hg : (Arr.On (g)  (l.src)  (m.src))) :
    l.arr m (f - g) = l.arr m f - l.arr m g := by
  change l.arr m (f + -g) = l.arr m f + -l.arr m g
  (focus (rewrite [arr_add, arr_neg]; rotate_left; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hg), And.right (Iff.mp on_iff hg)⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hf), And.right (Iff.mp on_iff hf)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_neg g) (And.left (Iff.mp on_iff hg)), Eq.trans (tgt_neg g) (And.right (Iff.mp on_iff hg))⟩; with_reducible rfl))

theorem iso_arr (l m : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src))) (i : f.Iso) :
    (l.arr m f).Iso := by
  unfold arr
  exact Iso.comp (isIso m) (Iso.comp (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l))) (Iso.inv (isIso l)) (Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hf))))))) (Eq.trans (Eq.trans (tgt_comp (Map.arr F f) (inv (iso l))) (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hf))))) (Eq.symm (src_iso m)))

theorem arr_inv (l m : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src))) (i : f.Iso) :
    m.arr l f.inv = (l.arr m f).inv := by
  (focus (rewrite [arr, arr, F.arr_inv, inv_comp_eq, inv_comp_eq, l.isIso.inv_inv, comp_assoc]; rotate_left; exact Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l)); exact Iso.inv (isIso l); exact Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hf))))); exact isIso m; exact Iso.comp (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l))) (Iso.inv (isIso l)) (Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hf)))))); exact Eq.trans (Eq.trans (tgt_comp (Map.arr F f) (inv (iso l))) (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hf))))) (Eq.symm (src_iso m)); exact i; exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l); with_reducible rfl))

def cmp (l m : F.Link) : D.Arr := (Arr.comp (m.iso)  (l.iso.inv))
@[simp] theorem src_cmp (l m : F.Link) : (l.cmp m).src = l.tgt := by simp [cmp]
@[simp] theorem tgt_cmp (l m : F.Link) : (l.cmp m).tgt = m.tgt := by simp [cmp]
theorem iso_cmp (l m : F.Link) (h : l.src = m.src) : (l.cmp m).Iso := by
  unfold cmp; exact Iso.comp (isIso m) (Iso.inv (isIso l)) (Eq.trans (Eq.trans (tgt_inv (iso l)) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)))
theorem cmp_iso (l m : F.Link) (h : l.src = m.src) :
    (Arr.comp (l.cmp m)  (l.iso)) = m.iso := by
  (focus (rewrite [cmp, comp_assoc, l.isIso.inv_comp, comp_id]; rotate_left; exact Eq.trans (src_iso m) (Eq.symm (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))); with_reducible rfl))
theorem arr_id_cmp (l m : F.Link) {X} (h : X = l.src) :
    l.arr m X.id = l.cmp m := by
  (focus (rewrite [arr, F.arr_id, id_comp, cmp]; rotate_left; exact Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (congrArg (fun x => F.5 x) h)); exact Eq.mpr (congrArg (fun x => F.1 x) h) (dom l); with_reducible rfl))
@[simp] theorem cmp_self (l : F.Link) : l.cmp l = l.tgt.id := by
  rw [cmp, l.isIso.comp_inv, tgt_iso]
theorem cmp_cmp (l m n : F.Link) (h : l.src = m.src) :
    (Arr.comp (m.cmp n)  (l.cmp m)) = l.cmp n := by
  unfold cmp
  (focus (rewrite [comp_assoc, ← comp_assoc m.iso.inv, m.isIso.inv_comp, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_inv (iso l)) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)); with_reducible rfl))
theorem inv_cmp (l m : F.Link) (h : l.src = m.src) :
    (l.cmp m).inv = m.cmp l := by
  (focus (rewrite [cmp, inv_comp_eq, l.isIso.inv_inv, cmp]; rotate_left; exact isIso m; exact Iso.inv (isIso l); exact Eq.trans (Eq.trans (tgt_inv (iso l)) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)); with_reducible rfl))

theorem cmp_arr (l m n : F.Link) (h : f.tgt = m.src) :
    (Arr.comp (m.cmp n)  (l.arr m f)) = l.arr n f := by
  (focus (rewrite [cmp, arr, comp_assoc, ← comp_assoc m.iso.inv, m.isIso.inv_comp, id_comp, arr]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp (Map.arr F f) (inv (iso l))) (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)); with_reducible rfl))
theorem arr_cmp (l m n : F.Link) (h : l.src = m.src) (f : C.Arr) :
    (Arr.comp (m.arr n f)  (l.cmp m)) = l.arr n f := by
  (focus (rewrite [arr, cmp, comp_assoc, comp_assoc, ← comp_assoc m.iso.inv,
    m.isIso.inv_comp, id_comp, arr]; rotate_left; exact Eq.trans (Eq.trans (tgt_inv (iso l)) (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h))) (Eq.symm (src_iso m)); with_reducible rfl))

theorem eq_of_cmp {l m : F.Link} (h : l.src = m.src) (e : l.cmp m = l.tgt.id) :
    l = m := by
  apply ext h
  have k := l.cmp_iso m h
  rwa [e, id_comp (tgt_iso l)] at k

end Link

instance : Zero F.Link :=
  ⟨⟨0, 0, F.dom_zero, (F.ob 0).zero 0, by exact Iff.mpr on_iff ⟨src_zero (ob F 0) 0, tgt_zero (ob F 0) 0⟩, F.zero_iso⟩⟩
instance : Inhabited F.Link := ⟨0⟩

@[simp] theorem Link.src_zero : (0 : F.Link).src = 0 := rfl
@[simp] theorem Link.tgt_zero : (0 : F.Link).tgt = 0 := rfl
theorem Link.iso_zero : (0 : F.Link).iso = (F.ob 0).zero 0 := rfl

open Classical in

def linkOf (X : C.Ob) (Y : D.Ob) (i : D.Arr) : F.Link :=
  if h : F.Dom X ∧ ((Arr.On (i)  (F.ob X)  (Y))) ∧ i.Iso then
    ⟨X, Y, h.1, i, h.2.1, h.2.2⟩ else 0

def link (X : C.Ob) : F.Link := F.linkOf X (F.ob X) (F.ob X).id

section
variable {X Y : C.Ob} {Z : D.Ob} {i : D.Arr}

theorem linkOf_eq (d : F.Dom X) (h : (Arr.On (i)  (F.ob X)  (Z))) (u : i.Iso) :
    F.linkOf X Z i = ⟨X, Z, d, i, h, u⟩ := by
  unfold linkOf; exact dite_eq_left ⟨d, h, u⟩
theorem src_linkOf (d : F.Dom X) (h : (Arr.On (i)  (F.ob X)  (Z))) (u : i.Iso) :
    (F.linkOf X Z i).src = X := by rw [F.linkOf_eq d h u]
@[simp] theorem src_link (d : F.Dom X) :
    (F.link X).src = X := F.src_linkOf d (by exact Iff.mpr on_iff ⟨src_id (ob F X), tgt_id (ob F X)⟩) (by exact iso_id (ob F X))
theorem tgt_linkOf (d : F.Dom X) (h : (Arr.On (i)  (F.ob X)  (Z))) (u : i.Iso) :
    (F.linkOf X Z i).tgt = Z := by rw [F.linkOf_eq d h u]
@[simp] theorem tgt_link (d : F.Dom X) :
    (F.link X).tgt = F.ob X := F.tgt_linkOf d (by exact Iff.mpr on_iff ⟨src_id (ob F X), tgt_id (ob F X)⟩) (by exact iso_id (ob F X))
theorem iso_linkOf (d : F.Dom X) (h : (Arr.On (i)  (F.ob X)  (Z))) (u : i.Iso) :
    (F.linkOf X Z i).iso = i := by rw [F.linkOf_eq d h u]
@[simp] theorem iso_link (d : F.Dom X) :
    (F.link X).iso = (F.ob X).id := F.iso_linkOf d (by exact Iff.mpr on_iff ⟨src_id (ob F X), tgt_id (ob F X)⟩) (by exact iso_id (ob F X))

theorem link_arr (h : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (F.link X).arr (F.link Y) f = F.arr f := by
  apply Link.arr_eq _ _ (by exact Eq.trans (And.left (Iff.mp on_iff h)) (Eq.symm (src_link F d))) (by exact Eq.trans (Eq.trans (src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff h)))) (Eq.symm (tgt_link F d)))
  (focus (rewrite [iso_link, iso_link, comp_id, id_comp]; rotate_left; exact Eq.trans (tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff h))); exact Eq.trans (src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff h))); exact e; exact d; with_reducible rfl))

@[simp] theorem link_cmp (l : F.Link) : (F.link l.src).cmp l = l.iso := by
  have h := Link.cmp_iso (F.link l.src) l (by exact src_link F (Link.dom l))
  rwa [iso_link F l.dom, comp_id (by exact Eq.trans (Link.src_cmp (link F (Link.src l)) l) (tgt_link F (Link.dom l)))] at h

theorem link_zero [F.StrictAdd] : F.link 0 = 0 := by
  apply Link.ext (by exact Eq.trans (src_link F (dom_zero F)) (Eq.symm (Link.src_zero F)))
  (focus (rewrite [iso_link, Link.iso_zero, ob_zero]; rotate_left; exact dom_zero F))
  refine Arr.ext rfl rfl (fun x => ?_)
  simpa using (0 : D.Ob).id_mem x

end

variable {F}
namespace Link

theorem ext_mono {l m n : F.Link} (h : l.src = m.src)
    (e : l.arr n f = m.arr n f) (u : (m.arr n f).Mono) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.src e
  apply eq_of_cmp h
  apply u.cancel (by exact Eq.trans (tgt_cmp l m) (Eq.symm (src_arr m n f))) (by exact Eq.trans (Eq.trans (tgt_id (tgt l)) k) (Eq.symm (src_arr m n f)))
  (focus (rewrite [comp_id, arr_cmp, e]; rotate_left; exact h; exact Eq.trans (src_arr m n f) (Eq.symm k); with_reducible rfl))

theorem ext_epi {l m n : F.Link} (h : l.src = m.src) (t : f.tgt = m.src)
    (e : n.arr l f = n.arr m f) (u : (n.arr m f).Epi) : l = m := by
  have k : l.tgt = m.tgt := by simpa using congrArg Arr.tgt e
  apply Eq.symm
  apply eq_of_cmp h.symm
  apply u.cancel (by exact Eq.trans (tgt_arr n m f) (Eq.symm (src_cmp m l))) (by exact Eq.trans (tgt_arr n m f) (Eq.symm (src_id (tgt m))))
  (focus (rewrite [id_comp, cmp_arr, e]; rotate_left; exact t; exact tgt_arr n m f; with_reducible rfl))

theorem ext_zero {l m : F.Link} (h : l.src = m.src) (k : l.tgt = m.tgt)
    (z : l.tgt.full = ⊥) : l = m := by
  refine ext h (Arr.ext (by exact Eq.trans (Eq.trans (src_iso l) (congrArg (fun x => F.5 x) h)) (Eq.symm (src_iso m))) (by exact Eq.trans (Eq.trans (tgt_iso l) k) (Eq.symm (tgt_iso m))) fun x => ?_)
  have a := l.iso_on.apply_mem x
  have b := m.iso_on.apply_mem x
  rw [← k] at b
  rw [z, Cut.mem_bot] at a b
  exact a.trans b.symm

theorem eq_zero {l : F.Link} (h : l.src = 0) (k : l.tgt = 0) : l = 0 :=
  ext_zero (by exact Eq.trans h (Eq.symm (src_zero F))) (by exact Eq.trans k (Eq.symm (tgt_zero F))) (by simp [k])

def step (l : F.Link) (f : C.Arr) (g : D.Arr) : F.Link :=
  F.linkOf f.tgt g.tgt ((Arr.comp (g)  ((Arr.comp (l.iso)  ((F.arr f).inv)))))

section
variable (l : F.Link) {g : D.Arr} (hf : f.src = l.src) (hg : g.src = l.tgt)
    (i : f.Iso) (j : g.Iso)
include hf hg i j

theorem src_step : (l.step f g).src = f.tgt :=
  F.src_linkOf (F.dom_iso i (by exact Eq.mpr (congrArg (fun x => F.1 x) hf) (dom l))) (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp g (Arr.comp (iso l) (inv (Map.arr F f)))) (Eq.trans (src_comp (iso l) (inv (Map.arr F f))) (Eq.trans (src_inv (Map.arr F f)) (Map.tgt_arr F f))), tgt_comp g (Arr.comp (iso l) (inv (Map.arr F f)))⟩) (by exact Iso.comp j (Iso.comp (isIso l) (Iso.inv (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) hf) (dom l)))) (Eq.trans (Eq.trans (tgt_inv (Map.arr F f)) (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) hf))) (Eq.symm (src_iso l)))) (Eq.trans (Eq.trans (tgt_comp (iso l) (inv (Map.arr F f))) (tgt_iso l)) (Eq.symm hg)))
theorem tgt_step : (l.step f g).tgt = g.tgt :=
  F.tgt_linkOf (F.dom_iso i (by exact Eq.mpr (congrArg (fun x => F.1 x) hf) (dom l))) (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp g (Arr.comp (iso l) (inv (Map.arr F f)))) (Eq.trans (src_comp (iso l) (inv (Map.arr F f))) (Eq.trans (src_inv (Map.arr F f)) (Map.tgt_arr F f))), tgt_comp g (Arr.comp (iso l) (inv (Map.arr F f)))⟩) (by exact Iso.comp j (Iso.comp (isIso l) (Iso.inv (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) hf) (dom l)))) (Eq.trans (Eq.trans (tgt_inv (Map.arr F f)) (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) hf))) (Eq.symm (src_iso l)))) (Eq.trans (Eq.trans (tgt_comp (iso l) (inv (Map.arr F f))) (tgt_iso l)) (Eq.symm hg)))
theorem iso_step : (l.step f g).iso = (Arr.comp (g)  ((Arr.comp (l.iso)  ((F.arr f).inv)))) :=
  F.iso_linkOf (F.dom_iso i (by exact Eq.mpr (congrArg (fun x => F.1 x) hf) (dom l))) (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp g (Arr.comp (iso l) (inv (Map.arr F f)))) (Eq.trans (src_comp (iso l) (inv (Map.arr F f))) (Eq.trans (src_inv (Map.arr F f)) (Map.tgt_arr F f))), tgt_comp g (Arr.comp (iso l) (inv (Map.arr F f)))⟩) (by exact Iso.comp j (Iso.comp (isIso l) (Iso.inv (Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) hf) (dom l)))) (Eq.trans (Eq.trans (tgt_inv (Map.arr F f)) (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) hf))) (Eq.symm (src_iso l)))) (Eq.trans (Eq.trans (tgt_comp (iso l) (inv (Map.arr F f))) (tgt_iso l)) (Eq.symm hg)))
theorem arr_step : l.arr (l.step f g) f = g := by
  apply arr_eq _ _ hf hg
  (focus (rewrite [iso_step, comp_assoc, comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (src_iso l) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) hf))); exact Map.iso_arr F i (Eq.mpr (congrArg (fun x => F.1 x) hf) (dom l)); exact hf; exact hg; exact i; exact j; with_reducible rfl))
end

instance : HasPlus F.Link :=
  ⟨fun l m => ⟨(HasPlus.plus (l.src)  (m.src)), (HasPlus.plus (l.tgt)  (m.tgt)), by exact dom_plus F (dom l) (dom m),
    (Arr.comp (((HasPlus.plus (l.iso)  (m.iso))))  (F.addator l.src m.src)), by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (HasPlus.plus (iso l) (iso m)) (addator F (src l) (src m))) (src_addator F (src l) (src m)), Eq.trans (tgt_comp (HasPlus.plus (iso l) (iso m)) (addator F (src l) (src m))) (Eq.trans (tgt_plus (iso l) (iso m)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt (iso m))) (tgt_iso l)) (congrArg (fun x => HasPlus.plus (tgt l) x) (tgt_iso m))))⟩, by exact Iso.comp (Iso.plus (isIso l) (isIso m)) (iso_addator F (dom l) (dom m)) (Eq.trans (tgt_addator F (src l) (src m)) (Eq.symm (Eq.trans (src_plus (iso l) (iso m)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src (iso m))) (src_iso l)) (congrArg (fun x => HasPlus.plus (ob F (src l)) x) (src_iso m))))))⟩⟩

@[simp] theorem src_plus (l m : F.Link) : ((HasPlus.plus (l)  (m))).src = (HasPlus.plus (l.src)  (m.src)) := rfl
@[simp] theorem tgt_plus (l m : F.Link) : ((HasPlus.plus (l)  (m))).tgt = (HasPlus.plus (l.tgt)  (m.tgt)) := rfl
theorem iso_plus (l m : F.Link) :
    ((HasPlus.plus (l)  (m))).iso = (Arr.comp (((HasPlus.plus (l.iso)  (m.iso))))  (F.addator l.src m.src)) := rfl

@[simp] theorem arr_fst (l m : F.Link) :
    ((HasPlus.plus (l)  (m))).arr l (l.src.fst m.src) = l.tgt.fst m.tgt := by
  apply arr_eq _ _ (by exact Eq.trans (src_fst (src l) (src m)) (Eq.symm (src_plus l m))) (by exact Eq.trans (src_fst (tgt l) (tgt m)) (Eq.symm (tgt_plus l m)))
  (focus (rewrite [iso_plus, ← comp_assoc, fst_plus, comp_assoc, src_iso, src_iso, fst_addator]; rotate_left; exact tgt_iso l; exact tgt_iso m; with_reducible rfl))

@[simp] theorem arr_snd (l m : F.Link) :
    ((HasPlus.plus (l)  (m))).arr m (l.src.snd m.src) = l.tgt.snd m.tgt := by
  apply arr_eq _ _ (by exact Eq.trans (src_snd (src l) (src m)) (Eq.symm (src_plus l m))) (by exact Eq.trans (src_snd (tgt l) (tgt m)) (Eq.symm (tgt_plus l m)))
  (focus (rewrite [iso_plus, ← comp_assoc, snd_plus, comp_assoc, src_iso, src_iso, snd_addator]; rotate_left; exact tgt_iso l; exact tgt_iso m; with_reducible rfl))

@[simp] theorem arr_inl (l m : F.Link) :
    l.arr ((HasPlus.plus (l)  (m))) (l.src.inl m.src) = l.tgt.inl m.tgt := by
  apply arr_eq _ _ (by exact src_inl (src l) (src m)) (by exact src_inl (tgt l) (tgt m))
  (focus (rewrite [iso_plus, comp_assoc, addator_inl, plus_inl, tgt_iso, tgt_iso]; rotate_left; exact src_iso l; exact src_iso m; exact dom l; exact dom m; with_reducible rfl))

@[simp] theorem arr_inr (l m : F.Link) :
    m.arr ((HasPlus.plus (l)  (m))) (l.src.inr m.src) = l.tgt.inr m.tgt := by
  apply arr_eq _ _ (by exact src_inr (src l) (src m)) (by exact src_inr (tgt l) (tgt m))
  (focus (rewrite [iso_plus, comp_assoc, addator_inr, plus_inr, tgt_iso, tgt_iso]; rotate_left; exact src_iso l; exact src_iso m; exact dom l; exact dom m; with_reducible rfl))

variable {X Y : C.Ob}
theorem arr_fst_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l)  (m))).arr l (X.fst Y) = l.tgt.fst m.tgt := by subst X Y; exact arr_fst l m
theorem arr_snd_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l)  (m))).arr m (X.snd Y) = l.tgt.snd m.tgt := by subst X Y; exact arr_snd l m
theorem arr_inl_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    l.arr ((HasPlus.plus (l)  (m))) (X.inl Y) = l.tgt.inl m.tgt := by subst X Y; exact arr_inl l m
theorem arr_inr_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    m.arr ((HasPlus.plus (l)  (m))) (X.inr Y) = l.tgt.inr m.tgt := by subst X Y; exact arr_inr l m

theorem arr_pair (l m n : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src))) (hg : (Arr.On (g)  (l.src)  (n.src))) :
    l.arr ((HasPlus.plus (m)  (n))) (f.pair g) = (l.arr m f).pair (l.arr n g) := by
  (focus (rewrite [pair, arr_add, arr_comp _ m, arr_comp _ n, arr_inl_of, arr_inr_of,
    pair, tgt_arr, tgt_arr]; rotate_left; exact And.right (Iff.mp on_iff hf); exact And.right (Iff.mp on_iff hg); exact And.right (Iff.mp on_iff hf); exact And.right (Iff.mp on_iff hg); exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hg), And.right (Iff.mp on_iff hg)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_inr (Arr.tgt f) (Arr.tgt g)) (And.right (Iff.mp on_iff hg)), Eq.trans (Eq.trans (tgt_inr (Arr.tgt f) (Arr.tgt g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt g)) (And.right (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src m) x) (And.right (Iff.mp on_iff hg))))) (Eq.symm (src_plus m n))⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hf), And.right (Iff.mp on_iff hf)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_inl (Arr.tgt f) (Arr.tgt g)) (And.right (Iff.mp on_iff hf)), Eq.trans (Eq.trans (tgt_inl (Arr.tgt f) (Arr.tgt g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt g)) (And.right (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src m) x) (And.right (Iff.mp on_iff hg))))) (Eq.symm (src_plus m n))⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Ob.inl (Arr.tgt f) (Arr.tgt g)) f) (And.left (Iff.mp on_iff hf)), Eq.trans (Eq.trans (tgt_comp (Ob.inl (Arr.tgt f) (Arr.tgt g)) f) (Eq.trans (tgt_inl (Arr.tgt f) (Arr.tgt g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt g)) (And.right (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src m) x) (And.right (Iff.mp on_iff hg)))))) (Eq.symm (src_plus m n))⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Ob.inr (Arr.tgt f) (Arr.tgt g)) g) (And.left (Iff.mp on_iff hg)), Eq.trans (Eq.trans (tgt_comp (Ob.inr (Arr.tgt f) (Arr.tgt g)) g) (Eq.trans (tgt_inr (Arr.tgt f) (Arr.tgt g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt g)) (And.right (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src m) x) (And.right (Iff.mp on_iff hg)))))) (Eq.symm (src_plus m n))⟩; with_reducible rfl))

theorem arr_copair (l m n : F.Link) (hf : (Arr.On (f)  (l.src)  (n.src))) (hg : (Arr.On (g)  (m.src)  (n.src))) :
    ((HasPlus.plus (l)  (m))).arr n (f.copair g) = (l.arr n f).copair (m.arr n g) := by
  (focus (rewrite [copair, arr_add, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    copair, src_arr, src_arr]; rotate_left; exact And.left (Iff.mp on_iff hf); exact And.left (Iff.mp on_iff hg); exact And.left (Iff.mp on_iff hf); exact And.left (Iff.mp on_iff hg); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_snd (Arr.src f) (Arr.src g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src l) x) (And.left (Iff.mp on_iff hg))))) (Eq.symm (src_plus l m)), Eq.trans (tgt_snd (Arr.src f) (Arr.src g)) (And.left (Iff.mp on_iff hg))⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hg), And.right (Iff.mp on_iff hg)⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_fst (Arr.src f) (Arr.src g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src l) x) (And.left (Iff.mp on_iff hg))))) (Eq.symm (src_plus l m)), Eq.trans (tgt_fst (Arr.src f) (Arr.src g)) (And.left (Iff.mp on_iff hf))⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hf), And.right (Iff.mp on_iff hf)⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp f (Ob.fst (Arr.src f) (Arr.src g))) (Eq.trans (src_fst (Arr.src f) (Arr.src g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src l) x) (And.left (Iff.mp on_iff hg)))))) (Eq.symm (src_plus l m)), Eq.trans (tgt_comp f (Ob.fst (Arr.src f) (Arr.src g))) (And.right (Iff.mp on_iff hf))⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp g (Ob.snd (Arr.src f) (Arr.src g))) (Eq.trans (src_snd (Arr.src f) (Arr.src g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src l) x) (And.left (Iff.mp on_iff hg)))))) (Eq.symm (src_plus l m)), Eq.trans (tgt_comp g (Ob.snd (Arr.src f) (Arr.src g))) (And.right (Iff.mp on_iff hg))⟩; with_reducible rfl))

theorem arr_plus (l m n p : F.Link)
    (hf : (Arr.On (f)  (l.src)  (n.src))) (hg : (Arr.On (g)  (m.src)  (p.src))) :
    ((HasPlus.plus (l)  (m))).arr ((HasPlus.plus (n)  (p))) ((HasPlus.plus (f)  (g))) = (HasPlus.plus (l.arr n f)  (m.arr p g)) := by
  (focus (rewrite [plus_eq_pair f, arr_pair, arr_comp _ l, arr_comp _ m, arr_fst_of, arr_snd_of,
    plus_eq_pair (l.arr n f), src_arr, src_arr]; rotate_left; exact And.left (Iff.mp on_iff hf); exact And.left (Iff.mp on_iff hg); exact And.left (Iff.mp on_iff hf); exact And.left (Iff.mp on_iff hg); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_snd (Arr.src f) (Arr.src g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src l) x) (And.left (Iff.mp on_iff hg))))) (Eq.symm (src_plus l m)), Eq.trans (tgt_snd (Arr.src f) (Arr.src g)) (And.left (Iff.mp on_iff hg))⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hg), And.right (Iff.mp on_iff hg)⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_fst (Arr.src f) (Arr.src g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src l) x) (And.left (Iff.mp on_iff hg))))) (Eq.symm (src_plus l m)), Eq.trans (tgt_fst (Arr.src f) (Arr.src g)) (And.left (Iff.mp on_iff hf))⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hf), And.right (Iff.mp on_iff hf)⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp f (Ob.fst (Arr.src f) (Arr.src g))) (Eq.trans (src_fst (Arr.src f) (Arr.src g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src l) x) (And.left (Iff.mp on_iff hg)))))) (Eq.symm (src_plus l m)), Eq.trans (tgt_comp f (Ob.fst (Arr.src f) (Arr.src g))) (And.right (Iff.mp on_iff hf))⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp g (Ob.snd (Arr.src f) (Arr.src g))) (Eq.trans (src_snd (Arr.src f) (Arr.src g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus (src l) x) (And.left (Iff.mp on_iff hg)))))) (Eq.symm (src_plus l m)), Eq.trans (tgt_comp g (Ob.snd (Arr.src f) (Arr.src g))) (And.right (Iff.mp on_iff hg))⟩; with_reducible rfl))

theorem cmp_plus (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    ((HasPlus.plus (l)  (m))).cmp ((HasPlus.plus (n)  (p))) = (HasPlus.plus (l.cmp n)  (m.cmp p)) := by
  (focus (rewrite [← arr_id_cmp _ _ rfl, src_plus, ← id_plus_id, arr_plus, arr_id_cmp, arr_id_cmp]; rotate_left; exact Eq.refl (src m); exact Eq.refl (src l); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (src l)) h) (Eq.symm h), Eq.trans (tgt_id (src l)) h⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (src m)) k) (Eq.symm k), Eq.trans (tgt_id (src m)) k⟩; with_reducible rfl))

theorem eq_plus {l m n : F.Link} (h : n.src = (HasPlus.plus (l.src)  (m.src)))
    (fst : n.arr l (l.src.fst m.src) = l.tgt.fst m.tgt)
    (snd : n.arr m (l.src.snd m.src) = l.tgt.snd m.tgt) : n = (HasPlus.plus (l)  (m)) := by
  have k : n.tgt = (HasPlus.plus (l.tgt)  (m.tgt)) := by simpa using congrArg Arr.src fst
  apply eq_of_cmp (by exact Eq.trans h (Eq.symm (src_plus l m)))
  apply tgt_plus_ext (X := l.tgt) (Y := m.tgt) (by exact Eq.trans (tgt_cmp n (HasPlus.plus l m)) (tgt_plus l m)) (by exact Eq.trans (tgt_id (tgt n)) k)
  · (focus (rewrite [comp_id, ← arr_fst, arr_cmp, fst, arr_fst]; rotate_left; exact Eq.trans h (Eq.symm (src_plus l m)); exact Eq.trans (src_fst (tgt l) (tgt m)) (Eq.symm k); with_reducible rfl))
  · (focus (rewrite [comp_id, ← arr_snd, arr_cmp, snd, arr_snd]; rotate_left; exact Eq.trans h (Eq.symm (src_plus l m)); exact Eq.trans (src_snd (tgt l) (tgt m)) (Eq.symm k); with_reducible rfl))

end Link

variable (F)
variable {X Y : C.Ob}

theorem iso_plus_link (d : F.Dom X) (e : F.Dom Y) :
    ((HasPlus.plus (F.link X)  (F.link Y))).iso = F.addator X Y := by
  (focus (rewrite [Link.iso_plus, iso_link, iso_link, id_plus_id, id_comp, src_link, src_link]; rotate_left; exact e; exact d; exact Eq.trans (tgt_addator F (Link.src (link F X)) (Link.src (link F Y))) (Eq.trans (congrArg (fun x => HasPlus.plus (F.5 x) (ob F (Link.src (link F Y)))) (src_link F d)) (congrArg (fun x => HasPlus.plus (F.5 X) (F.5 x)) (src_link F e))); exact e; exact d; with_reducible rfl))

theorem link_plus [F.StrictAdd] (d : F.Dom X) (e : F.Dom Y) :
    F.link ((HasPlus.plus (X)  (Y))) = (HasPlus.plus (F.link X)  (F.link Y)) := by
  apply Link.ext (by exact Eq.trans (src_link F (dom_plus F d e)) (Eq.symm (Eq.trans (Link.src_plus (link F X) (link F Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src (link F Y))) (src_link F d)) (congrArg (fun x => HasPlus.plus X x) (src_link F e))))))
  (focus (rewrite [iso_link, iso_plus_link, addator_eq_id, ob_plus]; rotate_left; exact d; exact e; exact d; exact e; exact d; exact e; exact dom_plus F d e; with_reducible rfl))

theorem addator_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    (Arr.comp (F.addator f.tgt g.tgt)  (F.arr (f.pair g))) = (F.arr f).pair (F.arr g) := by
  have s := Link.arr_iso (F.link f.src) ((HasPlus.plus (F.link f.tgt)  (F.link g.tgt)))
    (f := f.pair g) (by exact Eq.trans (Eq.trans (src_pair f g) h) (Eq.symm (Eq.trans (src_link F d) h)))
  (focus (rewrite [Link.arr_pair, link_arr, link_arr, iso_link, comp_id, iso_plus_link] at s; rotate_left; exact e; exact k; exact Eq.trans (Eq.trans (src_pair (arr F f) (arr F g)) (Eq.trans (src_arr F f) (congrArg (fun x => F.5 x) h))) (Eq.symm (congrArg (fun x => F.5 x) h)); exact d; exact Iff.mpr on_iff ⟨Eq.symm h, Eq.refl (tgt g)⟩; exact d; exact k; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact e; exact Iff.mpr on_iff ⟨Eq.trans h (Eq.symm (Eq.trans (src_link F d) h)), Eq.symm (src_link F e)⟩; exact Iff.mpr on_iff ⟨Eq.symm (Eq.trans (src_link F d) h), Eq.symm (src_link F k)⟩))
  exact s.symm

theorem copair_addator (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    (Arr.comp ((F.arr f).copair (F.arr g))  (F.addator f.src g.src)) = F.arr (f.copair g) := by
  have s := Link.arr_iso ((HasPlus.plus (F.link f.src)  (F.link g.src))) (F.link f.tgt)
    (f := f.copair g) (by exact Eq.trans (src_copair f g) (Eq.symm (Eq.trans (Link.src_plus (link F (src f)) (link F (src g))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src (link F (src g)))) (src_link F d)) (congrArg (fun x => HasPlus.plus (src f) x) (src_link F e))))))
  (focus (rewrite [Link.arr_copair, link_arr, link_arr, iso_link, id_comp, iso_plus_link] at s; rotate_left; exact d; exact e; exact Eq.trans (Eq.trans (tgt_arr F (copair f g)) (congrArg (fun x => F.5 x) (Eq.trans (tgt_copair f g) h))) (Eq.symm (congrArg (fun x => F.5 x) h)); exact k; exact Iff.mpr on_iff ⟨Eq.refl (src g), Eq.symm h⟩; exact e; exact k; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact k; exact Iff.mpr on_iff ⟨Eq.symm (src_link F d), Eq.trans h (Eq.symm (Eq.trans (src_link F k) h))⟩; exact Iff.mpr on_iff ⟨Eq.symm (src_link F e), Eq.symm (Eq.trans (src_link F k) h)⟩))
  exact s

theorem addator_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    (Arr.comp (F.addator f.tgt g.tgt)  (F.arr ((HasPlus.plus (f)  (g))))) =
      (Arr.comp (((HasPlus.plus (F.arr f)  (F.arr g))))  (F.addator f.src g.src)) := by
  have s := Link.arr_iso ((HasPlus.plus (F.link f.src)  (F.link g.src))) ((HasPlus.plus (F.link f.tgt)  (F.link g.tgt)))
    (f := (HasPlus.plus (f)  (g))) (by exact Eq.trans (src_plus f g) (Eq.symm (Eq.trans (Link.src_plus (link F (src f)) (link F (src g))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src (link F (src g)))) (src_link F d)) (congrArg (fun x => HasPlus.plus (src f) x) (src_link F k))))))
  (focus (rewrite [Link.arr_plus, link_arr, link_arr, iso_plus_link, iso_plus_link] at s; rotate_left; exact e; exact j; exact d; exact k; exact Iff.mpr on_iff ⟨Eq.refl (src g), Eq.refl (tgt g)⟩; exact k; exact j; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact e; exact Iff.mpr on_iff ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact Iff.mpr on_iff ⟨Eq.symm (src_link F k), Eq.symm (src_link F j)⟩))
  exact s.symm

variable [F.StrictAdd]

theorem arr_pair (h : f.src = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  (focus (rewrite [← addator_pair, addator_eq_id, id_comp]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (tgt_arr F (pair f g)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_pair f g)) (ob_plus F e k)))); exact e; exact k; exact h; exact d; exact e; exact k; with_reducible rfl))

theorem arr_copair (h : f.tgt = g.tgt)
    (d : F.Dom f.src) (e : F.Dom g.src) (k : F.Dom f.tgt) :
    F.arr (f.copair g) = (F.arr f).copair (F.arr g) := by
  (focus (rewrite [← copair_addator, addator_eq_id, comp_id]; rotate_left; exact Eq.trans (src_copair (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (arr F g))) (src_arr F f)) (congrArg (fun x => HasPlus.plus (ob F (src f)) x) (src_arr F g))); exact d; exact e; exact h; exact d; exact e; exact k; with_reducible rfl))

theorem arr_plus
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (j : F.Dom g.tgt) :
    F.arr ((HasPlus.plus (f)  (g))) = (HasPlus.plus (F.arr f)  (F.arr g)) := by
  have h := F.addator_plus d e k j
  (focus (rewrite [addator_eq_id, addator_eq_id, id_comp, comp_id] at h; rotate_left; exact Eq.trans (src_plus (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (arr F g))) (src_arr F f)) (congrArg (fun x => HasPlus.plus (ob F (src f)) x) (src_arr F g))); (focus (rename_i auxH0; exact Eq.trans (tgt_arr F (HasPlus.plus f g)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_plus f g)) (ob_plus F e j)))); exact d; exact k; exact e; exact j))
  exact h

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.PP
section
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
    F.cut U ≤ (F.arr f).src.full := by rw [src_arr]; (focus (rename_i auxH0; exact cut_le_full F d u))
theorem cut_le_tgt (d : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut U ≤ (F.arr f).tgt.full := by rw [tgt_arr]; (focus (rename_i auxH0; exact cut_le_full F d u))

theorem cut_inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := PP.inf _ _ d u v
theorem cut_map (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) := PP.map _ _ d e u
theorem cut_comap (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) := PP.comap _ _ d e u
theorem cut_im (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.im = (F.arr f).im := by (focus (rewrite [im, cut_map, cut_full, map_full]; rotate_left; exact src_arr F f; exact d; exact d; exact e; exact le_refl (full (src f)); with_reducible rfl))
theorem cut_ker (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.ker = (F.arr f).ker := by (focus (rewrite [ker, cut_comap, cut_bot, comap_bot]; rotate_left; exact d; exact e; exact Cut.wt_bot_le (full (tgt f)); with_reducible rfl))

instance (priority := 100) : F.MidExact where
  mid h d e k := by
    have m := h.mid
    exact ⟨by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_arr F auxH1) (congrArg (fun x => F.5 x) m)) (Eq.symm (src_arr F auxH0)))), by rw [← cut_im F d e, h.eq, cut_ker F (m ▸ e) k]⟩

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
  (focus (rewrite [arr, im_comp, Epi.im_comp]; rotate_left; exact Iso.epi (Iso.inv (isIso l)); exact Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) h))); with_reducible rfl))

theorem ker_arr (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    (l.arr m f).ker = l.iso.map (F.arr f).ker := by
  (focus (rewrite [arr, Mono.ker_comp, ker_comp, Iso.comap_inv]; rotate_left; exact isIso l; exact Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff h))))); exact Iso.mono (isIso m); exact Eq.trans (Eq.trans (tgt_comp (Map.arr F f) (inv (iso l))) (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff h))))) (Eq.symm (src_iso m)); with_reducible rfl))

private theorem exact_arr_aux (l m n : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (hg : (Arr.On (g)  (m.src)  (n.src))) (h : Exact (F.arr f) (F.arr g)) :
    Exact (l.arr m f) (m.arr n g) :=
  ⟨by exact Eq.trans (tgt_arr l m f) (Eq.symm (src_arr m n g)), by (focus (rewrite [im_arr, ker_arr, h.eq]; rotate_left; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hg), And.right (Iff.mp on_iff hg)⟩; exact And.left (Iff.mp on_iff hf); with_reducible rfl))⟩

theorem exact_arr [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (hg : (Arr.On (g)  (m.src)  (n.src))) (h : Exact f g) :
    Exact (l.arr m f) (m.arr n g) :=
  exact_arr_aux l m n hf hg (F.exact_arr h (by exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hf))) (dom m)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hg))) (dom n)))

theorem shortExact_arr [F.ExactOn] (l m n : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (hg : (Arr.On (g)  (m.src)  (n.src))) (h : ShortExact f g) :
    ShortExact (l.arr m f) (m.arr n g) := by
  have k := F.shortExact_arr h (by exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hf))) (dom m)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hg))) (dom n))
  have := k.mono
  have := k.epi
  exact ⟨exact_arr_aux l m n hf hg k.toExact, by unfold arr; (focus (rename_i auxH0; exact Mono.comp (Iso.mono (isIso m)) (Mono.comp auxH0 (Iso.mono (Iso.inv (isIso l))) (Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hf))))))) (Eq.trans (Eq.trans (tgt_comp (Map.arr F f) (inv (iso l))) (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hf))))) (Eq.symm (src_iso m))))), by unfold arr; exact Epi.comp (Iso.epi (isIso n)) (Epi.comp this (Iso.epi (Iso.inv (isIso m))) (Eq.trans (Eq.trans (tgt_inv (iso m)) (src_iso m)) (Eq.symm (Eq.trans (Map.src_arr F g) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hg))))))) (Eq.trans (Eq.trans (tgt_comp (Map.arr F g) (inv (iso m))) (Eq.trans (Map.tgt_arr F g) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hg))))) (Eq.symm (src_iso n)))⟩

theorem mono_arr [F.MidExact] (l m : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (h : f.Mono) : (l.arr m f).Mono := by unfold arr; (focus (rename_i auxH0; exact Mono.comp (Iso.mono (isIso m)) (Mono.comp (Map.mono_arr F h (Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l)) (Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hf))) (dom m))) (Iso.mono (Iso.inv (isIso l))) (Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hf))))))) (Eq.trans (Eq.trans (tgt_comp (Map.arr F f) (inv (iso l))) (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hf))))) (Eq.symm (src_iso m)))))

theorem epi_arr [F.MidExact] (l m : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (h : f.Epi) : (l.arr m f).Epi := by unfold arr; (focus (rename_i auxH0; exact Epi.comp (Iso.epi (isIso m)) (Epi.comp (Map.epi_arr F h (Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l)) (Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hf))) (dom m))) (Iso.epi (Iso.inv (isIso l))) (Eq.trans (Eq.trans (tgt_inv (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff hf))))))) (Eq.trans (Eq.trans (tgt_comp (Map.arr F f) (inv (iso l))) (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hf))))) (Eq.symm (src_iso m)))))

variable [F.PP]

theorem cut_le_full (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := by
  unfold cut; (focus (rename_i auxH0; exact le_trans (map_le_full (iso l) (Map.cut F (U ⊓ full (src l)))) (Eq.mpr (congrArg (fun x => full x ≤ full (tgt l)) (tgt_iso l)) (le_refl (full (tgt l))))))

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
  (focus (rewrite [← Mono.map_inf, ← F.cut_inf l.dom, inf_inf_inf_comm U _ V, inf_idem]; rotate_left; exact inf_le_right; exact inf_le_right; exact Iso.mono (isIso l); with_reducible rfl))

@[simp] theorem cut_full (l : F.Link) : l.cut l.src.full = l.tgt.full := by
  (focus (rewrite [cut_eq, F.cut_full, map_full, Epi.im, tgt_iso]; rotate_left; exact Iso.epi (isIso l); exact src_iso l; exact dom l; exact le_refl (full (src l)); with_reducible rfl))

theorem cut_full_of (l : F.Link) (h : X = l.src) :
    l.cut X.full = l.tgt.full := h ▸ cut_full l

theorem comap_cut (l : F.Link) (U : C.Cut) :
    l.iso.comap (l.cut U) = F.cut (U ⊓ l.src.full) := by
  (focus (rewrite [cut, Mono.comap_map]; rotate_left; exact Iso.mono (isIso l); (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => Map.cut F (U ⊓ full (src l)) ≤ full x) (src_iso l)) (Map.cut_le_full F (dom l) inf_le_right))); with_reducible rfl))

theorem cut_map (l m : F.Link) (U : C.Cut) (h : (Arr.On (f)  (l.src)  (m.src))) :
    m.cut (f.map U) = (l.arr m f).map (l.cut U) := by
  (focus (rewrite [cut_eq, cut, ← map_comp, arr_iso, map_comp, ← F.cut_map, ← h.src, map_inf_src]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff h))) (dom l); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff h))) (dom m); exact le_trans inf_le_right (Eq.mpr (congrArg (fun x => full (src l) ≤ full x) (And.left (Iff.mp on_iff h))) (le_refl (full (src l)))); exact And.left (Iff.mp on_iff h); exact le_trans (map_le_full f U) (Eq.mpr (congrArg (fun x => full x ≤ full (src m)) (And.right (Iff.mp on_iff h))) (le_refl (full (src m)))); with_reducible rfl))

theorem cut_comap (l m : F.Link) (U : C.Cut) (h : (Arr.On (f)  (l.src)  (m.src))) :
    l.cut (f.comap U) = (l.arr m f).comap (m.cut U) := by
  apply (l.isIso.epi.comap_inj (by (focus (rename_i auxH0; exact le_trans (cut_le_full l (comap f U)) (Eq.mpr (congrArg (fun x => full (tgt l) ≤ full x) (tgt_iso l)) (le_refl (full (tgt l))))))) (by (focus (rename_i auxH0; exact le_trans (comap_le_full (arr l m f) (cut m U)) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (Arr.tgt (iso l))) (src_arr l m f)) (congrArg (fun x => full (tgt l) ≤ full x) (tgt_iso l))) (le_refl (full (tgt l)))))))).mp
  (focus (rewrite [comap_cut, inf_eq_left.mpr, ← comap_comp, arr_iso, comap_comp, comap_cut,
    ← F.cut_comap, ← h.tgt, comap_inf_tgt]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff h))) (dom l); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff h))) (dom m); exact le_trans inf_le_right (Eq.mpr (congrArg (fun x => full (src m) ≤ full x) (And.right (Iff.mp on_iff h))) (le_refl (full (src m)))); exact Eq.trans (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff h)))) (Eq.symm (src_iso m)); exact And.left (Iff.mp on_iff h); exact Eq.trans (tgt_iso l) (Eq.symm (src_arr l m f)); exact le_trans (comap_le_full f U) (Eq.mpr (congrArg (fun x => full x ≤ full (src l)) (And.left (Iff.mp on_iff h))) (le_refl (full (src l)))); with_reducible rfl))

theorem cut_im (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    m.cut f.im = (l.arr m f).im := by
  (focus (rewrite [cut_eq, F.cut_im, im_arr]; rotate_left; exact And.left (Iff.mp on_iff h); exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff h))) (dom l); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff h))) (dom m); exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full (src m)) (And.right (Iff.mp on_iff h))) (le_refl (full (src m)))); with_reducible rfl))

theorem cut_ker (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    l.cut f.ker = (l.arr m f).ker := by
  (focus (rewrite [cut_eq, F.cut_ker, ker_arr]; rotate_left; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff h), And.right (Iff.mp on_iff h)⟩; exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff h))) (dom l); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff h))) (dom m); exact le_trans (ker_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full (src l)) (And.left (Iff.mp on_iff h))) (le_refl (full (src l)))); with_reducible rfl))

theorem cmp_cut (l m : F.Link) (U : C.Cut) (h : l.src = m.src) :
    (l.cmp m).map (l.cut U) = m.cut U := by
  unfold cut
  (focus (rewrite [← map_comp, cmp_iso, h]; rotate_left; exact h; with_reducible rfl))

theorem cut_box (l m : F.Link) (U V : C.Cut) (h : X = l.src) (k : Y = m.src) :
    ((HasPlus.plus (l)  (m))).cut (X.box Y U V) = l.tgt.box m.tgt (l.cut U) (m.cut V) := by
  (focus (rewrite [box, cut_sup, cut_map l, cut_map m, arr_inl_of, arr_inr_of, box]; rotate_left; exact h; exact k; exact h; exact k; exact Iff.mpr on_iff ⟨Eq.trans (src_inr X Y) k, Eq.trans (Eq.trans (tgt_inr X Y) (Eq.trans (congrArg (fun x => HasPlus.plus x Y) h) (congrArg (fun x => HasPlus.plus (src l) x) k))) (Eq.symm (src_plus l m))⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_inl X Y) h, Eq.trans (Eq.trans (tgt_inl X Y) (Eq.trans (congrArg (fun x => HasPlus.plus x Y) h) (congrArg (fun x => HasPlus.plus (src l) x) k))) (Eq.symm (src_plus l m))⟩; with_reducible rfl))

theorem cut_graph (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    ((HasPlus.plus (l)  (m))).cut f.graph = (l.arr m f).graph := by
  (focus (rewrite [graph, cut_im l, arr_pair, arr_id_of, graph, src_arr]; rotate_left; exact And.left (Iff.mp on_iff h); exact Iff.mpr on_iff ⟨Eq.trans (src_id (Arr.src f)) (And.left (Iff.mp on_iff h)), Eq.trans (tgt_id (Arr.src f)) (And.left (Iff.mp on_iff h))⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff h), And.right (Iff.mp on_iff h)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_pair (Ob.id (Arr.src f)) f) (Eq.trans (src_id (Arr.src f)) (And.left (Iff.mp on_iff h))), Eq.trans (Eq.trans (tgt_pair (Ob.id (Arr.src f)) f) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt f)) (Eq.trans (tgt_id (Arr.src f)) (And.left (Iff.mp on_iff h)))) (congrArg (fun x => HasPlus.plus (src l) x) (And.right (Iff.mp on_iff h))))) (Eq.symm (src_plus l m))⟩; with_reducible rfl))

end Link

section
variable [F.PP]

theorem link_cut (d : F.Dom X) (u : U ≤ X.full) : (F.link X).cut U = F.cut U := by
  (focus (rewrite [Link.cut_eq, iso_link, map_id, inf_eq_left.mpr]; rotate_left; (focus (rename_i auxH0; exact cut_le_full F d u)); exact d; exact le_trans u (Eq.mpr (congrArg (fun x => full X ≤ full x) (src_link F d)) (le_refl (full X))); with_reducible rfl))

theorem addator_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.addator X Y).map (F.cut (X.box Y U V)) =
      (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  (focus (rewrite [← iso_plus_link, ← Link.cut_eq, Link.cut_box, link_cut, link_cut, tgt_link, tgt_link]; rotate_left; exact e; exact d; exact e; exact v; exact d; exact u; exact Eq.symm (src_link F d); exact Eq.symm (src_link F e); exact le_trans (box_le_full X Y U V) (Eq.mpr (congrArg (fun x => full (HasPlus.plus X Y) ≤ full x) (Eq.trans (Link.src_plus (link F X) (link F Y)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src (link F Y))) (src_link F d)) (congrArg (fun x => HasPlus.plus X x) (src_link F e))))) (le_refl (full (HasPlus.plus X Y)))); exact d; exact e; with_reducible rfl))

theorem addator_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.addator f.src f.tgt).map (F.cut f.graph) = (F.arr f).graph := by
  (focus (rewrite [← iso_plus_link, ← Link.cut_eq, Link.cut_graph, link_arr]; rotate_left; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact e; exact Iff.mpr on_iff ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact le_trans (graph_le_full f) (Eq.mpr (congrArg (fun x => full (HasPlus.plus (src f) (tgt f)) ≤ full x) (Eq.trans (Link.src_plus (link F (src f)) (link F (tgt f))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src (link F (tgt f)))) (src_link F d)) (congrArg (fun x => HasPlus.plus (src f) x) (src_link F e))))) (le_refl (full (HasPlus.plus (src f) (tgt f))))); exact d; exact e; with_reducible rfl))

variable [F.StrictAdd]

theorem cut_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (X.box Y U V) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  (focus (rewrite [box, cut_sup, cut_map, cut_map, arr_inl, arr_inr, box]; rotate_left; exact d; exact e; exact d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_inr X Y)) e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_inr X Y)) (dom_plus F d e); exact le_trans v (Eq.mpr (congrArg (fun x => full Y ≤ full x) (src_inr X Y)) (le_refl (full Y))); exact Eq.mpr (congrArg (fun x => F.1 x) (src_inl X Y)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_inl X Y)) (dom_plus F d e); exact le_trans u (Eq.mpr (congrArg (fun x => full X ≤ full x) (src_inl X Y)) (le_refl (full X))); with_reducible rfl))

theorem cut_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.graph = (F.arr f).graph := by
  (focus (rewrite [graph, cut_im, arr_pair, arr_id, graph, src_arr]; rotate_left; exact d; exact src_id (src f); exact Eq.mpr (congrArg (fun x => F.1 x) (src_id (src f))) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_id (src f))) d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_pair (Ob.id (src f)) f) (src_id (src f)))) d; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_pair (Ob.id (src f)) f) (congrArg (fun x => HasPlus.plus x (tgt f)) (tgt_id (src f))))) (dom_plus F d e); with_reducible rfl))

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
  short h d e k := G.shortExact_arr (F.shortExact_arr h d.1 e.1 k.1) (by (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (src_arr F auxH1)) (And.right (Iff.mp (comp_dom G F (src auxH1)) d))))) (by (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH1)) (And.right (Iff.mp (comp_dom G F (tgt auxH1)) e))))) (by (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH0)) (And.right (Iff.mp (comp_dom G F (tgt auxH0)) k)))))

instance [F.MidExact] [G.MidExact] : (G.comp F).MidExact where
  mid h d e k := G.exact_arr (F.exact_arr h d.1 e.1 k.1) (by (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (src_arr F auxH1)) (And.right (Iff.mp (comp_dom G F (src auxH1)) d))))) (by (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH1)) (And.right (Iff.mp (comp_dom G F (tgt auxH1)) e))))) (by (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH0)) (And.right (Iff.mp (comp_dom G F (tgt auxH0)) k)))))

instance [F.PP] [G.PP] : (G.comp F).PP where
  cut U := G.cut (F.cut U)
  bot := by simp
  sup _ _ := by simp [cut_sup]
  full _ d := by (focus (rewrite [F.cut_full, G.cut_full, comp_ob]; rotate_left; (focus (rename_i auxH0; exact And.right (Iff.mp (comp_dom G F auxH0) d))); (focus (rename_i auxH0; exact And.left (Iff.mp (comp_dom G F auxH0) d))); with_reducible rfl))
  inf _ _ _ d _ _ := by (focus (rewrite [F.cut_inf d.1, G.cut_inf d.2]; rotate_left; (focus (rename_i auxH6 _ auxH4 _ auxH2 auxH1 _; exact cut_le_full F (And.left (Iff.mp (comp_dom G F auxH2) d)) auxH1)); (focus (rename_i auxH6 _ _ auxH3 auxH2 _ auxH0; exact cut_le_full F (And.left (Iff.mp (comp_dom G F auxH2) d)) auxH0)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); with_reducible rfl))
  map _ _ _ _ _ := by (focus (rewrite [F.cut_map, G.cut_map, comp_arr]; rotate_left; (focus (rename_i auxH4 _ auxH2 _ _; exact Eq.mpr (congrArg (fun x => G.1 x) (src_arr F auxH4)) (And.right (Iff.mp (comp_dom G F (src auxH4)) auxH2)))); (focus (rename_i auxH4 _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH4)) (And.right (Iff.mp (comp_dom G F (tgt auxH4)) auxH1)))); (focus (rename_i auxH6 _ auxH4 auxH3 auxH2 _ auxH0; exact cut_le_src F (And.left (Iff.mp (comp_dom G F (src auxH4)) auxH2)) auxH0)); (focus (rename_i auxH4 _ auxH2 _ _; exact And.left (Iff.mp (comp_dom G F (src auxH4)) auxH2))); (focus (rename_i auxH4 _ _ auxH1 _; exact And.left (Iff.mp (comp_dom G F (tgt auxH4)) auxH1))); (focus (rename_i auxH0; exact auxH0)); with_reducible rfl))
  comap _ _ _ _ _ := by (focus (rewrite [F.cut_comap, G.cut_comap, comp_arr]; rotate_left; (focus (rename_i auxH4 _ auxH2 _ _; exact Eq.mpr (congrArg (fun x => G.1 x) (src_arr F auxH4)) (And.right (Iff.mp (comp_dom G F (src auxH4)) auxH2)))); (focus (rename_i auxH4 _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH4)) (And.right (Iff.mp (comp_dom G F (tgt auxH4)) auxH1)))); (focus (rename_i auxH6 _ auxH4 auxH3 _ auxH1 auxH0; exact cut_le_tgt F (And.left (Iff.mp (comp_dom G F (tgt auxH4)) auxH1)) auxH0)); (focus (rename_i auxH4 _ auxH2 _ _; exact And.left (Iff.mp (comp_dom G F (src auxH4)) auxH2))); (focus (rename_i auxH4 _ _ auxH1 _; exact And.left (Iff.mp (comp_dom G F (tgt auxH4)) auxH1))); (focus (rename_i auxH0; exact auxH0)); with_reducible rfl))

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
  rw [Cut.extend_single _ p.piece_bot u, piece, ite_eq_left d]

abbrev pp : F.PP where
  cut := Cut.extend p.piece
  bot := Cut.extend_bot _
  full _ d := by (focus (rewrite [p.extend_eq d, p.full d]; rotate_left; (focus (rename_i auxH0; exact le_refl (Ob.full auxH0))); with_reducible rfl))
  sup := Cut.extend_sup _ p.piece_bot (by
    intro X U V u v
    by_cases d : F.Dom X
    · simpa [piece, d] using p.sup d u v
    · simp [piece, d])
  inf _ _ _ d _ _ := by (focus (rewrite [p.extend_eq d, p.extend_eq d, p.extend_eq d, p.inf d]; rotate_left; (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH4 auxH3 auxH2 auxH1 _; exact le_trans inf_le_left auxH1)); with_reducible rfl))
  map _ _ d e _ := by (focus (rewrite [p.extend_eq e, p.extend_eq d, p.map]; rotate_left; exact d; exact e; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH2 auxH1 _; exact map_le_full auxH2 auxH1)); with_reducible rfl))
  comap _ _ d e _ := by (focus (rewrite [p.extend_eq d, p.extend_eq e, p.comap]; rotate_left; exact d; exact e; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH2 auxH1 _; exact comap_le_full auxH2 auxH1)); with_reducible rfl))

theorem cut_eq (d : F.Dom X) (u : U ≤ X.full) :
    letI := p.pp
    F.cut U = p.cut X U := p.extend_eq d u

end PPData

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.Total
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_idT (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id (F.dom_all _)

theorem arr_addT (p : f.Par g) : F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add p (F.dom_all _) (F.dom_all _)

theorem arr_compT (m : f.tgt = g.src) : F.arr ((Arr.comp (g)  (f))) = (Arr.comp (F.arr g)  (F.arr f)) :=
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
    (Arr.comp (F.addator X Y)  (F.arr (X.inl Y))) = (F.ob X).inl (F.ob Y) :=
  F.addator_inl (F.dom_all _) (F.dom_all _)

theorem addator_inrT (X : C.Ob) (Y : C.Ob) :
    (Arr.comp (F.addator X Y)  (F.arr (X.inr Y))) = (F.ob X).inr (F.ob Y) :=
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

theorem addator_eq_idT (X : C.Ob) (Y : C.Ob) : F.addator X Y = ((HasPlus.plus (F.ob X)  (F.ob Y))).id :=
  F.addator_eq_id (F.dom_all _) (F.dom_all _)

theorem ob_plusT (X : C.Ob) (Y : C.Ob) : F.ob ((HasPlus.plus (X)  (Y))) = (HasPlus.plus (F.ob X)  (F.ob Y)) :=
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
end
-- Cat.Length.MapDefs
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {C D : Sheet} (F : C.Map D) [F.PP]

def Preserves (q : C.Charge) (r : D.Charge) : Prop :=
  ∀ ⦃X U⦄, F.Dom X → U ≤ X.full → r (F.cut U) = q U

class LengthPreserving [C.Length] [D.Length] : Prop where
  len_cut {X U} : F.Dom X → U ≤ X.full → len (F.cut U) = len U

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Length.Map
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C D E : Sheet} {F : C.Map D} {G : D.Map E} [F.PP] [G.PP]
  {X : C.Ob} {U V : C.Cut} {f : C.Arr}

namespace Preserves
variable {q : C.Charge} {r : D.Charge} {s : E.Charge}
  (p : F.Preserves q r)
include p

theorem obj (d : F.Dom X) : r.obj (F.ob X) = q.obj X := by
  rw [← r.full, ← F.cut_full d]
  exact p d le_rfl

theorem arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    r.arr (F.arr f) = q.arr f := by
  rw [← r.im, ← F.cut_im d e]
  exact p e f.im_le_full

theorem gap (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    r.gap (F.cut U) (F.cut V) = q.gap U V := by
  rw [Charge.gap, ← F.cut_inf d u v, p d u, p d (inf_le_left.trans u), Charge.gap]

theorem link (l : F.Link) (u : U ≤ l.src.full) : r (l.cut U) = q U := by
  rw [l.cut_eq u, r.map_mono_arr l.isIso.mono, p l.dom u]
  rw [l.iso_on.src]; exact F.cut_le_full l.dom u

theorem link_obj (l : F.Link) : r.obj l.tgt = q.obj l.src := by
  rw [← r.full, ← l.cut_full]
  exact p.link l le_rfl

theorem link_arr (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    r.arr (l.arr m f) = q.arr f := by
  rw [← r.im, ← l.cut_im m h]
  exact p.link m (h.tgt ▸ f.im_le_full)

theorem link_gap (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    r.gap (l.cut U) (l.cut V) = q.gap U V := by
  rw [Charge.gap, ← l.cut_inf, p.link l u, p.link l (inf_le_left.trans u), Charge.gap]

omit p

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → r.obj (F.ob Y) = q.obj Y) :
    F.Preserves q r := by
  intro X U d u
  have e : F.Dom (X.incl U).tgt := by simpa
  have b : F.Dom (X.incl U).src := ClosedSub.sub_closed (X.mono_incl U) e
  rw [← Ob.im_incl u, F.cut_im b e, r.im,
    r.arr_mono (F.mono_arr (X.mono_incl U) b e), src_arr, h _ b,
    q.im, q.arr_mono (X.mono_incl U)]

theorem comp (g : G.Preserves r s) (h : F.Preserves q r) :
    (G.comp F).Preserves q s := fun _ _ d u =>
  (g d.2 (F.cut_le_full d.1 u)).trans (h d.1 u)

end Preserves

variable [C.Length] [D.Length]

instance (P : C.Ob → Prop) [AdditiveDomain P] :
    (inclusion P).LengthPreserving := ⟨fun _ _ => rfl⟩

theorem lengthPreserving_iff : F.LengthPreserving ↔
    F.Preserves (Length.charge C) (Length.charge D) :=
  ⟨fun h _ _ => h.len_cut, fun h => ⟨fun d u => h d u⟩⟩

theorem LengthPreserving.of_rk [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → (F.ob Y).rk = Y.rk) : F.LengthPreserving :=
  lengthPreserving_iff.mpr (.of_obj h)

variable (F) [F.LengthPreserving]

theorem preserves_length : F.Preserves (Length.charge C) (Length.charge D) :=
  lengthPreserving_iff.mp inferInstance

theorem len_cut (d : F.Dom X) (u : U ≤ X.full) : len (F.cut U) = len U :=
  F.preserves_length d u

theorem rk_ob (d : F.Dom X) : (F.ob X).rk = X.rk :=
  F.preserves_length.obj d

theorem len_arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    len (F.arr f) = len f :=
  F.preserves_length.arr d e

theorem gap_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (F.cut U) (F.cut V) = gap U V :=
  F.preserves_length.gap d u v

theorem dist_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    dist (F.cut U) (F.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, F.gap_cut d u v, F.gap_cut d v u, Cut.dist_eq, d1_eq]

theorem lipschitzOn_cut (d : F.Dom X) :
    LipschitzOnWith 1 F.cut (Set.Iic X.full) :=
  .of_dist_le_mul fun _ u _ v => by rw [F.dist_cut d u v]; simp

theorem reflects_of_length [C.Ranked] : F.Reflects where
  le_of d _ _ u v h := le_of_gap (by rw [← F.gap_cut d u v, gap_of_le h])

instance [E.Length] [G.LengthPreserving] : (G.comp F).LengthPreserving :=
  lengthPreserving_iff.mpr (G.preserves_length.comp F.preserves_length)

namespace Link
variable {F}

theorem len_cut (l : F.Link) (u : U ≤ l.src.full) : len (l.cut U) = len U :=
  F.preserves_length.link l u

theorem rk_tgt (l : F.Link) : l.tgt.rk = l.src.rk :=
  F.preserves_length.link_obj l

theorem len_arr (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    len (l.arr m f) = len f :=
  F.preserves_length.link_arr l m h

theorem gap_cut (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    gap (l.cut U) (l.cut V) = gap U V :=
  F.preserves_length.link_gap l u V

theorem dist_cut (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    dist (l.cut U) (l.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, l.gap_cut u V, l.gap_cut v U, Cut.dist_eq, d1_eq]

theorem gap_cut_le (l : F.Link) (U V : C.Cut) : gap (l.cut U) (l.cut V) ≤ gap U V := by
  rw [← l.cut_inf_src U, ← l.cut_inf_src V, l.gap_cut inf_le_right]
  exact gap_inf_right_le ..

theorem lipschitz_cut (l : F.Link) : LipschitzWith 1 l.cut :=
  .of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul]
    exact add_le_add (l.gap_cut_le u v) (l.gap_cut_le v u)

end Link
end Conjectures.Bsd.SeedC03.Sheet.Map
end
