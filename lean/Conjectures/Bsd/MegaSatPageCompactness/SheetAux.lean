import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10

/- SPDX-License-Identifier: Apache-2.0
Helper lemmas on `SeedC03.Sheet`, `Arr`, `Cut`, `Map`, `Link`, `Tensor`,
and `RectTemplate`, adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(`Cat/{Basic,Plus,Sub,Image,Length/Basic,Tensor/*,Maps/*}.lean`) for
`Conjectures.Bsd.MegaSatPageCompactness`.
-/

noncomputable section
namespace Conjectures.Bsd.MegaSatPageCompactness.SheetAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {C D E : Sheet}

/-! ## Elementary `Cut` lemmas -/

lemma cut_ext {U V : C.Cut} (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V :=
  Cut.sg_injective (AddSubgroup.ext h)

lemma mem_full {X : C.Ob} {x : C.El} : x ∈ X.full ↔ x ∈ C.fiber X := Iff.rfl

lemma mem_bot_iff {x : C.El} : x ∈ (⊥ : C.Cut) ↔ x = 0 := AddSubgroup.mem_bot

lemma mem_inf_iff {U V : C.Cut} {x : C.El} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

lemma zero_mem_cut (U : C.Cut) : (0 : C.El) ∈ U := U.sg.zero_mem

lemma neg_mem_cut {U : C.Cut} {x : C.El} (h : x ∈ U) : -x ∈ U := U.sg.neg_mem h

lemma add_mem_cut {U : C.Cut} {x y : C.El} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy

lemma pr_mem_cut (U : C.Cut) (X : C.Ob) {x : C.El} (hx : x ∈ U) : C.pr X x ∈ U :=
  C.adm_closed U.adm X x hx

lemma mem_sup_iff {U V : C.Cut} {x : C.El} :
    x ∈ U ⊔ V ↔ ∃ u ∈ U, ∃ v ∈ V, u + v = x :=
  AddSubgroup.mem_sup

lemma cut_sup_inf_full_distrib (U V : C.Cut) (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = (U ⊓ X.full) ⊔ (V ⊓ X.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_iff.mp hx.1
    have hpx : C.pr X (u + v) = u + v := C.pr_self X hx.2
    rw [map_add] at hpx
    exact mem_sup_iff.mpr
      ⟨C.pr X u, ⟨pr_mem_cut U X hu, C.pr_mem X u⟩,
       C.pr X v, ⟨pr_mem_cut V X hv, C.pr_mem X v⟩, hpx⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

lemma cut_full_zero : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

lemma cut_support_exists (U : C.Cut) :
    ∃ s : Finset C.Ob, (∀ x ∈ U, ∑ X ∈ s, C.pr X x = x) :=
  C.adm_finite U.adm

lemma cut_eq_sup_inf_full (U : C.Cut) :
    ∃ s : Finset C.Ob, U = s.sup fun X => U ⊓ X.full := by
  obtain ⟨s, hs⟩ := cut_support_exists U
  refine ⟨s, le_antisymm ?_ (Finset.sup_le fun X _ => inf_le_left)⟩
  intro x hx
  rw [← hs x hx]
  refine AddSubgroup.sum_mem _ fun X hX => ?_
  have hmem : C.pr X x ∈ U ⊓ X.full := ⟨pr_mem_cut U X hx, C.pr_mem X x⟩
  exact Finset.le_sup (f := fun Y => U ⊓ Y.full) hX hmem

lemma cut_induction_sup {P : C.Cut → Prop} (U : C.Cut)
    (single : ∀ (X : C.Ob) (V : C.Cut), V ≤ X.full → P V)
    (sup : ∀ V W, P V → P W → P (V ⊔ W)) : P U := by
  classical
  obtain ⟨s, hs⟩ := cut_eq_sup_inf_full U
  have hgen : ∀ t : Finset C.Ob, P (t.sup fun X => U ⊓ X.full) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact single 0 ⊥ bot_le
    | @insert X t _ ih =>
      rw [Finset.sup_insert]
      exact sup _ _ (single X _ inf_le_right) ih
  rw [hs]
  exact hgen s

def cutSupport (U : C.Cut) : Set C.Ob := {X : C.Ob | U ⊓ X.full ≠ ⊥}

lemma cutSupport_finite (U : C.Cut) : (cutSupport U).Finite := by
  classical
  obtain ⟨s, hs⟩ := cut_support_exists U
  refine s.finite_toSet.subset ?_
  intro X hX
  by_contra hnot
  apply hX
  apply le_antisymm _ bot_le
  intro x hx
  have hsum := hs x hx.1
  have hpr := congrArg (C.pr X) hsum
  rw [C.pr_self X hx.2, map_sum] at hpr
  have hzero : ∑ Y ∈ s, C.pr X (C.pr Y x) = 0 :=
    Finset.sum_eq_zero fun Y hY =>
      C.pr_ne (fun h => hnot (h ▸ hY)) (C.pr_mem Y x)
  rw [hzero] at hpr
  exact mem_bot_iff.mpr hpr.symm

def cutSupportFinset (U : C.Cut) : Finset C.Ob := (cutSupport_finite U).toFinset

lemma mem_cutSupportFinset {U : C.Cut} {X : C.Ob} :
    X ∈ cutSupportFinset U ↔ U ⊓ X.full ≠ ⊥ := by
  simp [cutSupportFinset, cutSupport]

lemma cutSupport_mono {U V : C.Cut} (h : U ≤ V) :
    cutSupportFinset U ⊆ cutSupportFinset V := by
  intro X hX
  rw [mem_cutSupportFinset] at hX ⊢
  intro hbot
  apply hX
  exact le_antisymm ((inf_le_inf_right _ h).trans hbot.le) bot_le

lemma cutSupport_singleton {U : C.Cut} {X Y : C.Ob} (h : U ≤ X.full)
    (hY : Y ∈ cutSupportFinset U) : Y = X := by
  rw [mem_cutSupportFinset] at hY
  by_contra hne
  apply hY
  apply le_antisymm _ bot_le
  intro x hx
  have hpx := C.pr_self Y hx.2
  rw [C.pr_ne hne (h hx.1)] at hpx
  exact mem_bot_iff.mpr hpx.symm

lemma cutSupport_sup (U V : C.Cut) [DecidableEq C.Ob] :
    cutSupportFinset (U ⊔ V) = cutSupportFinset U ∪ cutSupportFinset V := by
  ext X
  simp only [Finset.mem_union, mem_cutSupportFinset, ne_eq]
  rw [cut_sup_inf_full_distrib]
  constructor
  · intro h
    by_contra hnot
    rw [not_or] at hnot
    apply h
    rw [not_not.mp hnot.1, not_not.mp hnot.2, bot_sup_eq]
  · rintro (h | h) hbot
    · exact h (le_antisymm (le_sup_left.trans hbot.le) bot_le)
    · exact h (le_antisymm (le_sup_right.trans hbot.le) bot_le)

lemma sup_inf_full_of_subset {U : C.Cut} {s : Finset C.Ob}
    (hs : cutSupportFinset U ⊆ s) :
    (s.sup fun X => U ⊓ X.full) = U := by
  classical
  obtain ⟨t, ht⟩ := cut_eq_sup_inf_full U
  apply le_antisymm (Finset.sup_le fun _ _ => inf_le_left)
  calc
    U = t.sup fun X => U ⊓ X.full := ht
    _ ≤ s.sup fun X => U ⊓ X.full := by
      refine Finset.sup_le fun X hX => ?_
      by_cases h0 : U ⊓ X.full = ⊥
      · rw [h0]; exact bot_le
      · exact Finset.le_sup (f := fun Y => U ⊓ Y.full) (hs (mem_cutSupportFinset.mpr h0))

def cutExtend (f : C.Ob → C.Cut → C.Cut) (U : C.Cut) : C.Cut :=
  (cutSupportFinset U).sup fun X => f X (U ⊓ X.full)

lemma cutExtend_le (f : C.Ob → C.Cut → C.Cut)
    (hbot : ∀ X, f X ⊥ = ⊥) {U W : C.Cut} :
    cutExtend f U ≤ W ↔ ∀ X, f X (U ⊓ X.full) ≤ W := by
  constructor
  · intro h X
    by_cases h0 : U ⊓ X.full = ⊥
    · rw [h0, hbot]; exact bot_le
    · exact (Finset.le_sup (f := fun Y => f Y (U ⊓ Y.full))
        (mem_cutSupportFinset.mpr h0)).trans h
  · intro h
    exact Finset.sup_le fun X _ => h X

lemma cutExtend_single (f : C.Ob → C.Cut → C.Cut)
    (hbot : ∀ X, f X ⊥ = ⊥) {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    cutExtend f U = f X U := by
  apply le_antisymm
  · refine Finset.sup_le fun Y hY => ?_
    rw [cutSupport_singleton hu hY, inf_eq_left.mpr hu]
  · have h := (cutExtend_le f hbot (U := U) (W := cutExtend f U)).mp le_rfl X
    rwa [inf_eq_left.mpr hu] at h

lemma cutExtend_bot (f : C.Ob → C.Cut → C.Cut) (hbot : ∀ X, f X ⊥ = ⊥) :
    cutExtend f ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  rw [cutExtend_le f hbot]
  intro X
  rw [bot_inf_eq, hbot]

/-! ## Elementary `Arr` lemmas -/

lemma arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x : C.El, f x = g x) : f = g := by
  cases f; cases g; cases hs; cases ht; congr 1; exact AddMonoidHom.ext h

lemma arr_ext_mem {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x ∈ f.src.full, f x = g x) : f = g := by
  apply arr_ext hs ht
  intro x
  rw [← C.src_rule f.good x, ← C.src_rule g.good x, ← hs]
  exact h _ (C.pr_mem f.src x)

lemma arr_congr_apply {f g : C.Arr} (h : f = g) (x : C.El) : f x = g x :=
  congrArg (fun a : C.Arr => a x) h

lemma arr_src_rule (f : C.Arr) (x : C.El) : f (C.pr f.src x) = f x := C.src_rule f.good x
lemma arr_tgt_rule (f : C.Arr) (x : C.El) : f x ∈ f.tgt.full := C.tgt_rule f.good x

lemma id_apply {X : C.Ob} {x : C.El} (hx : x ∈ X.full) : X.id x = x := C.pr_self X hx
lemma src_id (X : C.Ob) : X.id.src = X := rfl
lemma tgt_id (X : C.Ob) : X.id.tgt = X := rfl
lemma src_zero (X Y : C.Ob) : (X.zero Y).src = X := rfl
lemma tgt_zero (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl
lemma src_comp (g f : C.Arr) : (Arr.comp g f).src = f.src := rfl
lemma tgt_comp (g f : C.Arr) : (Arr.comp g f).tgt = g.tgt := rfl
lemma comp_apply (g f : C.Arr) (x : C.El) : (Arr.comp g f) x = g (f x) := rfl
lemma src_neg (f : C.Arr) : (-f).src = f.src := rfl
lemma tgt_neg (f : C.Arr) : (-f).tgt = f.tgt := rfl
lemma neg_apply (f : C.Arr) (x : C.El) : (-f) x = -(f x) := rfl
lemma src_add (f g : C.Arr) : (f + g).src = f.src := rfl
lemma tgt_add (f g : C.Arr) : (f + g).tgt = f.tgt := rfl

lemma arr_add_apply {f g : C.Arr} (hp : f.Par g) (x : C.El) : (f + g) x = f x + g x := by
  change f x + C.pr f.tgt (g (C.pr f.src x)) = f x + g x
  rw [hp.src, C.src_rule g.good x, hp.tgt, C.pr_self g.tgt (C.tgt_rule g.good x)]

lemma sub_apply {f g : C.Arr} (hp : f.Par g) (x : C.El) : (f - g) x = f x - g x := by
  change (f + -g) x = f x - g x
  rw [arr_add_apply (f := f) (g := -g) ⟨hp.src, hp.tgt⟩, neg_apply, sub_eq_add_neg]

lemma zero_apply (X Y : C.Ob) (x : C.El) : (X.zero Y) x = 0 := rfl

lemma arr_par_refl (f : C.Arr) : f.Par f := ⟨rfl, rfl⟩
lemma arr_on_id (X : C.Ob) : Arr.On X.id X X := ⟨rfl, rfl⟩
lemma arr_on_zero (X Y : C.Ob) : Arr.On (X.zero Y) X Y := ⟨rfl, rfl⟩
lemma arr_on_fst (X Y : C.Ob) : Arr.On (X.fst Y) (HasPlus.plus X Y) X := ⟨rfl, rfl⟩
lemma arr_on_snd (X Y : C.Ob) : Arr.On (X.snd Y) (HasPlus.plus X Y) Y := ⟨rfl, rfl⟩
lemma arr_on_inl (X Y : C.Ob) : Arr.On (X.inl Y) X (HasPlus.plus X Y) := ⟨rfl, rfl⟩
lemma arr_on_inr (X Y : C.Ob) : Arr.On (X.inr Y) Y (HasPlus.plus X Y) := ⟨rfl, rfl⟩

lemma comp_assoc (h g f : C.Arr) :
    Arr.comp (Arr.comp h g) f = Arr.comp h (Arr.comp g f) :=
  arr_ext rfl rfl fun _ => rfl

lemma comp_id {f : C.Arr} {X : C.Ob} (h : f.src = X) : Arr.comp f X.id = f :=
  arr_ext h.symm rfl fun x => by
    change f (C.pr X x) = f x
    rw [← h, C.src_rule f.good x]

lemma id_comp {f : C.Arr} {X : C.Ob} (h : f.tgt = X) : Arr.comp X.id f = f :=
  arr_ext rfl h.symm fun x => by
    change C.pr X (f x) = f x
    rw [← h, C.pr_self f.tgt (C.tgt_rule f.good x)]

lemma id_comp_self (X : C.Ob) : Arr.comp X.id X.id = X.id := comp_id rfl

lemma zero_comp (Y Z : C.Ob) (f : C.Arr) : Arr.comp (Y.zero Z) f = f.src.zero Z :=
  arr_ext rfl rfl fun _ => rfl

lemma comp_zero (g : C.Arr) (X Y : C.Ob) : Arr.comp g (X.zero Y) = X.zero g.tgt :=
  arr_ext rfl rfl fun _ => map_zero g.run

lemma arr_add_comp {f g : C.Arr} (hp : f.Par g) (h : C.Arr) :
    Arr.comp (f + g) h = Arr.comp f h + Arr.comp g h :=
  arr_ext rfl rfl fun x => by
    rw [comp_apply, arr_add_apply (f := f) (g := g) hp,
        arr_add_apply (f := Arr.comp f h) (g := Arr.comp g h) ⟨rfl, hp.tgt⟩]
    rfl

lemma comp_add (h : C.Arr) {f g : C.Arr} (hp : f.Par g) :
    Arr.comp h (f + g) = Arr.comp h f + Arr.comp h g :=
  arr_ext rfl rfl fun x => by
    rw [comp_apply, arr_add_apply (f := f) (g := g) hp, map_add,
        arr_add_apply (f := Arr.comp h f) (g := Arr.comp h g) ⟨hp.src, rfl⟩]
    rfl

lemma add_zero_arr (X Y : C.Ob) : X.zero Y + X.zero Y = X.zero Y :=
  arr_ext rfl rfl fun _ => by rw [arr_add_apply (arr_par_refl _), zero_apply, add_zero]

lemma arr_add_neg (f : C.Arr) : f + -f = f.src.zero f.tgt :=
  arr_ext rfl rfl fun _ => by
    rw [arr_add_apply (f := f) (g := -f) ⟨rfl, rfl⟩, neg_apply, add_neg_cancel, zero_apply]

lemma neg_comp (g f : C.Arr) : Arr.comp (-g) f = -(Arr.comp g f) :=
  arr_ext rfl rfl fun _ => rfl

lemma comp_neg (g f : C.Arr) : Arr.comp g (-f) = -(Arr.comp g f) :=
  arr_ext rfl rfl fun _ => map_neg g.run _

/-! ## Biproducts -/

lemma fst_pair_apply (X Y : C.Ob) (x y : C.El) :
    (X.fst Y) ((X.inl Y) x + (X.inr Y) y) = C.pr X x := C.fst_pair X Y x y

lemma snd_pair_apply (X Y : C.Ob) (x y : C.El) :
    (X.snd Y) ((X.inl Y) x + (X.inr Y) y) = C.pr Y y := C.snd_pair X Y x y

lemma pair_fst_snd_apply (X Y : C.Ob) (z : C.El) :
    (X.inl Y) ((X.fst Y) z) + (X.inr Y) ((X.snd Y) z) = C.pr (HasPlus.plus X Y) z :=
  C.pair_fst_snd X Y z

lemma fst_inl (X Y : C.Ob) : Arr.comp (X.fst Y) (X.inl Y) = X.id :=
  arr_ext rfl rfl fun x => by
    change (C.fst X Y) ((C.inl X Y) x) = C.pr X x
    simpa [map_zero] using C.fst_pair X Y x 0

lemma snd_inl (X Y : C.Ob) : Arr.comp (X.snd Y) (X.inl Y) = X.zero Y :=
  arr_ext rfl rfl fun x => by
    change (C.snd X Y) ((C.inl X Y) x) = 0
    simpa [map_zero] using C.snd_pair X Y x 0

lemma fst_inr (X Y : C.Ob) : Arr.comp (X.fst Y) (X.inr Y) = Y.zero X :=
  arr_ext rfl rfl fun y => by
    change (C.fst X Y) ((C.inr X Y) y) = 0
    simpa [map_zero] using C.fst_pair X Y 0 y

lemma snd_inr (X Y : C.Ob) : Arr.comp (X.snd Y) (X.inr Y) = Y.id :=
  arr_ext rfl rfl fun y => by
    change (C.snd X Y) ((C.inr X Y) y) = C.pr Y y
    simpa [map_zero] using C.snd_pair X Y 0 y

lemma inl_fst_add_inr_snd (X Y : C.Ob) :
    Arr.comp (X.inl Y) (X.fst Y) + Arr.comp (X.inr Y) (X.snd Y) = (HasPlus.plus X Y).id :=
  arr_ext rfl rfl fun z => by
    rw [arr_add_apply (f := Arr.comp (X.inl Y) (X.fst Y)) (g := Arr.comp (X.inr Y) (X.snd Y)) ⟨rfl, rfl⟩]
    exact C.pair_fst_snd X Y z

lemma tgt_plus_ext {f g : C.Arr} {X Y : C.Ob}
    (hs : f.src = g.src) (hf : f.tgt = HasPlus.plus X Y) (hg : g.tgt = HasPlus.plus X Y)
    (h1 : Arr.comp (X.fst Y) f = Arr.comp (X.fst Y) g)
    (h2 : Arr.comp (X.snd Y) f = Arr.comp (X.snd Y) g) : f = g := by
  apply arr_ext hs (hf.trans hg.symm)
  intro x
  have e1 := arr_congr_apply h1 x
  have e2 := arr_congr_apply h2 x
  have p1 := C.pair_fst_snd X Y (f x)
  have p2 := C.pair_fst_snd X Y (g x)
  have hf' : f x ∈ C.fiber (C.plus X Y) := by
    have h0 := C.tgt_rule f.good x; change f x ∈ f.tgt.full at h0; rwa [hf] at h0
  have hg' : g x ∈ C.fiber (C.plus X Y) := by
    have h0 := C.tgt_rule g.good x; change g x ∈ g.tgt.full at h0; rwa [hg] at h0
  rw [C.pr_self (C.plus X Y) hf'] at p1
  rw [C.pr_self (C.plus X Y) hg'] at p2
  rw [← p1, ← p2]
  exact congrArg₂ (· + ·) (congrArg (X.inl Y) e1) (congrArg (X.inr Y) e2)

lemma src_plus_ext {f g : C.Arr} {X Y : C.Ob}
    (hsf : f.src = HasPlus.plus X Y) (hsg : g.src = HasPlus.plus X Y) (ht : f.tgt = g.tgt)
    (h1 : Arr.comp f (X.inl Y) = Arr.comp g (X.inl Y))
    (h2 : Arr.comp f (X.inr Y) = Arr.comp g (X.inr Y)) : f = g := by
  apply arr_ext (hsf.trans hsg.symm) ht
  intro z
  have e1 := arr_congr_apply h1 ((X.fst Y) z)
  have e2 := arr_congr_apply h2 ((X.snd Y) z)
  have hf' : f (C.pr (C.plus X Y) z) = f z := by
    have := C.src_rule f.good z; rwa [hsf] at this
  have hg' : g (C.pr (C.plus X Y) z) = g z := by
    have := C.src_rule g.good z; rwa [hsg] at this
  rw [← hf', ← hg', ← C.pair_fst_snd X Y z, map_add, map_add]
  exact congrArg₂ (· + ·) e1 e2

lemma pair_apply {f g : C.Arr} (h : f.src = g.src) (x : C.El) :
    (f.pair g) x = (f.tgt.inl g.tgt) (f x) + (f.tgt.inr g.tgt) (g x) := by
  unfold Arr.pair
  rw [arr_add_apply (f := Arr.comp (f.tgt.inl g.tgt) f) (g := Arr.comp (f.tgt.inr g.tgt) g) ⟨h, rfl⟩]
  rfl

lemma fst_pair {f g : C.Arr} (h : f.src = g.src) :
    Arr.comp (f.tgt.fst g.tgt) (f.pair g) = f :=
  arr_ext rfl rfl fun x => by
    change (f.tgt.fst g.tgt) ((f.pair g) x) = f x
    rw [pair_apply h]
    change (C.fst f.tgt g.tgt) ((C.inl f.tgt g.tgt) (f x) + (C.inr f.tgt g.tgt) (g x)) = f x
    rw [C.fst_pair, C.pr_self f.tgt (C.tgt_rule f.good x)]

lemma snd_pair {f g : C.Arr} (h : f.src = g.src) :
    Arr.comp (f.tgt.snd g.tgt) (f.pair g) = g :=
  arr_ext (show (f.pair g).src = g.src from h) rfl fun x => by
    change (f.tgt.snd g.tgt) ((f.pair g) x) = g x
    rw [pair_apply h]
    change (C.snd f.tgt g.tgt) ((C.inl f.tgt g.tgt) (f x) + (C.inr f.tgt g.tgt) (g x)) = g x
    rw [C.snd_pair, C.pr_self g.tgt (C.tgt_rule g.good x)]

lemma copair_apply {f g : C.Arr} (h : f.tgt = g.tgt) (z : C.El) :
    (f.copair g) z = f ((f.src.fst g.src) z) + g ((f.src.snd g.src) z) := by
  unfold Arr.copair
  rw [arr_add_apply (f := Arr.comp f (f.src.fst g.src)) (g := Arr.comp g (f.src.snd g.src)) ⟨rfl, h⟩]
  rfl

lemma copair_inl {f g : C.Arr} (h : f.tgt = g.tgt) :
    Arr.comp (f.copair g) (f.src.inl g.src) = f :=
  arr_ext rfl rfl fun x => by
    change (f.copair g) ((f.src.inl g.src) x) = f x
    rw [copair_apply h]
    have e1 := arr_congr_apply (fst_inl f.src g.src) x
    have e2 := arr_congr_apply (snd_inl f.src g.src) x
    change f ((Arr.comp (f.src.fst g.src) (f.src.inl g.src)) x) +
      g ((Arr.comp (f.src.snd g.src) (f.src.inl g.src)) x) = f x
    rw [e1, e2]
    change f (C.pr f.src x) + g 0 = f x
    rw [map_zero, add_zero]
    exact C.src_rule f.good x

lemma copair_inr {f g : C.Arr} (h : f.tgt = g.tgt) :
    Arr.comp (f.copair g) (f.src.inr g.src) = g :=
  arr_ext rfl (show (f.copair g).tgt = g.tgt from h) fun y => by
    change (f.copair g) ((f.src.inr g.src) y) = g y
    rw [copair_apply h]
    have e1 := arr_congr_apply (fst_inr f.src g.src) y
    have e2 := arr_congr_apply (snd_inr f.src g.src) y
    change f ((Arr.comp (f.src.fst g.src) (f.src.inr g.src)) y) +
      g ((Arr.comp (f.src.snd g.src) (f.src.inr g.src)) y) = g y
    rw [e1, e2]
    change f 0 + g (C.pr g.src y) = g y
    rw [map_zero, zero_add]
    exact C.src_rule g.good y

lemma plus_eq_pair (f g : C.Arr) :
    HasPlus.plus f g = (Arr.comp f (f.src.fst g.src)).pair (Arr.comp g (f.src.snd g.src)) := rfl

lemma fst_plus (f g : C.Arr) :
    Arr.comp (f.tgt.fst g.tgt) (HasPlus.plus f g) = Arr.comp f (f.src.fst g.src) :=
  fst_pair rfl

lemma snd_plus (f g : C.Arr) :
    Arr.comp (f.tgt.snd g.tgt) (HasPlus.plus f g) = Arr.comp g (f.src.snd g.src) :=
  snd_pair rfl

lemma plus_inl (f g : C.Arr) :
    Arr.comp (HasPlus.plus f g) (f.src.inl g.src) = Arr.comp (f.tgt.inl g.tgt) f := by
  refine tgt_plus_ext (X := f.tgt) (Y := g.tgt) rfl rfl rfl ?_ ?_
  · rw [← comp_assoc, fst_plus, comp_assoc, fst_inl, comp_id rfl, ← comp_assoc, fst_inl, id_comp rfl]
  · rw [← comp_assoc, snd_plus, comp_assoc, snd_inl, comp_zero, ← comp_assoc, snd_inl, zero_comp]

lemma plus_inr (f g : C.Arr) :
    Arr.comp (HasPlus.plus f g) (f.src.inr g.src) = Arr.comp (f.tgt.inr g.tgt) g := by
  refine tgt_plus_ext (X := f.tgt) (Y := g.tgt) rfl rfl rfl ?_ ?_
  · rw [← comp_assoc, fst_plus, comp_assoc, fst_inr, comp_zero, ← comp_assoc, fst_inr, zero_comp]
  · rw [← comp_assoc, snd_plus, comp_assoc, snd_inr, comp_id rfl, ← comp_assoc, snd_inr, id_comp rfl]

lemma id_plus_id (X Y : C.Ob) :
    HasPlus.plus X.id Y.id = (HasPlus.plus X Y).id := by
  refine tgt_plus_ext (X := X) (Y := Y) rfl rfl rfl ?_ ?_
  · exact (fst_pair (f := Arr.comp X.id (X.fst Y)) (g := Arr.comp Y.id (X.snd Y)) rfl).trans
      ((id_comp (f := X.fst Y) rfl).trans (comp_id (f := X.fst Y) rfl).symm)
  · exact (snd_pair (f := Arr.comp X.id (X.fst Y)) (g := Arr.comp Y.id (X.snd Y)) rfl).trans
      ((id_comp (f := X.snd Y) rfl).trans (comp_id (f := X.snd Y) rfl).symm)

/-! ## `map`, `comap`, `ker`, `im`, `Mono`, `Epi`, `Iso` -/

lemma mem_map {f : C.Arr} {U : C.Cut} {y : C.El} :
    y ∈ f.map U ↔ ∃ x ∈ U, f x = y := AddSubgroup.mem_map

lemma mem_comap {f : C.Arr} {V : C.Cut} {x : C.El} :
    x ∈ f.comap V ↔ x ∈ f.src.full ∧ f x ∈ V := Iff.rfl

lemma mem_ker {f : C.Arr} {x : C.El} :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f x = 0 := by
  change x ∈ f.comap ⊥ ↔ _
  rw [mem_comap, mem_bot_iff]

lemma mem_im {f : C.Arr} {y : C.El} :
    y ∈ f.im ↔ ∃ x ∈ f.src.full, f x = y := mem_map

lemma map_le_full (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := by
  rintro y ⟨x, _, rfl⟩
  exact C.tgt_rule f.good x

lemma comap_le_full (f : C.Arr) (V : C.Cut) : f.comap V ≤ f.src.full := fun _ hx => hx.1

lemma im_le_full (f : C.Arr) : f.im ≤ f.tgt.full := map_le_full f f.src.full

lemma ker_le_full (f : C.Arr) : f.ker ≤ f.src.full := comap_le_full f ⊥

lemma map_bot (f : C.Arr) : f.map ⊥ = ⊥ :=
  cut_ext fun y => by
    rw [mem_map, mem_bot_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [mem_bot_iff.mp hx, map_zero]
    · rintro rfl; exact ⟨0, zero_mem_cut ⊥, map_zero _⟩

lemma map_sup (f : C.Arr) (U V : C.Cut) : f.map (U ⊔ V) = f.map U ⊔ f.map V :=
  cut_ext fun y => by
    rw [mem_map, mem_sup_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_iff.mp hx
      exact ⟨f u, mem_map.mpr ⟨u, hu, rfl⟩, f v, mem_map.mpr ⟨v, hv, rfl⟩, (map_add f.run u v).symm⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
      exact ⟨u + v, mem_sup_iff.mpr ⟨u, hu, v, hv, rfl⟩, map_add f.run u v⟩

lemma map_mono (f : C.Arr) {U V : C.Cut} (h : U ≤ V) : f.map U ≤ f.map V := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

lemma map_id (X : C.Ob) (U : C.Cut) : X.id.map U = U ⊓ X.full :=
  cut_ext fun y => by
    rw [mem_map, mem_inf_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨pr_mem_cut U X hx, C.pr_mem X x⟩
    · rintro ⟨hy, hfx⟩
      exact ⟨y, hy, C.pr_self X hfx⟩

lemma im_id (X : C.Ob) : X.id.im = X.full := by
  rw [Arr.im, map_id]; exact inf_idem X.full

lemma ker_zero (X Y : C.Ob) : (X.zero Y).ker = X.full :=
  cut_ext fun x => by rw [mem_ker]; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

lemma im_zero (X Y : C.Ob) : (X.zero Y).im = ⊥ :=
  cut_ext fun y => by
    rw [mem_im, mem_bot_iff]
    exact ⟨fun ⟨_, _, h⟩ => by simpa [zero_apply] using h.symm,
      fun h => ⟨0, zero_mem_cut _, by rw [zero_apply, h]⟩⟩

lemma map_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).map U = ⊥ :=
  le_antisymm (fun y hy => by obtain ⟨_, _, rfl⟩ := mem_map.mp hy; exact mem_bot_iff.mpr rfl) bot_le

lemma map_comp (g f : C.Arr) (U : C.Cut) :
    (Arr.comp g f).map U = g.map (f.map U) :=
  cut_ext fun z => by
    simp only [mem_map, comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩

lemma comap_comp {g f : C.Arr} (h : f.tgt = g.src) (U : C.Cut) :
    (Arr.comp g f).comap U = f.comap (g.comap U) :=
  cut_ext fun x => by
    simp only [mem_comap, comp_apply, src_comp]
    exact ⟨fun ⟨hx, hg⟩ => ⟨hx, h ▸ C.tgt_rule f.good x, hg⟩, fun ⟨hx, _, hg⟩ => ⟨hx, hg⟩⟩

lemma map_inf_src (f : C.Arr) (U : C.Cut) : f.map (U ⊓ f.src.full) = f.map U :=
  cut_ext fun y => by
    simp only [mem_map, mem_inf_iff]
    constructor
    · rintro ⟨x, ⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨C.pr f.src x, ⟨pr_mem_cut U f.src hx, C.pr_mem f.src x⟩, C.src_rule f.good x⟩

lemma comap_inf_tgt (f : C.Arr) (V : C.Cut) : f.comap (V ⊓ f.tgt.full) = f.comap V :=
  cut_ext fun x => by
    simp only [mem_comap, mem_inf_iff]
    exact ⟨fun ⟨hx, hv, _⟩ => ⟨hx, hv⟩, fun ⟨hx, hv⟩ => ⟨hx, hv, C.tgt_rule f.good x⟩⟩

lemma map_comap (f : C.Arr) (V : C.Cut) : f.map (f.comap V) = V ⊓ f.im :=
  cut_ext fun y => by
    rw [mem_map, mem_inf_iff, mem_im]
    constructor
    · rintro ⟨x, ⟨hx, hv⟩, rfl⟩; exact ⟨hv, x, hx, rfl⟩
    · rintro ⟨hv, x, hx, rfl⟩; exact ⟨x, ⟨hx, hv⟩, rfl⟩

lemma comap_map (f : C.Arr) (U : C.Cut) : f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, heq⟩ := mem_map.mp hx.2
    have hu' : C.pr f.src u ∈ U ⊓ f.src.full := ⟨pr_mem_cut U f.src hu, C.pr_mem f.src u⟩
    have hker : x - C.pr f.src u ∈ f.ker := by
      refine mem_ker.mpr ⟨f.src.full.sg.sub_mem hx.1 (C.pr_mem f.src u), ?_⟩
      rw [map_sub, C.src_rule f.good u, heq, sub_self]
    exact mem_sup_iff.mpr ⟨x - C.pr f.src u, hker, C.pr f.src u, hu', sub_add_cancel _ _⟩
  · refine sup_le ?_ ?_
    · intro x hx
      refine ⟨(mem_ker.mp hx).1, mem_map.mpr ⟨0, zero_mem_cut U, ?_⟩⟩
      rw [map_zero, (mem_ker.mp hx).2]
    · intro x hx
      exact ⟨hx.2, mem_map.mpr ⟨x, hx.1, rfl⟩⟩

lemma map_le_iff_le_comap {f : C.Arr} {U V : C.Cut} (hu : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  constructor
  · intro h x hx; exact ⟨hu hx, h (mem_map.mpr ⟨x, hx, rfl⟩)⟩
  · rintro h y ⟨x, hx, rfl⟩; exact (h hx).2

lemma im_comp (g f : C.Arr) : (Arr.comp g f).im = g.map f.im := by
  rw [Arr.im, src_comp, map_comp, Arr.im]

lemma ker_comp {g f : C.Arr} (h : f.tgt = g.src) :
    (Arr.comp g f).ker = f.comap g.ker := comap_comp h ⊥

lemma map_inl_eq (X Y : C.Ob) {U : C.Cut} (_h : U ≤ X.full) :
    (X.inl Y).map U ≤ (HasPlus.plus X Y).full := map_le_full _ _

lemma im_copair {f g : C.Arr} (h : f.tgt = g.tgt) :
    (f.copair g).im = f.im ⊔ g.im := by
  apply le_antisymm
  · rintro y ⟨z, _, rfl⟩
    rw [copair_apply h]
    exact mem_sup_iff.mpr
      ⟨_, mem_im.mpr ⟨_, C.tgt_rule (f.src.fst g.src).good z, rfl⟩,
       _, mem_im.mpr ⟨_, C.tgt_rule (f.src.snd g.src).good z, rfl⟩, rfl⟩
  · refine sup_le ?_ ?_
    · rintro y hy
      obtain ⟨x, _, rfl⟩ := mem_im.mp hy
      exact mem_im.mpr ⟨(f.src.inl g.src) x, C.tgt_rule (C.inl_rule f.src g.src) x,
        arr_congr_apply (copair_inl h) x⟩
    · rintro y hy
      obtain ⟨x, _, rfl⟩ := mem_im.mp hy
      exact mem_im.mpr ⟨(f.src.inr g.src) x, C.tgt_rule (C.inr_rule f.src g.src) x,
        arr_congr_apply (copair_inr h) x⟩

lemma mono_iff {f : C.Arr} : f.Mono ↔ ∀ x ∈ f.src.full, f x = 0 → x = 0 := by
  change f.ker = ⊥ ↔ _
  constructor
  · intro h x hx hfx
    have : x ∈ f.ker := mem_ker.mpr ⟨hx, hfx⟩
    rw [h] at this
    exact mem_bot_iff.mp this
  · intro h
    apply cut_ext; intro x
    rw [mem_ker, mem_bot_iff]
    exact ⟨fun ⟨hx, hfx⟩ => h x hx hfx, fun hx => ⟨hx ▸ zero_mem_cut _, by rw [hx, map_zero]⟩⟩

lemma epi_iff {f : C.Arr} : f.Epi ↔ ∀ y ∈ f.tgt.full, ∃ x ∈ f.src.full, f x = y := by
  change f.im = f.tgt.full ↔ _
  constructor
  · intro h y hy; exact mem_im.mp (h.symm ▸ hy)
  · intro h; exact le_antisymm (im_le_full f) (fun y hy => mem_im.mpr (h y hy))

lemma mono_id (X : C.Ob) : X.id.Mono :=
  mono_iff.mpr fun x hx h => by rwa [id_apply (X := X) hx] at h

lemma epi_id (X : C.Ob) : X.id.Epi :=
  epi_iff.mpr fun y hy => ⟨y, hy, id_apply (X := X) hy⟩

lemma iso_id (X : C.Ob) : X.id.Iso := ⟨mono_id X, epi_id X⟩

lemma Mono.comp {g f : C.Arr} (hg : g.Mono) (hf : f.Mono) (h : f.tgt = g.src) :
    (Arr.comp g f).Mono :=
  mono_iff.mpr fun x hx hgf =>
    mono_iff.mp hf x hx (mono_iff.mp hg (f x) (h ▸ C.tgt_rule f.good x) hgf)

lemma Epi.comp {g f : C.Arr} (hg : g.Epi) (hf : f.Epi) (h : f.tgt = g.src) :
    (Arr.comp g f).Epi := by
  change (Arr.comp g f).im = g.tgt.full
  rw [im_comp, hf.im, h]
  exact hg.im

lemma Iso.comp {g f : C.Arr} (hg : g.Iso) (hf : f.Iso) (h : f.tgt = g.src) :
    (Arr.comp g f).Iso := ⟨hg.1.comp hf.1 h, hg.2.comp hf.2 h⟩

lemma Mono.map_inf {f : C.Arr} (m : f.Mono) (U V : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply le_antisymm (le_inf (map_mono f inf_le_left) (map_mono f inf_le_right))
  rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', heq⟩⟩
  have hdiff : C.pr f.src (x - x') = 0 :=
    mono_iff.mp m _ (C.pr_mem f.src _) (by
      rw [C.src_rule f.good, map_sub, heq, sub_self])
  have hpr : C.pr f.src x = C.pr f.src x' := by
    rw [map_sub, sub_eq_zero] at hdiff; exact hdiff
  exact mem_map.mpr
    ⟨C.pr f.src x, ⟨pr_mem_cut U f.src hx, hpr ▸ pr_mem_cut V f.src hx'⟩, C.src_rule f.good x⟩

lemma Mono.comap_map {f : C.Arr} (m : f.Mono) (U : C.Cut) :
    f.comap (f.map U) = U ⊓ f.src.full := by
  rw [SheetAux.comap_map, m.ker, bot_sup_eq]

lemma Mono.ker_comp {g f : C.Arr} (hg : g.Mono) (h : f.tgt = g.src) :
    (Arr.comp g f).ker = f.ker := by
  rw [SheetAux.ker_comp h, hg.ker, Arr.ker]

lemma Epi.im_comp {g f : C.Arr} (hf : f.Epi) (h : f.tgt = g.src) :
    (Arr.comp g f).im = g.im := by
  rw [SheetAux.im_comp, hf.im, h, Arr.im]

lemma Epi.map_comap {f : C.Arr} (e : f.Epi) (V : C.Cut) :
    f.map (f.comap V) = V ⊓ f.tgt.full := by
  rw [SheetAux.map_comap, e.im]

lemma Mono.cancel {f a b : C.Arr} (m : f.Mono) (ha : a.tgt = f.src) (hb : b.tgt = f.src)
    (h : Arr.comp f a = Arr.comp f b) : a = b := by
  apply arr_ext (f := a) (g := b) (by simpa [src_comp] using congrArg Arr.src h) (ha.trans hb.symm)
  intro x
  have h0 : f (a x - b x) = 0 := by
    rw [map_sub, ← comp_apply, ← comp_apply, h, sub_self]
  have := mono_iff.mp m (a x - b x)
    (f.src.full.sg.sub_mem (ha ▸ C.tgt_rule a.good x) (hb ▸ C.tgt_rule b.good x)) h0
  exact sub_eq_zero.mp this

lemma Epi.cancel {f a b : C.Arr} (e : f.Epi) (ha : f.tgt = a.src) (hb : f.tgt = b.src)
    (h : Arr.comp a f = Arr.comp b f) : a = b := by
  apply arr_ext_mem (ha.symm.trans hb) (show (Arr.comp a f).tgt = (Arr.comp b f).tgt from congrArg Arr.tgt h)
  intro y hy
  obtain ⟨x, _, rfl⟩ := epi_iff.mp e y (ha ▸ hy)
  exact arr_congr_apply h x

lemma Mono.map_inj {f : C.Arr} (m : f.Mono) {U V : C.Cut}
    (hu : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    f.map U = f.map V ↔ U = V := by
  refine ⟨fun h => ?_, fun h => congrArg f.map h⟩
  have hc := congrArg f.comap h
  rw [m.comap_map hu, m.comap_map hv] at hc
  exact hc

lemma Mono.exists_epi_over [C.Reg] {f g : C.Arr} (m : g.Mono) (ht : f.tgt = g.tgt)
    (hi : f.im = g.im) : ∃ u : C.Arr, u.tgt = g.src ∧ u.Epi ∧ Arr.comp g u = f := by
  have hex (x : C.El) : ∃ y, y ∈ g.src.full ∧ g y = f x :=
    mem_im.mp (hi ▸ mem_im.mpr ⟨C.pr f.src x, C.pr_mem f.src x, C.src_rule f.good x⟩)
  let rfun (x : C.El) : C.El := Classical.epsilon fun y => y ∈ g.src.full ∧ g y = f x
  have hrspec (x : C.El) : rfun x ∈ g.src.full ∧ g (rfun x) = f x :=
    Classical.epsilon_spec (hex x)
  let run : C.El →+ C.El := {
    toFun := rfun
    map_zero' := mono_iff.mp m _ (hrspec 0).1 ((hrspec 0).2.trans (map_zero _))
    map_add' := fun x₁ x₂ => sub_eq_zero.mp (mono_iff.mp m _
      (g.src.full.sg.sub_mem (hrspec (x₁ + x₂)).1
        (g.src.full.sg.add_mem (hrspec x₁).1 (hrspec x₂).1))
      (by rw [map_sub, map_add, (hrspec _).2, (hrspec _).2, (hrspec _).2, map_add, sub_self]))
  }
  have hspec (x : C.El) : run x ∈ g.src.full ∧ g (run x) = f x := hrspec x
  have hsrc (x : C.El) : run (C.pr f.src x) = run x :=
    sub_eq_zero.mp (mono_iff.mp m _
      (g.src.full.sg.sub_mem (hspec _).1 (hspec _).1)
      (by rw [map_sub, (hspec _).2, (hspec _).2, C.src_rule f.good x, sub_self]))
  have hgr_adm : C.adm ((C.fiber f.src).map (C.inl f.src g.src + (C.inr f.src g.src).comp run)) := by
    let p : C.Arr := Arr.comp g (f.src.snd g.src)
    let q : C.Arr := Arr.comp f (f.src.fst g.src)
    let W := (p - q).ker
    have hpq : p.Par q := ⟨rfl, ht.symm⟩
    have hEq : (C.fiber f.src).map (C.inl f.src g.src + (C.inr f.src g.src).comp run) = W.sg := by
      ext z
      rw [AddSubgroup.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine mem_ker.mpr ⟨?_, ?_⟩
        · exact (HasPlus.plus f.src g.src).full.sg.add_mem
            (C.tgt_rule (C.inl_rule f.src g.src) x)
            (C.tgt_rule (C.inr_rule f.src g.src) (run x))
        · rw [sub_apply (f := p) (g := q) hpq]
          change g ((C.snd f.src g.src) ((C.inl f.src g.src) x + (C.inr f.src g.src) (run x))) -
            f ((C.fst f.src g.src) ((C.inl f.src g.src) x + (C.inr f.src g.src) (run x))) = 0
          rw [C.snd_pair, C.fst_pair, C.pr_self g.src (hspec x).1, C.pr_self f.src hx,
              (hspec x).2, sub_self]
      · intro hz
        obtain ⟨hzf, h0⟩ := mem_ker.mp hz
        rw [sub_apply (f := p) (g := q) hpq, sub_eq_zero] at h0
        change g ((C.snd f.src g.src) z) = f ((C.fst f.src g.src) z) at h0
        refine ⟨(C.fst f.src g.src) z, C.tgt_rule (C.fst_rule f.src g.src) z, ?_⟩
        have hy : (C.snd f.src g.src) z = run ((C.fst f.src g.src) z) :=
          sub_eq_zero.mp (mono_iff.mp m _
            (g.src.full.sg.sub_mem (C.tgt_rule (C.snd_rule f.src g.src) z) (hspec _).1)
            (by rw [map_sub, h0, (hspec _).2, sub_self]))
        change (C.inl f.src g.src) ((C.fst f.src g.src) z) +
          (C.inr f.src g.src) (run ((C.fst f.src g.src) z)) = z
        rw [← hy, C.pair_fst_snd f.src g.src z, C.pr_self (C.plus f.src g.src) hzf]
    rw [hEq]
    exact W.adm
  let u : C.Arr := ⟨f.src, g.src, run, C.graph_rule f.src g.src run hsrc (fun x => (hspec x).1) hgr_adm⟩
  refine ⟨u, rfl, epi_iff.mpr ?_, arr_ext rfl ht.symm fun x => (hspec x).2⟩
  intro y hy
  have hm : g y ∈ f.im := hi.symm ▸ mem_im.mpr ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hfx⟩ := mem_im.mp hm
  refine ⟨x, hx, sub_eq_zero.mp (mono_iff.mp m _
    (g.src.full.sg.sub_mem (hspec x).1 hy)
    (by rw [map_sub, (hspec x).2, hfx, sub_self]))⟩

/-- Inverse of an isomorphism (`Sheet.Arr.inv`). -/
def inv (f : C.Arr) : C.Arr := by
  classical
  exact if h : f.Iso then
    let hex (y : C.El) : ∃ x, x ∈ f.src.full ∧ f x = C.pr f.tgt y :=
      epi_iff.mp h.2 _ (C.pr_mem f.tgt y)
    let rfun (y : C.El) : C.El := Classical.epsilon fun x => x ∈ f.src.full ∧ f x = C.pr f.tgt y
    let hrspec (y : C.El) : rfun y ∈ f.src.full ∧ f (rfun y) = C.pr f.tgt y :=
      Classical.epsilon_spec (hex y)
    let run : C.El →+ C.El := {
      toFun := rfun
      map_zero' := mono_iff.mp h.1 _ (hrspec 0).1 ((hrspec 0).2.trans (map_zero _))
      map_add' := fun y₁ y₂ => sub_eq_zero.mp (mono_iff.mp h.1 _
        (f.src.full.sg.sub_mem (hrspec (y₁ + y₂)).1
          (f.src.full.sg.add_mem (hrspec y₁).1 (hrspec y₂).1))
        (by rw [map_sub, map_add, (hrspec _).2, (hrspec _).2, (hrspec _).2, map_add, sub_self]))
    }
    let hspec (y : C.El) : run y ∈ f.src.full ∧ f (run y) = C.pr f.tgt y := hrspec y
    let hsrc (y : C.El) : run (C.pr f.tgt y) = run y :=
      sub_eq_zero.mp (mono_iff.mp h.1 _
        (f.src.full.sg.sub_mem (hspec _).1 (hspec _).1)
        (by rw [map_sub, (hspec _).2, (hspec _).2, C.pr_self f.tgt (C.pr_mem f.tgt y), sub_self]))
    let hgr : C.adm ((C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp run)) := by
      let sw : C.Arr := (f.src.snd f.tgt).pair (f.src.fst f.tgt)
      let G : C.Cut := sw.map f.graph
      have hEq : (C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp run) = G.sg := by
        ext z
        rw [AddSubgroup.mem_map]
        change _ ↔ z ∈ sw.map f.graph
        rw [mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hx := (hspec y).1
          have hfy : f (run y) = y := by rw [(hspec y).2, C.pr_self f.tgt hy]
          refine ⟨(f.src.id.pair f) (run y), mem_im.mpr ⟨run y, hx, rfl⟩, ?_⟩
          have e1 : (C.snd f.src f.tgt) ((C.inl f.src f.tgt) (C.pr f.src (run y)) + (C.inr f.src f.tgt) (f (run y))) = C.pr f.tgt (f (run y)) := C.snd_pair _ _ _ _
          have e2 : (C.fst f.src f.tgt) ((C.inl f.src f.tgt) (C.pr f.src (run y)) + (C.inr f.src f.tgt) (f (run y))) = C.pr f.src (C.pr f.src (run y)) := C.fst_pair _ _ _ _
          show sw ((f.src.id.pair f) (run y)) = (C.inl f.tgt f.src) y + (C.inr f.tgt f.src) (run y)
          rw [pair_apply (f := f.src.snd f.tgt) (g := f.src.fst f.tgt) rfl,
              pair_apply (f := f.src.id) (g := f) rfl]
          change (C.inl f.tgt f.src) ((C.snd f.src f.tgt) ((C.inl f.src f.tgt) (C.pr f.src (run y)) + (C.inr f.src f.tgt) (f (run y)))) +
            (C.inr f.tgt f.src) ((C.fst f.src f.tgt) ((C.inl f.src f.tgt) (C.pr f.src (run y)) + (C.inr f.src f.tgt) (f (run y)))) =
            (C.inl f.tgt f.src) y + (C.inr f.tgt f.src) (run y)
          rw [e1, e2, hfy, C.pr_self f.tgt hy, C.pr_self f.src hx, C.pr_self f.src hx]
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨x, hx, rfl⟩ := mem_im.mp hw
          have hfx : f x ∈ f.tgt.full := C.tgt_rule f.good x
          have hrx : run (f x) = x :=
            sub_eq_zero.mp (mono_iff.mp h.1 _ (f.src.full.sg.sub_mem (hspec _).1 hx)
              (by rw [map_sub, (hspec _).2, C.pr_self f.tgt hfx, sub_self]))
          have e1 : (C.snd f.src f.tgt) ((C.inl f.src f.tgt) (C.pr f.src x) + (C.inr f.src f.tgt) (f x)) = C.pr f.tgt (f x) := C.snd_pair _ _ _ _
          have e2 : (C.fst f.src f.tgt) ((C.inl f.src f.tgt) (C.pr f.src x) + (C.inr f.src f.tgt) (f x)) = C.pr f.src (C.pr f.src x) := C.fst_pair _ _ _ _
          refine ⟨f x, hfx, ?_⟩
          show (C.inl f.tgt f.src) (f x) + (C.inr f.tgt f.src) (run (f x)) = sw ((f.src.id.pair f) x)
          rw [pair_apply (f := f.src.snd f.tgt) (g := f.src.fst f.tgt) rfl,
              pair_apply (f := f.src.id) (g := f) rfl]
          change (C.inl f.tgt f.src) (f x) + (C.inr f.tgt f.src) (run (f x)) =
            (C.inl f.tgt f.src) ((C.snd f.src f.tgt) ((C.inl f.src f.tgt) (C.pr f.src x) + (C.inr f.src f.tgt) (f x))) +
            (C.inr f.tgt f.src) ((C.fst f.src f.tgt) ((C.inl f.src f.tgt) (C.pr f.src x) + (C.inr f.src f.tgt) (f x)))
          rw [e1, e2, hrx, C.pr_self f.tgt hfx, C.pr_self f.src hx, C.pr_self f.src hx]
      rw [hEq]
      exact G.adm
    ⟨f.tgt, f.src, run, C.graph_rule f.tgt f.src run hsrc (fun y => (hspec y).1) hgr⟩
  else f.tgt.zero f.src

lemma src_inv (f : C.Arr) : (inv f).src = f.tgt := by
  classical unfold inv; split_ifs <;> rfl

lemma tgt_inv (f : C.Arr) : (inv f).tgt = f.src := by
  classical unfold inv; split_ifs <;> rfl

lemma iso_comp_inv {f : C.Arr} (h : f.Iso) : Arr.comp f (inv f) = f.tgt.id := by
  classical
  refine arr_ext (src_inv f) rfl fun y => ?_
  unfold inv; rw [dif_pos h]
  exact (Classical.epsilon_spec (epi_iff.mp h.2 _ (C.pr_mem f.tgt y))).2

lemma iso_inv_comp {f : C.Arr} (h : f.Iso) : Arr.comp (inv f) f = f.src.id := by
  classical
  refine arr_ext rfl (tgt_inv f) fun x => ?_
  have h1 : (inv f) (f x) ∈ f.src.full ∧ f ((inv f) (f x)) = C.pr f.tgt (f x) := by
    unfold inv; rw [dif_pos h]
    exact Classical.epsilon_spec (epi_iff.mp h.2 _ (C.pr_mem f.tgt (f x)))
  have h2 : f ((inv f) (f x)) = f x := h1.2.trans (C.pr_self f.tgt (C.tgt_rule f.good x))
  exact sub_eq_zero.mp (mono_iff.mp h.1 _ (f.src.full.sg.sub_mem h1.1 (C.pr_mem f.src x))
    (by rw [map_sub, comp_apply, h2]; change f x - f (C.pr f.src x) = 0; rw [C.src_rule f.good x, sub_self]))

lemma iso_inv {f : C.Arr} (h : f.Iso) : (inv f).Iso := by
  refine ⟨mono_iff.mpr fun y hy h0 => ?_, epi_iff.mpr fun x hx => ?_⟩
  · have e := arr_congr_apply (iso_comp_inv h) y
    rw [comp_apply, h0, map_zero, id_apply (X := f.tgt) (src_inv f ▸ hy)] at e
    exact e.symm
  · refine ⟨f x, src_inv f ▸ C.tgt_rule f.good x, ?_⟩
    have e := arr_congr_apply (iso_inv_comp h) x
    rwa [comp_apply, id_apply (X := f.src) (tgt_inv f ▸ hx)] at e

lemma iso_inv_inv {f : C.Arr} (h : f.Iso) : inv (inv f) = f := by
  have hi := iso_inv h
  have e : Arr.comp (inv f) (inv (inv f)) = f.src.id := by
    have := iso_comp_inv hi
    rwa [tgt_inv] at this
  have e2 := congrArg (Arr.comp f) e
  rw [← comp_assoc, iso_comp_inv h, id_comp (by rw [tgt_inv, src_inv]), comp_id rfl] at e2
  exact e2

lemma iso_map_inv_eq_comap {f : C.Arr} (h : f.Iso) (U : C.Cut) :
    (inv f).map U = f.comap U :=
  cut_ext fun x => by
    rw [mem_map, mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨tgt_inv f ▸ C.tgt_rule (inv f).good y, ?_⟩
      have e := arr_congr_apply (iso_comp_inv h) y
      rw [comp_apply] at e
      rw [e]
      exact pr_mem_cut U f.tgt hy
    · rintro ⟨hx, hfx⟩
      refine ⟨f x, hfx, ?_⟩
      have e := arr_congr_apply (iso_inv_comp h) x
      rwa [comp_apply, id_apply (X := f.src) hx] at e

lemma iso_comap_inv_eq_map {f : C.Arr} (h : f.Iso) (U : C.Cut) :
    (inv f).comap U = f.map U := by
  rw [← iso_map_inv_eq_comap (iso_inv h), iso_inv_inv h]

lemma incl_on [C.Reg] (X : C.Ob) (U : C.Cut) : Arr.On (X.incl U) (X.sub U) X :=
  ⟨rfl, Reg.incl_tgt X (U ⊓ X.full) inf_le_right⟩

lemma mono_incl [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).Mono :=
  Reg.incl_mono X (U ⊓ X.full) inf_le_right

lemma im_incl [C.Reg] {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) : (X.incl U).im = U := by
  change (Reg.incl X (U ⊓ X.full) inf_le_right).im = U
  rw [Reg.incl_im, inf_eq_left.mpr hu]

lemma proj_on [C.Coker] (X : C.Ob) (U : C.Cut) : Arr.On (X.proj U) X (X.quot U) :=
  ⟨Coker.proj_src X (U ⊓ X.full) inf_le_right, rfl⟩

lemma epi_proj [C.Coker] (X : C.Ob) (U : C.Cut) : (X.proj U).Epi :=
  Coker.proj_epi X (U ⊓ X.full) inf_le_right

lemma ker_proj [C.Coker] {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) : (X.proj U).ker = U := by
  change (Coker.proj X (U ⊓ X.full) inf_le_right).ker = U
  rw [Coker.proj_ker, inf_eq_left.mpr hu]

lemma im_arr_incl_eq [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full :=
  Reg.incl_im X (U ⊓ X.full) inf_le_right

lemma map_incl_apply_mem [C.Reg] (X : C.Ob) (U : C.Cut) (v : C.El) :
    (X.incl U) v ∈ U ⊓ X.full := by
  rw [← im_arr_incl_eq X U]
  exact mem_im.mpr ⟨C.pr (X.sub U) v, C.pr_mem (X.sub U) v, C.src_rule (X.incl U).good v⟩

/-! ## `Length` and `Ranked` helpers -/

variable [C.Length]

lemma len_im_le_src (f : C.Arr) : len f.im ≤ f.src.rk := by
  have h := f.len_map_add le_rfl
  rw [show f.map f.src.full = f.im from rfl, inf_eq_right.mpr (ker_le_full f), Ob.len_full] at h
  linarith [Cut.len_nonneg f.ker]

lemma len_im_le_tgt (f : C.Arr) : len f.im ≤ f.tgt.rk :=
  len_mono (im_le_full f)

lemma Mono.len_eq {f : C.Arr} (m : f.Mono) : len f.im = f.src.rk := by
  have h := f.len_map_add le_rfl
  rw [show f.map f.src.full = f.im from rfl, m.ker, inf_bot_eq, Cut.len_bot, add_zero] at h
  exact h

lemma Mono.rk_le {f : C.Arr} (m : f.Mono) : f.src.rk ≤ f.tgt.rk :=
  m.len_eq ▸ len_im_le_tgt f

lemma Epi.rk_le {f : C.Arr} (e : f.Epi) : f.tgt.rk ≤ f.src.rk := by
  have := len_im_le_src f
  rwa [e.im, Ob.len_full] at this

lemma Iso.rk_eq {f : C.Arr} (i : f.Iso) : f.src.rk = f.tgt.rk :=
  le_antisymm i.1.rk_le i.2.rk_le

lemma rk_plus (X Y : C.Ob) : (HasPlus.plus X Y).rk = X.rk + Y.rk := by
  have h := (X.fst Y).len_map_add (U := (HasPlus.plus X Y).full) le_rfl
  have him : (X.fst Y).im = X.full := (epi_iff.mpr fun x hx =>
    ⟨(X.inl Y) x, show (X.inl Y) x ∈ (HasPlus.plus X Y).full from C.tgt_rule (C.inl_rule X Y) x, by
      change (Arr.comp (X.fst Y) (X.inl Y)) x = x
      rw [fst_inl, id_apply (X := X) hx]⟩).im
  have hker : (X.fst Y).ker = (X.inr Y).im := by
    apply cut_ext; intro z
    rw [mem_ker, mem_im]
    constructor
    · rintro ⟨hz, h0⟩
      refine ⟨(X.snd Y) z, C.tgt_rule (C.snd_rule X Y) z, ?_⟩
      have p := C.pair_fst_snd X Y z
      change (C.inl X Y) ((C.fst X Y) z) + (C.inr X Y) ((C.snd X Y) z) = C.pr (C.plus X Y) z at p
      have h0' : (C.fst X Y) z = 0 := h0
      rw [h0', map_zero, zero_add, C.pr_self (C.plus X Y) hz] at p
      exact p
    · rintro ⟨y, hy, rfl⟩
      refine ⟨C.tgt_rule (C.inr_rule X Y) y, ?_⟩
      change (Arr.comp (X.fst Y) (X.inr Y)) y = 0
      rw [fst_inr, zero_apply]
  have hlen_inr : len (X.inr Y).im = Y.rk :=
    (mono_iff.mpr fun y hy h0 => by
      have := arr_congr_apply (snd_inr X Y) y
      rw [comp_apply, h0, map_zero] at this
      exact (id_apply (X := Y) hy).symm.trans this.symm).len_eq
  rw [show (X.fst Y).map (HasPlus.plus X Y).full = (X.fst Y).im from rfl,
      him, inf_eq_right.mpr (show (X.fst Y).ker ≤ (HasPlus.plus X Y).full from ker_le_full _),
      hker, hlen_inr] at h
  exact h.symm

lemma mono_iff_len [C.Ranked] {f : C.Arr} : f.Mono ↔ len f = f.src.rk := by
  have h := f.len_map_add le_rfl
  rw [show f.map f.src.full = f.im from rfl, Arr.len_im, inf_eq_right.mpr (ker_le_full f), Ob.len_full] at h
  constructor
  · intro hm; rw [hm.ker, Cut.len_bot, add_zero] at h; exact h
  · intro hl
    have hk : len f.ker = 0 := by linarith
    exact (eq_of_len_eq bot_le (Cut.len_bot.trans hk.symm)).symm

lemma epi_iff_len [C.Ranked] {f : C.Arr} : f.Epi ↔ len f = f.tgt.rk := by
  change f.im = f.tgt.full ↔ len f.im = len f.tgt.full
  exact ⟨congrArg len, fun h => eq_of_len_eq (im_le_full f) h⟩

lemma Epi.iso_of_le [C.Ranked] {f : C.Arr} (e : f.Epi) (hle : f.src.rk ≤ f.tgt.rk) : f.Iso := by
  refine ⟨mono_iff_len.mpr (le_antisymm (len_im_le_src f) (by rw [epi_iff_len.mp e]; exact hle)), e⟩

lemma Epi.len_comp {g f : C.Arr} (hf : f.Epi) (h : f.tgt = g.src) :
    len (Arr.comp g f) = len g := by
  change len (Arr.comp g f).im = len g.im
  rw [hf.im_comp h]

/-! ## `Tensor` and `Ob` helpers -/

lemma ob_id_one [C.Tensor] : (1 : C.Ob).id = 1 := Tensor.id_one
lemma ob_id_mul [C.Tensor] (X Y : C.Ob) : (X * Y).id = X.id * Y.id := Tensor.id_mul X Y
lemma src_mul [C.Tensor] (f g : C.Arr) : (f * g).src = f.src * g.src := Tensor.src_mul f g
lemma tgt_mul [C.Tensor] (f g : C.Arr) : (f * g).tgt = f.tgt * g.tgt := Tensor.tgt_mul f g
lemma comp_mul_comp [C.Tensor] {f g h k : C.Arr} (e1 : g.tgt = f.src) (e2 : k.tgt = h.src) :
    Arr.comp f g * Arr.comp h k = Arr.comp (f * h) (g * k) := Tensor.comp_mul_comp e1 e2
lemma swap_on [C.Tensor] (X Y : C.Ob) : Arr.On (X.swap Y) (X * Y) (Y * X) := Tensor.braid_on X Y
lemma swap_swap [C.Tensor] (X Y : C.Ob) : Arr.comp (X.swap Y) (Y.swap X) = (Y * X).id :=
  Tensor.braid_braid X Y
lemma swap_nat [C.Tensor] (f g : C.Arr) :
    Arr.comp (f.tgt.swap g.tgt) (f * g) = Arr.comp (g * f) (f.src.swap g.src) :=
  Tensor.braid_nat f g
lemma swap_mul_left [C.Tensor] (X Y Z : C.Ob) :
    (X * Y).swap Z = Arr.comp (X.swap Z * Y.id) (X.id * Y.swap Z) := Tensor.braid_mul X Y Z

lemma mul_eq_comp [C.Tensor] (f g : C.Arr) :
    f * g = Arr.comp (f * g.tgt.id) (f.src.id * g) := by
  rw [← comp_mul_comp (g := f.src.id) (k := g) rfl rfl, comp_id rfl, id_comp rfl]

lemma mul_eq_comp' [C.Tensor] (f g : C.Arr) :
    f * g = Arr.comp (f.tgt.id * g) (f * g.src.id) := by
  rw [← comp_mul_comp (g := f) (k := g.src.id) rfl rfl, id_comp rfl, comp_id rfl]

lemma comp_mul_id [C.Tensor] {g f : C.Arr} (h : f.tgt = g.src) (X : C.Ob) :
    Arr.comp (g * X.id) (f * X.id) = Arr.comp g f * X.id := by
  rw [← comp_mul_comp h rfl, id_comp_self]

lemma id_mul_comp [C.Tensor] (X : C.Ob) {g f : C.Arr} (h : f.tgt = g.src) :
    Arr.comp (X.id * g) (X.id * f) = X.id * Arr.comp g f := by
  rw [← comp_mul_comp rfl h, id_comp_self]

omit [C.Length] in
lemma add_mul_arr [C.Tensor] {f g : C.Arr} (hp : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h := Tensor.add_mul hp h

lemma mono_swap [C.Tensor] (X Y : C.Ob) : (X.swap Y).Mono := by
  have h := swap_swap Y X
  have hm := mono_id (X * Y)
  rw [← h] at hm
  exact mono_iff.mpr fun x hx h0 => by
    have : (Arr.comp (Y.swap X) (X.swap Y)) x = 0 := by rw [comp_apply, h0, map_zero]
    exact mono_iff.mp hm x hx this

lemma epi_swap [C.Tensor] (X Y : C.Ob) : (X.swap Y).Epi := by
  apply epi_iff.mpr
  intro y hy
  have hy' : y ∈ (Y * X).full := by rwa [(swap_on X Y).tgt] at hy
  have h := arr_congr_apply (swap_swap X Y) y
  rw [comp_apply, id_apply (X := Y * X) hy'] at h
  exact ⟨(Y.swap X) y, (swap_on X Y).src ▸ (swap_on Y X).tgt ▸ C.tgt_rule (Y.swap X).good y, h⟩

lemma iso_swap [C.Tensor] (X Y : C.Ob) : (X.swap Y).Iso := ⟨mono_swap X Y, epi_swap X Y⟩

lemma mul_add_arr [C.Tensor] (h : C.Arr) {f g : C.Arr} (hp : f.Par g) :
    h * (f + g) = h * f + h * g := by
  have c (a : C.Arr) : h * a = Arr.comp (a.tgt.swap h.tgt) (Arr.comp (a * h) (h.src.swap a.src)) := by
    rw [← comp_assoc, swap_nat a h, comp_assoc, swap_swap, comp_id (by rw [src_mul])]
  rw [c (f + g), src_add, tgt_add, add_mul_arr hp,
      arr_add_comp (f := f * h) (g := g * h)
        ⟨by rw [src_mul, src_mul, hp.src], by rw [tgt_mul, tgt_mul, hp.tgt]⟩,
      comp_add _ (f := Arr.comp (f * h) (h.src.swap f.src)) (g := Arr.comp (g * h) (h.src.swap f.src))
        ⟨rfl, by rw [tgt_comp, tgt_comp, tgt_mul, tgt_mul, hp.tgt]⟩,
      ← c f, c g, hp.tgt, hp.src]

lemma swap_one_right [C.Tensor] (X : C.Ob) : X.swap 1 = X.id := by
  have h := swap_mul_left 1 1 X
  have h1 : (1 : C.Ob).swap X = Arr.comp ((1 : C.Ob).swap X) ((1 : C.Ob).swap X) := by
    simpa [ob_id_one, one_mul] using h
  have e : Arr.comp (X.swap 1) (Arr.comp ((1 : C.Ob).swap X) ((1 : C.Ob).swap X)) =
      Arr.comp (X.swap 1) ((1 : C.Ob).swap X) := congrArg (Arr.comp (X.swap 1)) h1.symm
  rw [← comp_assoc, swap_swap, id_comp (by rw [(swap_on ..).tgt, mul_one, one_mul])] at e
  have e2 : (1 : C.Ob).swap X = X.id := by rw [one_mul] at e; exact e
  have e3 := swap_swap 1 X
  rw [e2, id_comp (by rw [(swap_on X 1).tgt, one_mul]), mul_one] at e3
  exact e3

lemma zero_mul_arr [C.Tensor] (X Y : C.Ob) (h : C.Arr) :
    X.zero Y * h = (X * h.src).zero (Y * h.tgt) := by
  have e := add_mul_arr (arr_par_refl (X.zero Y)) h
  rw [add_zero_arr] at e
  apply arr_ext (src_mul _ _) (tgt_mul _ _)
  intro x
  have hx := arr_congr_apply e x
  rw [arr_add_apply (f := X.zero Y * h) (g := X.zero Y * h) (arr_par_refl _)] at hx
  exact add_left_cancel (hx.symm.trans (add_zero ((X.zero Y * h) x)).symm)

lemma mul_zero_arr [C.Tensor] (h : C.Arr) (X Y : C.Ob) :
    h * X.zero Y = (h.src * X).zero (h.tgt * Y) := by
  have e := mul_add_arr h (arr_par_refl (X.zero Y))
  rw [add_zero_arr] at e
  apply arr_ext (src_mul _ _) (tgt_mul _ _)
  intro x
  have hx := arr_congr_apply e x
  rw [arr_add_apply (f := h * X.zero Y) (g := h * X.zero Y) (arr_par_refl _)] at hx
  exact add_left_cancel (hx.symm.trans (add_zero ((h * X.zero Y) x)).symm)

end Conjectures.Bsd.MegaSatPageCompactness.SheetAux
