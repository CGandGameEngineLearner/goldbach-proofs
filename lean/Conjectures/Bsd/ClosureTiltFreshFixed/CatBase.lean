import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d

/-!
Minimal Sheet / Arr / Ob / Tensor / Rectangle / Map helper lemmas for
`Conjectures.Bsd.ClosureTiltFreshFixed`, placed in an isolated namespace
to avoid collisions.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Cat

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

section SheetBasic

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g h : C.Arr}

theorem cut_ext {U V : C.Cut} (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V :=
  Cut.sg_injective (AddSubgroup.ext h)

theorem mem_full {x : C.El} : x ∈ X.full ↔ x ∈ C.fiber X := Iff.rfl

theorem mem_bot {x : C.El} : x ∈ (⊥ : C.Cut) ↔ x = 0 := Iff.rfl

theorem mem_inf {x : C.El} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem mem_map {x : C.El} : x ∈ f.map U ↔ ∃ y ∈ U, f y = x := Iff.rfl

theorem mem_comap {x : C.El} : x ∈ f.comap U ↔ x ∈ C.fiber f.src ∧ f x ∈ U := Iff.rfl

theorem mem_ker {x : C.El} : x ∈ f.ker ↔ x ∈ C.fiber f.src ∧ f x = 0 := Iff.rfl

theorem mem_im {x : C.El} : x ∈ f.im ↔ ∃ y ∈ C.fiber f.src, f y = x := Iff.rfl

theorem apply_pr_src (f : C.Arr) (x : C.El) : f (C.pr f.src x) = f x :=
  C.src_rule f.good x

theorem apply_mem_tgt (f : C.Arr) (x : C.El) : f x ∈ C.fiber f.tgt :=
  C.tgt_rule f.good x

theorem pr_eq_self (X : C.Ob) {x : C.El} (hx : x ∈ C.fiber X) : C.pr X x = x :=
  C.pr_self X hx

theorem arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x : C.El, f x = g x) : f = g := by
  cases f; cases g; dsimp at hs ht h
  subst hs; subst ht
  congr; ext x; exact h x

theorem on_id (X : C.Ob) : Arr.On X.id X X := ⟨rfl, rfl⟩

theorem on_comp (hg : Arr.On g Y Z) (hf : Arr.On f X Y) : Arr.On (Arr.comp g f) X Z :=
  ⟨hf.src, hg.tgt⟩

theorem id_apply (X : C.Ob) (x : C.El) : X.id x = C.pr X x := rfl

theorem comp_apply (g f : C.Arr) (x : C.El) : Arr.comp g f x = g (f x) := rfl

theorem zero_apply (X Y : C.Ob) (x : C.El) : X.zero Y x = 0 := rfl

theorem neg_apply (f : C.Arr) (x : C.El) : (-f) x = -f x := rfl

theorem arrAdd_apply (f g : C.Arr) (hp : f.Par g) (x : C.El) : (f + g) x = f x + g x := by
  change f x + C.pr f.tgt (g (C.pr f.src x)) = f x + g x
  rw [hp.src, hp.tgt, apply_pr_src g x, pr_eq_self g.tgt (apply_mem_tgt g x)]

theorem sub_apply (f g : C.Arr) (hp : f.Par g) (x : C.El) : (f - g) x = f x - g x := by
  have hp' : f.Par (-g) := hp
  change (f + -g) x = f x - g x
  rw [arrAdd_apply f (-g) hp' x, neg_apply, sub_eq_add_neg]

theorem comp_assoc (h g f : C.Arr) :
    Arr.comp (Arr.comp h g) f = Arr.comp h (Arr.comp g f) :=
  arr_ext rfl rfl fun _ => rfl

theorem comp_id (f : C.Arr) : Arr.comp f f.src.id = f :=
  arr_ext rfl rfl fun x => apply_pr_src f x

theorem id_comp (f : C.Arr) : Arr.comp f.tgt.id f = f :=
  arr_ext rfl rfl fun x => pr_eq_self f.tgt (apply_mem_tgt f x)

theorem map_le_full (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := by
  rintro _ ⟨y, _, rfl⟩; exact apply_mem_tgt f y

theorem comap_le_full (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => hx.1

theorem ker_le_full (f : C.Arr) : f.ker ≤ f.src.full :=
  comap_le_full f ⊥

theorem im_le_full (f : C.Arr) : f.im ≤ f.tgt.full :=
  map_le_full f f.src.full

theorem map_mono (f : C.Arr) {U V : C.Cut} (h : U ≤ V) : f.map U ≤ f.map V := by
  rintro _ ⟨y, hy, rfl⟩; exact ⟨y, h hy, rfl⟩

theorem comap_mono (f : C.Arr) {U V : C.Cut} (h : U ≤ V) : f.comap U ≤ f.comap V :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem map_le_im (f : C.Arr) {U : C.Cut} (h : U ≤ f.src.full) : f.map U ≤ f.im :=
  map_mono f h

theorem map_bot (f : C.Arr) : f.map ⊥ = ⊥ := by
  apply cut_ext; intro x; constructor
  · rintro ⟨y, hy, rfl⟩; rw [mem_bot.mp hy]; exact map_zero f.run
  · intro hx; rw [mem_bot.mp hx]; exact ⟨0, AddSubgroup.zero_mem _, map_zero f.run⟩

theorem map_sup (f : C.Arr) (U V : C.Cut) : f.map (U ⊔ V) = f.map U ⊔ f.map V :=
  Cut.sg_injective (AddSubgroup.map_sup U.sg V.sg f.run)

theorem map_inf_le (f : C.Arr) (U V : C.Cut) : f.map (U ⊓ V) ≤ f.map U ⊓ f.map V :=
  le_inf (map_mono f inf_le_left) (map_mono f inf_le_right)

theorem comap_inf (f : C.Arr) (U V : C.Cut) : f.comap (U ⊓ V) = f.comap U ⊓ f.comap V := by
  apply cut_ext; intro x; simp [mem_comap, mem_inf]; tauto

theorem map_id {U : C.Cut} (h : U ≤ X.full) : X.id.map U = U := by
  apply cut_ext; intro x; constructor
  · rintro ⟨y, hy, rfl⟩; change C.pr X y ∈ U; rwa [pr_eq_self X (h hy)]
  · intro hx; exact ⟨x, hx, pr_eq_self X (h hx)⟩

theorem comap_id {U : C.Cut} (h : U ≤ X.full) : X.id.comap U = U := by
  apply cut_ext; intro x; constructor
  · rintro ⟨hx, hfx⟩; change C.pr X x ∈ U at hfx; rwa [pr_eq_self X hx] at hfx
  · intro hx; exact ⟨h hx, by change C.pr X x ∈ U; rwa [pr_eq_self X (h hx)]⟩

theorem map_comp (g f : C.Arr) (h : g.src = f.tgt) (U : C.Cut) :
    (Arr.comp g f).map U = g.map (f.map U) := by
  have _ := h
  apply cut_ext; intro x; constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩

theorem comap_comp (g f : C.Arr) (h : g.src = f.tgt) (U : C.Cut) :
    (Arr.comp g f).comap U = f.comap (g.comap U) := by
  apply cut_ext; intro x; constructor
  · rintro ⟨hx, hgfx⟩; exact ⟨hx, h.symm ▸ apply_mem_tgt f x, hgfx⟩
  · rintro ⟨hx, _, hgfx⟩; exact ⟨hx, hgfx⟩

theorem map_full (hs : f.src = X) : f.map X.full = f.im := by
  subst hs; rfl

theorem map_ker (f : C.Arr) : f.map f.ker = ⊥ := by
  apply cut_ext; intro x; constructor
  · rintro ⟨y, hy, rfl⟩; exact hy.2
  · intro hx; rw [mem_bot.mp hx]; exact ⟨0, ⟨AddSubgroup.zero_mem _, map_zero f.run⟩, map_zero f.run⟩

theorem ker_le_comap (f : C.Arr) (U : C.Cut) : f.ker ≤ f.comap U :=
  comap_mono f bot_le

theorem map_le_iff_le_comap {U V : C.Cut} (hU : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  constructor
  · intro h x hx; exact ⟨hU hx, h ⟨x, hx, rfl⟩⟩
  · rintro h _ ⟨x, hx, rfl⟩; exact (h hx).2

theorem map_eq_bot_iff {U : C.Cut} (hU : U ≤ f.src.full) :
    f.map U = ⊥ ↔ U ≤ f.ker := by
  rw [← le_bot_iff, map_le_iff_le_comap hU]; rfl

theorem comap_map_of_le {U : C.Cut} (hU : U ≤ f.src.full) :
    f.comap (f.map U) = U ⊔ f.ker := by
  apply cut_ext; intro x; constructor
  · rintro ⟨hx, y, hy, hfy⟩
    have hdiff : x - y ∈ f.ker := by
      refine ⟨(C.fiber f.src).sub_mem hx (hU hy), ?_⟩
      change f.run (x - y) = 0; rw [map_sub, hfy, sub_self]
    have : x = y + (x - y) := by abel
    rw [this]; exact AddSubgroup.add_mem_sup hy hdiff
  · intro hx
    have hx' : x ∈ U.sg ⊔ f.ker.sg := hx
    rw [AddSubgroup.mem_sup] at hx'
    obtain ⟨u, hu, k, hk, rfl⟩ := hx'
    refine ⟨(C.fiber f.src).add_mem (hU hu) hk.1, u, hu, ?_⟩
    change f.run u = f.run (u + k); rw [map_add, mem_ker.mp hk |>.2, add_zero]

theorem map_comap (f : C.Arr) (V : C.Cut) : f.map (f.comap V) = V ⊓ f.im := by
  apply cut_ext; intro x; constructor
  · rintro ⟨y, ⟨hy, hfy⟩, rfl⟩; exact ⟨hfy, y, hy, rfl⟩
  · rintro ⟨hxV, y, hy, rfl⟩; exact ⟨y, ⟨hy, hxV⟩, rfl⟩

theorem map_comap_of_le {V : C.Cut} (hV : V ≤ f.im) : f.map (f.comap V) = V := by
  rw [map_comap, inf_eq_left.mpr hV]

theorem epi_map_comap (he : f.Epi) {V : C.Cut} (hV : V ≤ f.tgt.full) :
    f.map (f.comap V) = V :=
  map_comap_of_le (he.symm ▸ hV)

theorem mono_comap_map (hm : f.Mono) {U : C.Cut} (hU : U ≤ f.src.full) :
    f.comap (f.map U) = U := by
  rw [comap_map_of_le hU, hm, sup_bot_eq]

theorem mono_map_inf (hm : f.Mono) {U V : C.Cut} (hU : U ≤ f.src.full) (hV : V ≤ f.src.full) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply cut_ext; intro x; constructor
  · exact fun hx => map_inf_le f U V hx
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hab : a - b ∈ f.ker := by
      refine ⟨(C.fiber f.src).sub_mem (hU ha) (hV hb), ?_⟩
      change f.run (a - b) = 0; rw [map_sub, hba, sub_self]
    rw [hm, mem_bot, sub_eq_zero] at hab
    subst hab; exact ⟨a, ⟨ha, hb⟩, rfl⟩

theorem mono_map_inj (hm : f.Mono) {U V : C.Cut} (hU : U ≤ f.src.full) (hV : V ≤ f.src.full)
    (he : f.map U = f.map V) : U = V := by
  rw [← mono_comap_map hm hU, ← mono_comap_map hm hV, he]

theorem mono_map_le_iff (hm : f.Mono) {U V : C.Cut} (hU : U ≤ f.src.full) (hV : V ≤ f.src.full) :
    f.map U ≤ f.map V ↔ U ≤ V := by
  rw [map_le_iff_le_comap hU, mono_comap_map hm hV]

theorem mono_comp (hg : g.Mono) (hf : f.Mono) (h : g.src = f.tgt) : (Arr.comp g f).Mono := by
  rw [Arr.Mono, Arr.ker, comap_comp g f h]
  change f.comap g.ker = ⊥
  rw [hg]; exact hf

theorem epi_comp (hg : g.Epi) (hf : f.Epi) (h : g.src = f.tgt) : (Arr.comp g f).Epi := by
  rw [Arr.Epi, Arr.im, map_comp g f h, show f.map (Arr.comp g f).src.full = f.im from rfl, hf, ← h]
  exact hg

theorem mono_of_comp_mono (h : g.src = f.tgt) (hm : (Arr.comp g f).Mono) : f.Mono := by
  apply le_bot_iff.mp
  rw [← hm, Arr.ker, Arr.ker, comap_comp g f h]
  exact comap_mono f bot_le

theorem epi_of_comp_epi (h : g.src = f.tgt) (he : (Arr.comp g f).Epi) : g.Epi := by
  apply le_antisymm (im_le_full g)
  rw [show g.tgt.full = (Arr.comp g f).tgt.full from rfl, ← he, Arr.im, map_comp g f h]
  exact map_mono g (h.symm ▸ im_le_full f)

theorem eq_zero_of_im_bot (hf : Arr.On f X Y) (h : f.im = ⊥) : f = X.zero Y := by
  apply arr_ext hf.src hf.tgt; intro x
  have hx : f x ∈ f.im := ⟨C.pr f.src x, C.pr_mem _ _, apply_pr_src f x⟩
  rw [h, mem_bot] at hx; exact hx

theorem im_zero (X Y : C.Ob) : (X.zero Y).im = ⊥ := by
  apply cut_ext; intro x; constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · intro hx; rw [mem_bot.mp hx]; exact ⟨0, AddSubgroup.zero_mem _, rfl⟩

theorem mono_id (X : C.Ob) : X.id.Mono := by
  rw [Arr.Mono, Arr.ker, comap_id bot_le]

theorem epi_id (X : C.Ob) : X.id.Epi := by
  rw [Arr.Epi]; change X.id.map X.full = X.full; exact map_id le_rfl

theorem iso_id (X : C.Ob) : X.id.Iso := ⟨mono_id X, epi_id X⟩

theorem iso_comp (hg : g.Iso) (hf : f.Iso) (h : g.src = f.tgt) : (Arr.comp g f).Iso :=
  ⟨mono_comp hg.1 hf.1 h, epi_comp hg.2 hf.2 h⟩

theorem mono_of_comp_eq_id {f g : C.Arr} (h : f.src = g.tgt) (he : Arr.comp f g = g.src.id) :
    g.Mono :=
  mono_of_comp_mono h (by rw [he]; exact mono_id _)

theorem epi_of_comp_eq_id {f g : C.Arr} (h : f.src = g.tgt) (he : Arr.comp f g = f.tgt.id) :
    f.Epi :=
  epi_of_comp_epi h (by rw [he]; exact epi_id _)

def inv (f : C.Arr) (hf : f.Iso) : C.Arr :=
  let φ : C.El →+ C.El :=
    { toFun := fun y =>
        if h : C.pr f.tgt y ∈ f.im then Classical.choose (mem_im.mp h) else 0
      map_zero' := by
        have h0 : C.pr f.tgt 0 ∈ f.im := by rw [map_zero]; exact AddSubgroup.zero_mem _
        rw [dite_eq_left h0]
        have hs := Classical.choose_spec (mem_im.mp h0)
        have hk : Classical.choose (mem_im.mp h0) ∈ f.ker :=
          mem_ker.mpr ⟨hs.1, by rw [hs.2, (C.pr f.tgt).map_zero]⟩
        rw [hf.1] at hk; exact hk
      map_add' := fun a b => by
        have ha : C.pr f.tgt a ∈ f.im := by rw [hf.2]; exact C.pr_mem _ _
        have hb : C.pr f.tgt b ∈ f.im := by rw [hf.2]; exact C.pr_mem _ _
        have hab : C.pr f.tgt (a + b) ∈ f.im := by rw [hf.2]; exact C.pr_mem _ _
        rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hab]
        have hfa := (Classical.choose_spec (mem_im.mp ha)).2
        have hfb := (Classical.choose_spec (mem_im.mp hb)).2
        have hfab := (Classical.choose_spec (mem_im.mp hab)).2
        have hda : Classical.choose (mem_im.mp hab) -
            (Classical.choose (mem_im.mp ha) + Classical.choose (mem_im.mp hb)) ∈ f.ker := by
          refine ⟨(C.fiber f.src).sub_mem (Classical.choose_spec (mem_im.mp hab)).1
            ((C.fiber f.src).add_mem (Classical.choose_spec (mem_im.mp ha)).1
              (Classical.choose_spec (mem_im.mp hb)).1), ?_⟩
          change f.run (Classical.choose (mem_im.mp hab) -
            (Classical.choose (mem_im.mp ha) + Classical.choose (mem_im.mp hb))) = 0
          rw [f.run.map_sub, f.run.map_add, hfab, hfa, hfb, (C.pr f.tgt).map_add, sub_self]
        rw [hf.1, mem_bot, sub_eq_zero] at hda
        exact hda }
  have hsrc : ∀ x, φ (C.pr f.tgt x) = φ x := fun x => by
    change (if h : C.pr f.tgt (C.pr f.tgt x) ∈ f.im then Classical.choose (mem_im.mp h) else 0) =
      (if h : C.pr f.tgt x ∈ f.im then Classical.choose (mem_im.mp h) else 0)
    simp only [pr_eq_self f.tgt (C.pr_mem f.tgt x)]
  have htgt : ∀ x, φ x ∈ C.fiber f.src := fun x => by
    have hx : C.pr f.tgt x ∈ f.im := by rw [hf.2]; exact C.pr_mem _ _
    change (if h : C.pr f.tgt x ∈ f.im then Classical.choose (mem_im.mp h) else 0) ∈ _
    rw [dite_eq_left hx]; exact (Classical.choose_spec (mem_im.mp hx)).1
  ⟨f.tgt, f.src, φ, C.graph_rule f.tgt f.src φ hsrc htgt (by
    have heq : (C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp φ) =
        (C.fiber f.src).map (C.inr f.tgt f.src + (C.inl f.tgt f.src).comp f.run) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : C.pr f.tgt y ∈ f.im := by rw [hf.2]; exact C.pr_mem _ _
        have hφy : φ y = Classical.choose (mem_im.mp hy') := dite_eq_left hy'
        refine ⟨φ y, htgt y, ?_⟩
        change C.inr f.tgt f.src (φ y) + C.inl f.tgt f.src (f (φ y)) =
          C.inl f.tgt f.src y + C.inr f.tgt f.src (φ y)
        have hcf : f.run (φ y) = y := by
          rw [hφy]; exact (Classical.choose_spec (mem_im.mp hy')).2.trans (pr_eq_self f.tgt hy)
        rw [hcf, add_comm]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨f x, apply_mem_tgt f x, ?_⟩
        have hfx : C.pr f.tgt (f x) ∈ f.im := by rw [hf.2]; exact C.pr_mem _ _
        have hφfx : φ (f x) = x := by
          have hk : Classical.choose (mem_im.mp hfx) - x ∈ f.ker := by
            refine ⟨(C.fiber f.src).sub_mem (Classical.choose_spec (mem_im.mp hfx)).1 hx, ?_⟩
            change f.run (Classical.choose (mem_im.mp hfx) - x) = 0
            rw [f.run.map_sub, (Classical.choose_spec (mem_im.mp hfx)).2,
              pr_eq_self f.tgt (apply_mem_tgt f x), sub_self]
          rw [hf.1, mem_bot, sub_eq_zero] at hk
          change (if h : C.pr f.tgt (f x) ∈ f.im then Classical.choose (mem_im.mp h) else 0) = x
          rw [dite_eq_left hfx]; exact hk
        change C.inl f.tgt f.src (f x) + C.inr f.tgt f.src (φ (f x)) =
          C.inr f.tgt f.src x + C.inl f.tgt f.src (f x)
        rw [hφfx, add_comm]
    rw [heq]
    have hsw := C.adm_map ((C.arrows f.src (C.plus f.tgt f.src)).add_mem
      (C.inr_rule f.tgt f.src) (C.comp_rule f.good (C.inl_rule f.tgt f.src))) (C.adm_fiber f.src)
    exact hsw)⟩

theorem inv_on (hf : f.Iso) : Arr.On (inv f hf) f.tgt f.src := ⟨rfl, rfl⟩

theorem comp_inv (hf : f.Iso) : Arr.comp f (inv f hf) = f.tgt.id :=
  arr_ext (f := Arr.comp f (inv f hf)) (g := f.tgt.id) rfl rfl fun y => by
    have hy : C.pr f.tgt y ∈ f.im := by rw [hf.2]; exact C.pr_mem _ _
    change f (if h : C.pr f.tgt y ∈ f.im then Classical.choose (mem_im.mp h) else 0) = C.pr f.tgt y
    rw [dite_eq_left hy]; exact (Classical.choose_spec (mem_im.mp hy)).2

theorem inv_comp (hf : f.Iso) : Arr.comp (inv f hf) f = f.src.id :=
  arr_ext (f := Arr.comp (inv f hf) f) (g := f.src.id) rfl rfl fun x => by
    have hfx : C.pr f.tgt (f x) ∈ f.im := by rw [hf.2]; exact C.pr_mem _ _
    change (if h : C.pr f.tgt (f x) ∈ f.im then Classical.choose (mem_im.mp h) else 0) = C.pr f.src x
    rw [dite_eq_left hfx]
    have hk : Classical.choose (mem_im.mp hfx) - C.pr f.src x ∈ f.ker := by
      refine ⟨(C.fiber f.src).sub_mem (Classical.choose_spec (mem_im.mp hfx)).1 (C.pr_mem _ _), ?_⟩
      change f.run (Classical.choose (mem_im.mp hfx) - C.pr f.src x) = 0
      rw [f.run.map_sub, (Classical.choose_spec (mem_im.mp hfx)).2, apply_pr_src f x,
        pr_eq_self f.tgt (apply_mem_tgt f x), sub_self]
    rw [hf.1, mem_bot, sub_eq_zero] at hk; exact hk

theorem inv_iso (hf : f.Iso) : (inv f hf).Iso :=
  ⟨mono_of_comp_eq_id rfl (comp_inv hf), epi_of_comp_eq_id rfl (inv_comp hf)⟩

theorem cancel_epi (he : f.Epi) {g h : C.Arr} (hg : g.src = f.tgt) (hh : h.src = f.tgt)
    (ht : g.tgt = h.tgt) (e : Arr.comp g f = Arr.comp h f) : g = h := by
  apply arr_ext (hg.trans hh.symm) ht; intro y
  have hy : C.pr f.tgt y ∈ f.im := by rw [he]; exact C.pr_mem _ _
  obtain ⟨x, _, hx⟩ := hy
  have he' := congrArg (fun k : C.Arr => k x) e
  change g (f x) = h (f x) at he'
  rw [hx] at he'
  rw [← apply_pr_src g y, hg, ← apply_pr_src h y, hh]
  exact he'

theorem cancel_mono (hm : f.Mono) {g h : C.Arr} (hg : g.tgt = f.src) (hh : h.tgt = f.src)
    (hs : g.src = h.src) (e : Arr.comp f g = Arr.comp f h) : g = h := by
  apply arr_ext hs (hg.trans hh.symm); intro x
  have hk : g x - h x ∈ f.ker := by
    refine ⟨(C.fiber f.src).sub_mem (hg ▸ apply_mem_tgt g x) (hh ▸ apply_mem_tgt h x), ?_⟩
    have he' := congrArg (fun k : C.Arr => k x) e
    change f.run (g x - h x) = 0; rw [map_sub]; exact sub_eq_zero.mpr he'
  rw [hm, mem_bot, sub_eq_zero] at hk; exact hk

theorem exact_of_shortExact (h : ShortExact f g) : Exact f g := h.toExact

end SheetBasic

section AbBasic

variable {C : Sheet} [C.Ab] {X Y : C.Ob} {U V : C.Cut}

theorem incl_tgt (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X :=
  Reg.incl_tgt X (U ⊓ X.full) inf_le_right

theorem incl_mono (X : C.Ob) (U : C.Cut) : (X.incl U).Mono :=
  Reg.incl_mono X (U ⊓ X.full) inf_le_right

theorem incl_im {U : C.Cut} (h : U ≤ X.full) : (X.incl U).im = U := by
  rw [Ob.incl, Reg.incl_im, inf_eq_left.mpr h]

theorem incl_on (X : C.Ob) (U : C.Cut) : Arr.On (X.incl U) (X.sub U) X :=
  ⟨rfl, incl_tgt X U⟩

theorem proj_src (X : C.Ob) (U : C.Cut) : (X.proj U).src = X :=
  Coker.proj_src X (U ⊓ X.full) inf_le_right

theorem proj_epi (X : C.Ob) (U : C.Cut) : (X.proj U).Epi :=
  Coker.proj_epi X (U ⊓ X.full) inf_le_right

theorem proj_ker {U : C.Cut} (h : U ≤ X.full) : (X.proj U).ker = U := by
  rw [Ob.proj, Coker.proj_ker, inf_eq_left.mpr h]

theorem proj_on (X : C.Ob) (U : C.Cut) : Arr.On (X.proj U) X (X.quot U) :=
  ⟨proj_src X U, rfl⟩

theorem shortExact_sub_quot {U : C.Cut} (h : U ≤ X.full) :
    ShortExact (X.incl U) (X.proj U) :=
  ⟨⟨(incl_tgt X U).trans (proj_src X U).symm, (incl_im h).trans (proj_ker h).symm⟩,
    incl_mono X U, proj_epi X U⟩

theorem iso_proj_bot [C.StrictZero] (X : C.Ob) : (X.proj ⊥).Iso := by
  rw [StrictZero.proj_bot]; exact iso_id X

theorem iso_incl_full [C.StrictZero] (X : C.Ob) : (X.incl X.full).Iso := by
  rw [StrictZero.incl_full]; exact iso_id X

theorem sub_full_eq [C.StrictZero] (X : C.Ob) : X.sub X.full = X := by
  change (X.incl X.full).src = X; rw [StrictZero.incl_full]; rfl

theorem quot_bot_eq [C.StrictZero] (X : C.Ob) : X.quot ⊥ = X := by
  change (X.proj ⊥).tgt = X; rw [StrictZero.proj_bot]; rfl

theorem map_incl_full {U : C.Cut} (h : U ≤ X.full) : (X.incl U).map (X.sub U).full = U := by
  rw [show (X.sub U).full = (X.incl U).src.full from rfl, map_full rfl, incl_im h]

theorem comap_incl {U V : C.Cut} (hU : U ≤ X.full) :
    (X.incl U).map ((X.incl U).comap V) = U ⊓ V := by
  rw [map_comap, incl_im hU, inf_comm]

theorem comap_proj_map {U V : C.Cut} (hU : U ≤ X.full) (hV : V ≤ X.full) :
    (X.proj U).comap ((X.proj U).map V) = V ⊔ U := by
  rw [comap_map_of_le (show V ≤ (X.proj U).src.full by rw [proj_src]; exact hV), proj_ker hU]

theorem eq_zero_of_full_bot [C.StrictZero] (h : X.full = ⊥) : X = 0 :=
  StrictZero.eq_zero X h

theorem full_eq_bot_iff [C.StrictZero] : X.full = ⊥ ↔ X = 0 :=
  ⟨StrictZero.eq_zero X, fun h => by subst h; exact Cut.sg_injective C.fiber_zero⟩

omit [C.Ab] in
theorem full_zero : (0 : C.Ob).full = ⊥ := Cut.sg_injective C.fiber_zero

omit [C.Ab] in
theorem pair_apply (a b : C.Arr) (hs : a.src = b.src) (x : C.El) :
    (a.pair b) x = C.inl a.tgt b.tgt (a x) + C.inr a.tgt b.tgt (b x) :=
  arrAdd_apply (Arr.comp (a.tgt.inl b.tgt) a) (Arr.comp (a.tgt.inr b.tgt) b) ⟨hs, rfl⟩ x

theorem factor_of_le_ker {f g : C.Arr} (h : g.src = f.src) (he : f.Epi)
    (hle : f.ker ≤ g.ker) :
    ∃ k : C.Arr, Arr.On k f.tgt g.tgt ∧ Arr.comp k f = g := by
  let φ : C.El →+ C.El :=
    { toFun := fun y =>
        if hy : C.pr f.tgt y ∈ f.im then g (Classical.choose (mem_im.mp hy)) else 0
      map_zero' := by
        have h0 : C.pr f.tgt 0 ∈ f.im := by rw [map_zero]; exact AddSubgroup.zero_mem _
        rw [dite_eq_left h0]
        have hs := Classical.choose_spec (mem_im.mp h0)
        have hk : Classical.choose (mem_im.mp h0) ∈ f.ker :=
          mem_ker.mpr ⟨hs.1, by rw [hs.2, (C.pr f.tgt).map_zero]⟩
        exact (hle hk).2
      map_add' := fun a b => by
        have ha : C.pr f.tgt a ∈ f.im := by rw [he]; exact C.pr_mem _ _
        have hb : C.pr f.tgt b ∈ f.im := by rw [he]; exact C.pr_mem _ _
        have hab : C.pr f.tgt (a + b) ∈ f.im := by rw [he]; exact C.pr_mem _ _
        rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hab]
        have hfa := (Classical.choose_spec (mem_im.mp ha)).2
        have hfb := (Classical.choose_spec (mem_im.mp hb)).2
        have hfab := (Classical.choose_spec (mem_im.mp hab)).2
        have hk : Classical.choose (mem_im.mp hab) -
            (Classical.choose (mem_im.mp ha) + Classical.choose (mem_im.mp hb)) ∈ f.ker := by
          refine ⟨(C.fiber f.src).sub_mem (Classical.choose_spec (mem_im.mp hab)).1
            ((C.fiber f.src).add_mem (Classical.choose_spec (mem_im.mp ha)).1
              (Classical.choose_spec (mem_im.mp hb)).1), ?_⟩
          change f.run (Classical.choose (mem_im.mp hab) -
            (Classical.choose (mem_im.mp ha) + Classical.choose (mem_im.mp hb))) = 0
          rw [f.run.map_sub, f.run.map_add, hfab, hfa, hfb, (C.pr f.tgt).map_add, sub_self]
        have hg0 : g.run (Classical.choose (mem_im.mp hab) -
            (Classical.choose (mem_im.mp ha) + Classical.choose (mem_im.mp hb))) = 0 := (hle hk).2
        rw [g.run.map_sub, g.run.map_add] at hg0
        exact sub_eq_zero.mp hg0 }
  have hsrc : ∀ y, φ (C.pr f.tgt y) = φ y := fun y => by
    change (if hy : C.pr f.tgt (C.pr f.tgt y) ∈ f.im then g (Classical.choose (mem_im.mp hy)) else 0) =
      (if hy : C.pr f.tgt y ∈ f.im then g (Classical.choose (mem_im.mp hy)) else 0)
    simp only [pr_eq_self f.tgt (C.pr_mem f.tgt y)]
  have htgt : ∀ y, φ y ∈ C.fiber g.tgt := fun y => by
    have hy : C.pr f.tgt y ∈ f.im := by rw [he]; exact C.pr_mem _ _
    change (if h : C.pr f.tgt y ∈ f.im then g (Classical.choose (mem_im.mp h)) else 0) ∈ _
    rw [dite_eq_left hy]; exact apply_mem_tgt g _
  have hgf : ∀ x, φ (f x) = g x := fun x => by
    have hfx : C.pr f.tgt (f x) ∈ f.im := by rw [he]; exact C.pr_mem _ _
    change (if hy : C.pr f.tgt (f x) ∈ f.im then g (Classical.choose (mem_im.mp hy)) else 0) = g x
    rw [dite_eq_left hfx]
    have hfc := (Classical.choose_spec (mem_im.mp hfx)).2
    have hk : Classical.choose (mem_im.mp hfx) - C.pr f.src x ∈ f.ker := by
      refine ⟨(C.fiber f.src).sub_mem (Classical.choose_spec (mem_im.mp hfx)).1 (C.pr_mem _ _), ?_⟩
      change f.run (Classical.choose (mem_im.mp hfx) - C.pr f.src x) = 0
      rw [f.run.map_sub, hfc, apply_pr_src f x, pr_eq_self f.tgt (apply_mem_tgt f x), sub_self]
    have hg0 : g.run (Classical.choose (mem_im.mp hfx) - C.pr f.src x) = 0 := (hle hk).2
    rw [g.run.map_sub, sub_eq_zero] at hg0
    rw [hg0, ← h, apply_pr_src g x]
  have hadm : C.adm ((C.fiber f.tgt).map (C.inl f.tgt g.tgt + (C.inr f.tgt g.tgt).comp φ)) := by
    have heq : (C.fiber f.tgt).map (C.inl f.tgt g.tgt + (C.inr f.tgt g.tgt).comp φ) =
        (f.pair g).im.sg := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : C.pr f.tgt y ∈ f.im := by rw [he]; exact C.pr_mem _ _
        obtain ⟨x, hx, hx'⟩ := hy'
        rw [pr_eq_self f.tgt hy] at hx'
        refine ⟨x, hx, ?_⟩
        rw [pair_apply f g h.symm]
        change C.inl f.tgt g.tgt (f x) + C.inr f.tgt g.tgt (g x) =
          C.inl f.tgt g.tgt y + C.inr f.tgt g.tgt (φ y)
        rw [← hgf x, hx']
      · rintro ⟨x, hx, rfl⟩
        refine ⟨f x, apply_mem_tgt f x, ?_⟩
        change C.inl f.tgt g.tgt (f x) + C.inr f.tgt g.tgt (φ (f x)) = (f.pair g) x
        rw [pair_apply f g h.symm, hgf x]
    rw [heq]; exact (f.pair g).im.adm
  let k : C.Arr := ⟨f.tgt, g.tgt, φ, C.graph_rule f.tgt g.tgt φ hsrc htgt hadm⟩
  exact ⟨k, ⟨rfl, rfl⟩, arr_ext h.symm rfl hgf⟩


end AbBasic

end Conjectures.Bsd.TiltFresh.Cat
