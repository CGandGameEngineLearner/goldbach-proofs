import Mathlib
import Conjectures.Bsd.ClosureLowerMixFixV1
import Conjectures.Bsd.ClosureMegaBackApi

/-!
Self-contained Sheet, Coh, and BackAPI helper lemmas over `SeedC03` and `MegaC14C15`
needed to port `Mix/Restoration.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.LowerMixFixP461RestorationFixed.SheetAux

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.MegaC14C15.Sheet

section Basic
variable {C : Sheet}

lemma cut_ext {U V : C.Cut} (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V := by
  apply Cut.sg_injective
  ext x
  exact h x

lemma mem_bot_iff {x : C.El} : x ∈ (⊥ : C.Cut) ↔ x = 0 := Iff.rfl

lemma mem_full_iff {X : C.Ob} {x : C.El} : x ∈ X.full ↔ x ∈ C.fiber X := Iff.rfl

lemma mem_inf_iff {U V : C.Cut} {x : C.El} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

lemma cut_zero_mem (U : C.Cut) : (0 : C.El) ∈ U := U.sg.zero_mem

lemma cut_add_mem (U : C.Cut) {x y : C.El} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy

lemma cut_neg_mem (U : C.Cut) {x : C.El} (hx : x ∈ U) : -x ∈ U :=
  U.sg.neg_mem hx

lemma cut_sub_mem (U : C.Cut) {x y : C.El} (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U :=
  U.sg.sub_mem hx hy

lemma cut_sum_mem {ι : Type*} (s : Finset ι) (U : C.Cut) (f : ι → C.El)
    (h : ∀ i ∈ s, f i ∈ U) : ∑ i ∈ s, f i ∈ U :=
  U.sg.sum_mem h

lemma mem_sup_of_add {U V : C.Cut} {x y : C.El} (hx : x ∈ U) (hy : y ∈ V) : x + y ∈ U ⊔ V :=
  (U ⊔ V).sg.add_mem ((le_sup_left : U ≤ U ⊔ V) hx) ((le_sup_right : V ≤ U ⊔ V) hy)

lemma mem_map_iff {f : C.Arr} {U : C.Cut} {y : C.El} :
    y ∈ f.map U ↔ ∃ x ∈ U, f x = y := Iff.rfl

lemma mem_comap_iff {f : C.Arr} {V : C.Cut} {x : C.El} :
    x ∈ f.comap V ↔ x ∈ f.src.full ∧ f x ∈ V := Iff.rfl

lemma mem_ker_iff {f : C.Arr} {x : C.El} :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f x = 0 := Iff.rfl

lemma mem_im_iff {f : C.Arr} {y : C.El} :
    y ∈ f.im ↔ ∃ x ∈ f.src.full, f x = y := Iff.rfl

lemma apply_pr (f : C.Arr) (x : C.El) : f (C.pr f.src x) = f x :=
  C.src_rule f.good x

lemma apply_mem (f : C.Arr) (x : C.El) : f x ∈ f.tgt.full :=
  C.tgt_rule f.good x

lemma pr_self {X : C.Ob} {x : C.El} (hx : x ∈ X.full) : C.pr X x = x :=
  C.pr_self X hx

lemma pr_mem (X : C.Ob) (x : C.El) : C.pr X x ∈ X.full :=
  C.pr_mem X x

lemma apply_id {X : C.Ob} {x : C.El} (hx : x ∈ X.full) : X.id x = x :=
  C.pr_self X hx

lemma apply_zero (X Y : C.Ob) (x : C.El) : X.zero Y x = 0 := rfl

lemma comp_apply (g f : C.Arr) (x : C.El) : Arr.comp g f x = g (f x) := rfl

lemma neg_apply (f : C.Arr) (x : C.El) : (-f) x = -f x := rfl

lemma arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x : C.El, f x = g x) : f = g := by
  cases f; cases g; simp only at hs ht; subst hs ht
  congr 1; ext x; exact h x

lemma arr_ext_mem {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x ∈ f.src.full, f x = g x) : f = g :=
  arr_ext hs ht fun x => by
    rw [← apply_pr f x, ← apply_pr g x, ← hs]
    exact h (C.pr f.src x) (pr_mem f.src x)

lemma arr_congr_apply {f g : C.Arr} (h : f = g) (x : C.El) : f x = g x :=
  congrArg (fun a => a x) h

lemma src_comp (g f : C.Arr) : (Arr.comp g f).src = f.src := rfl
lemma tgt_comp (g f : C.Arr) : (Arr.comp g f).tgt = g.tgt := rfl
lemma src_neg (f : C.Arr) : (-f).src = f.src := rfl
lemma tgt_neg (f : C.Arr) : (-f).tgt = f.tgt := rfl
lemma src_add (f g : C.Arr) : (f + g).src = f.src := rfl
lemma tgt_add (f g : C.Arr) : (f + g).tgt = f.tgt := rfl
lemma src_sub (f g : C.Arr) : (f - g).src = f.src := rfl
lemma tgt_sub (f g : C.Arr) : (f - g).tgt = f.tgt := rfl
lemma src_id (X : C.Ob) : X.id.src = X := rfl
lemma tgt_id (X : C.Ob) : X.id.tgt = X := rfl
lemma src_zero (X Y : C.Ob) : (X.zero Y).src = X := rfl
lemma tgt_zero (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl

lemma sum_apply {f g : C.Arr} (p : g.Par f) (x : C.El) : (f + g) x = f x + g x := by
  change f x + (C.pr f.tgt (g (C.pr f.src x))) = f x + g x
  rw [← p.src, apply_pr, ← p.tgt, pr_self (apply_mem g x)]

lemma sub_apply {f g : C.Arr} (p : g.Par f) (x : C.El) : (f - g) x = f x - g x := by
  have pn : (-g).Par f := ⟨p.src, p.tgt⟩
  change (f + -g) x = f x - g x
  rw [sum_apply pn x, neg_apply, sub_eq_add_neg]

lemma sum_comp {f g h : C.Arr} (p : g.Par f) :
    Arr.comp (f + g) h = Arr.comp f h + Arr.comp g h :=
  arr_ext rfl rfl fun x => by
    have ph : (Arr.comp g h).Par (Arr.comp f h) := ⟨rfl, p.tgt⟩
    rw [comp_apply, sum_apply p, sum_apply ph, comp_apply, comp_apply]

lemma comp_add {f g h : C.Arr} (p : h.Par g) :
    Arr.comp f (g + h) = Arr.comp f g + Arr.comp f h :=
  arr_ext rfl rfl fun x => by
    have ph : (Arr.comp f h).Par (Arr.comp f g) := ⟨p.src, rfl⟩
    rw [comp_apply, sum_apply p, map_add, sum_apply ph, comp_apply, comp_apply]

lemma comp_assoc (h g f : C.Arr) :
    Arr.comp (Arr.comp h g) f = Arr.comp h (Arr.comp g f) :=
  arr_ext rfl rfl fun _ => rfl

lemma comp_id {f : C.Arr} {X : C.Ob} (h : f.src = X) : Arr.comp f X.id = f :=
  arr_ext (by simpa [src_comp, src_id] using h.symm) rfl fun x => by
    rw [comp_apply, ← h]; exact apply_pr f x

lemma id_comp {f : C.Arr} {X : C.Ob} (h : f.tgt = X) : Arr.comp X.id f = f :=
  arr_ext rfl (by simpa [tgt_comp, tgt_id] using h.symm) fun x => by
    rw [comp_apply, ← h]; exact pr_self (apply_mem f x)

lemma ker_le_full (f : C.Arr) : f.ker ≤ f.src.full := fun _ hx => hx.1
lemma im_le_full (f : C.Arr) : f.im ≤ f.tgt.full := fun _ ⟨_, _, e⟩ => e ▸ apply_mem f _
lemma comap_le_full (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full := fun _ hx => hx.1
lemma ker_le_comap (f : C.Arr) (U : C.Cut) : f.ker ≤ f.comap U := by
  intro x hx
  rw [mem_ker_iff] at hx
  rw [mem_comap_iff]
  exact ⟨hx.1, by rw [hx.2]; exact cut_zero_mem U⟩

lemma map_mono (f : C.Arr) {U V : C.Cut} (h : U ≤ V) : f.map U ≤ f.map V :=
  fun _ ⟨x, hx, e⟩ => ⟨x, h hx, e⟩

lemma map_le_im (f : C.Arr) (U : C.Cut) : f.map U ≤ f.im := by
  intro y ⟨x, _, e⟩
  refine ⟨C.pr f.src x, pr_mem f.src x, ?_⟩
  rw [apply_pr, e]

lemma map_bot (f : C.Arr) : f.map ⊥ = ⊥ :=
  cut_ext fun y =>
    ⟨fun ⟨x, hx, e⟩ => by
      have hx0 : x = 0 := hx
      rw [mem_bot_iff, ← e, hx0, map_zero],
     fun hy => by
      have hy0 : y = 0 := hy
      exact ⟨0, cut_zero_mem ⊥, by rw [hy0, map_zero]⟩⟩

lemma map_sup (f : C.Arr) (U V : C.Cut) : f.map (U ⊔ V) = f.map U ⊔ f.map V := by
  apply le_antisymm
  · intro y ⟨x, hx, e⟩
    rw [← e]
    change x ∈ U.sg ⊔ V.sg at hx
    rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    exact mem_sup_of_add ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  · exact sup_le (map_mono f le_sup_left) (map_mono f le_sup_right)

lemma map_finset_sup {ι : Type*} (f : C.Arr) (s : Finset ι) (g : ι → C.Cut) :
    f.map (s.sup g) = s.sup (fun i => f.map (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_bot]
  | @insert a s _ ih => rw [Finset.sup_insert, map_sup, ih, Finset.sup_insert]

lemma map_comp (g f : C.Arr) (U : C.Cut) : (Arr.comp g f).map U = g.map (f.map U) :=
  cut_ext fun z =>
    ⟨fun ⟨x, hx, e⟩ => ⟨f x, ⟨x, hx, rfl⟩, e⟩,
     fun ⟨_, ⟨x, hx, e1⟩, e2⟩ => ⟨x, hx, by change g (f x) = _; rw [e1, e2]⟩⟩

lemma map_ker (f : C.Arr) : f.map f.ker = ⊥ :=
  cut_ext fun y =>
    ⟨fun ⟨x, hx, e⟩ => by
      have hx' : x ∈ f.src.full ∧ f x = 0 := hx
      rw [mem_bot_iff, ← e, hx'.2],
     fun hy => by
      have hy0 : y = 0 := hy
      exact ⟨0, mem_ker_iff.mpr ⟨cut_zero_mem _, map_zero _⟩, by rw [hy0, map_zero]⟩⟩

lemma map_id {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) : X.id.map U = U :=
  cut_ext fun y =>
    ⟨fun ⟨x, hx, e⟩ => by rw [← e, apply_id (h hx)]; exact hx,
     fun hy => ⟨y, hy, apply_id (h hy)⟩⟩

lemma map_le_iff_le_comap {f : C.Arr} {U V : C.Cut} (h : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V :=
  ⟨fun hm _ hx => mem_comap_iff.mpr ⟨h hx, hm ⟨_, hx, rfl⟩⟩,
   fun hc _ ⟨_, hx, e⟩ => e ▸ (mem_comap_iff.mp (hc hx)).2⟩

lemma im_comp (g f : C.Arr) : (Arr.comp g f).im = g.map f.im :=
  map_comp g f f.src.full

lemma im_comp_epi {g f : C.Arr} (hf : f.Epi) (h : f.tgt = g.src) : (Arr.comp g f).im = g.im := by
  rw [im_comp, hf, h, Arr.im]

lemma ker_comp {g f : C.Arr} (h : f.tgt = g.src) : (Arr.comp g f).ker = f.comap g.ker :=
  cut_ext fun x => by
    rw [mem_ker_iff, mem_comap_iff, mem_ker_iff]
    exact ⟨fun ⟨hx, e⟩ => ⟨hx, ⟨h ▸ apply_mem f x, e⟩⟩,
           fun ⟨hx, ⟨_, e⟩⟩ => ⟨hx, e⟩⟩

lemma le_ker_sub (f g : C.Arr) (p : g.Par f) : f.ker ⊓ g.ker ≤ (f - g).ker := by
  intro x hx
  have hf := mem_ker_iff.mp hx.1
  have hg := mem_ker_iff.mp hx.2
  rw [mem_ker_iff]
  exact ⟨hf.1, by rw [sub_apply p x, hf.2, hg.2, sub_self]⟩

lemma mono_iff {f : C.Arr} : f.Mono ↔ ∀ x ∈ f.src.full, f x = 0 → x = 0 :=
  ⟨fun h x hx e => by
    have : x ∈ f.ker := mem_ker_iff.mpr ⟨hx, e⟩
    rw [h] at this; exact this,
   fun h => cut_ext fun x =>
    ⟨fun hx => by
      have hx' := mem_ker_iff.mp hx
      exact h x hx'.1 hx'.2,
     fun hx => by
      have hx0 : x = 0 := hx
      rw [hx0]; exact mem_ker_iff.mpr ⟨cut_zero_mem _, map_zero _⟩⟩⟩

lemma epi_iff {f : C.Arr} : f.Epi ↔ ∀ y ∈ f.tgt.full, ∃ x ∈ f.src.full, f x = y :=
  ⟨fun h y hy => by rw [← h] at hy; exact hy,
   fun h => le_antisymm (im_le_full f) h⟩

lemma mono_comp {g f : C.Arr} (hg : g.Mono) (hf : f.Mono) (h : f.tgt = g.src) :
    (Arr.comp g f).Mono :=
  mono_iff.mpr fun x hx e =>
    mono_iff.mp hf x hx (mono_iff.mp hg (f x) (h ▸ apply_mem f x) e)

lemma epi_comp {g f : C.Arr} (hg : g.Epi) (hf : f.Epi) (h : f.tgt = g.src) :
    (Arr.comp g f).Epi := by
  change (Arr.comp g f).im = (Arr.comp g f).tgt.full
  rw [im_comp_epi hf h, hg]
  rfl

lemma mono_of_comp {g f : C.Arr} (h : (Arr.comp g f).Mono) : f.Mono :=
  mono_iff.mpr fun x hx e => mono_iff.mp h x hx (by rw [comp_apply, e, map_zero])

lemma epi_of_comp {g f : C.Arr} (h : (Arr.comp g f).Epi) : g.Epi :=
  le_antisymm (im_le_full g) fun y hy => by
    have h' : (Arr.comp g f).im = g.tgt.full := h
    rw [← h'] at hy
    obtain ⟨x, _, e⟩ := hy
    exact ⟨C.pr g.src (f x), pr_mem g.src _, by rw [apply_pr]; exact e⟩

lemma pair_apply {f g : C.Arr} (h : f.src = g.src) (x : C.El) :
    f.pair g x = C.inl f.tgt g.tgt (f x) + C.inr f.tgt g.tgt (g x) := by
  have p : (Arr.comp (f.tgt.inr g.tgt) g).Par (Arr.comp (f.tgt.inl g.tgt) f) :=
    ⟨h.symm, rfl⟩
  exact sum_apply p x

lemma ker_pair {f g : C.Arr} (h : f.src = g.src) : (f.pair g).ker = f.ker ⊓ g.ker := by
  apply cut_ext
  intro x
  rw [mem_ker_iff, mem_inf_iff, mem_ker_iff, mem_ker_iff,
      show (f.pair g).src = f.src from rfl, ← h]
  constructor
  · intro ⟨hx, e⟩
    rw [pair_apply h x] at e
    have h1 := congrArg (C.fst f.tgt g.tgt) e
    rw [C.fst_pair, map_zero, pr_self (apply_mem f x)] at h1
    have h2 := congrArg (C.snd f.tgt g.tgt) e
    rw [C.snd_pair, map_zero, pr_self (apply_mem g x)] at h2
    exact ⟨⟨hx, h1⟩, ⟨h.symm ▸ hx, h2⟩⟩
  · intro ⟨⟨hx, e1⟩, ⟨_, e2⟩⟩
    exact ⟨hx, by rw [pair_apply h x, e1, e2, map_zero, map_zero, add_zero]⟩

lemma copair_apply {f g : C.Arr} (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (C.fst f.src g.src z) + g (C.snd f.src g.src z) := by
  have p : (Arr.comp g (f.src.snd g.src)).Par (Arr.comp f (f.src.fst g.src)) :=
    ⟨rfl, h.symm⟩
  exact sum_apply p z

lemma im_copair {f g : C.Arr} (h : f.tgt = g.tgt) :
    (f.copair g).im = f.im ⊔ g.im := by
  apply le_antisymm
  · intro y ⟨z, _, e⟩
    rw [← e, copair_apply h z]
    exact mem_sup_of_add
      ⟨C.fst f.src g.src z, C.tgt_rule (C.fst_rule f.src g.src) z, rfl⟩
      ⟨C.snd f.src g.src z, C.tgt_rule (C.snd_rule f.src g.src) z, rfl⟩
  · refine sup_le ?_ ?_
    · intro y ⟨x, _, e⟩
      refine ⟨C.inl f.src g.src x, C.tgt_rule (C.inl_rule f.src g.src) x, ?_⟩
      rw [copair_apply h]
      have h1 := C.fst_pair f.src g.src x 0
      rw [map_zero, add_zero] at h1
      have h2 := C.snd_pair f.src g.src x 0
      rw [map_zero, add_zero] at h2
      rw [h1, h2, map_zero, g.run.map_zero, add_zero, apply_pr, e]
    · intro y ⟨x, _, e⟩
      refine ⟨C.inr f.src g.src x, C.tgt_rule (C.inr_rule f.src g.src) x, ?_⟩
      rw [copair_apply h]
      have h1 := C.fst_pair f.src g.src 0 x
      rw [map_zero, zero_add] at h1
      have h2 := C.snd_pair f.src g.src 0 x
      rw [map_zero, zero_add] at h2
      rw [h1, h2, map_zero, f.run.map_zero, zero_add, apply_pr, e]

lemma src_pair (f g : C.Arr) : (f.pair g).src = f.src := rfl
lemma tgt_pair (f g : C.Arr) : (f.pair g).tgt = Ob.plus f.tgt g.tgt := rfl
lemma src_copair (f g : C.Arr) : (f.copair g).src = Ob.plus f.src g.src := rfl
lemma tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl

lemma arr_inv_exists [C.Ab] {f : C.Arr} (hf : f.Iso) :
    ∃ g : C.Arr, Arr.On g f.tgt f.src ∧ g.Iso ∧
      Arr.comp g f = f.src.id ∧ Arr.comp f g = f.tgt.id := by
  have hm := mono_iff.mp hf.1
  have he := epi_iff.mp hf.2
  classical
  let gfun : C.El → C.El := fun y =>
    (he (C.pr f.tgt y) (pr_mem f.tgt y)).choose
  have hg_spec : ∀ y : C.El, gfun y ∈ f.src.full ∧ f (gfun y) = C.pr f.tgt y := fun y =>
    (he (C.pr f.tgt y) (pr_mem f.tgt y)).choose_spec
  have hg_inj : ∀ x ∈ f.src.full, gfun (f x) = x := fun x hx => by
    have h1 := hg_spec (f x)
    have hsub : f (gfun (f x) - x) = 0 := by
      rw [map_sub, h1.2, pr_self (apply_mem f x), sub_self]
    exact sub_eq_zero.mp (hm _ (cut_sub_mem _ h1.1 hx) hsub)
  let ghom : C.El →+ C.El :=
    { toFun := gfun
      map_zero' := by
        have h1 := hg_spec 0
        rw [map_zero] at h1
        exact hm _ h1.1 h1.2
      map_add' := fun y1 y2 => by
        have h1 := hg_spec y1
        have h2 := hg_spec y2
        have h12 := hg_spec (y1 + y2)
        have hsub : f (gfun (y1 + y2) - (gfun y1 + gfun y2)) = 0 := by
          rw [map_sub, map_add, h12.2, h1.2, h2.2, map_add, sub_self]
        exact sub_eq_zero.mp (hm _ (cut_sub_mem _ h12.1 (cut_add_mem _ h1.1 h2.1)) hsub) }
  have hg_src : ∀ y, ghom (C.pr f.tgt y) = ghom y := fun y => by
    have h1 := hg_spec (C.pr f.tgt y)
    have h2 := hg_spec y
    have hsub : f (gfun (C.pr f.tgt y) - gfun y) = 0 := by
      rw [map_sub, h1.2, h2.2, pr_self (pr_mem f.tgt y), sub_self]
    exact sub_eq_zero.mp (hm _ (cut_sub_mem _ h1.1 h2.1) hsub)
  have hg_tgt : ∀ y, ghom y ∈ C.fiber f.src := fun y => (hg_spec y).1
  have hg_graph : C.adm ((C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp ghom)) := by
    let sw : C.Arr := Arr.comp ((f.src.snd f.tgt).pair (f.src.fst f.tgt)) (f.src.id.pair f)
    have hsw_apply : ∀ x : C.El, sw x = C.inl f.tgt f.src (f x) + C.inr f.tgt f.src (C.pr f.src x) := fun x => by
      change ((f.src.snd f.tgt).pair (f.src.fst f.tgt)) ((f.src.id.pair f) x) = _
      rw [pair_apply (f := f.src.snd f.tgt) (g := f.src.fst f.tgt) rfl,
          pair_apply (f := f.src.id) (g := f) rfl]
      change C.inl f.tgt f.src (C.snd f.src f.tgt (C.inl f.src f.tgt (C.pr f.src x) + C.inr f.src f.tgt (f x))) +
             C.inr f.tgt f.src (C.fst f.src f.tgt (C.inl f.src f.tgt (C.pr f.src x) + C.inr f.src f.tgt (f x))) = _
      rw [C.snd_pair, C.fst_pair, pr_self (apply_mem f x), pr_self (pr_mem f.src x)]
    have heq : (C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp ghom) = sw.im.sg := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨gfun y, (hg_spec y).1, ?_⟩
        rw [hsw_apply, (hg_spec y).2, pr_self hy, pr_self (hg_spec y).1]
        rfl
      · rintro ⟨x, hx, rfl⟩
        refine ⟨f x, apply_mem f x, ?_⟩
        have h1 := hsw_apply x
        rw [C.pr_self f.src hx] at h1
        rw [h1]
        change C.inl f.tgt f.src (f x) + C.inr f.tgt f.src (gfun (f x)) = _
        rw [hg_inj x hx]
    rw [heq]
    exact sw.im.adm
  let g : C.Arr := ⟨f.tgt, f.src, ghom, C.graph_rule f.tgt f.src ghom hg_src hg_tgt hg_graph⟩
  have hgf : Arr.comp g f = f.src.id := arr_ext rfl rfl fun x => by
    change gfun (f x) = C.pr f.src x
    rw [← apply_pr f x, hg_inj _ (pr_mem f.src x)]
  have hfg : Arr.comp f g = f.tgt.id := arr_ext rfl rfl fun y => by
    change f (gfun y) = C.pr f.tgt y
    exact (hg_spec y).2
  refine ⟨g, ⟨rfl, rfl⟩, ⟨?_, ?_⟩, hgf, hfg⟩
  · exact mono_iff.mpr fun y hy e => by
      have h1 := congrArg f e
      change f (gfun y) = f 0 at h1
      rw [map_zero, (hg_spec y).2, pr_self hy] at h1
      exact h1
  · exact epi_iff.mpr fun x hx => ⟨f x, apply_mem f x, hg_inj x hx⟩

end Basic

section LengthAndLinear
variable {C : Sheet}

lemma len_eq_zero_iff [C.Length] [C.Ranked] {U : C.Cut} : len U = 0 ↔ U = ⊥ := by
  constructor
  · intro h
    by_contra hne
    have hlt : (⊥ : C.Cut) < U := lt_of_le_of_ne bot_le (Ne.symm hne)
    have hl : len (⊥ : C.Cut) < len U := Ranked.strict hlt
    rw [Cut.len_bot, h] at hl
    exact lt_irrefl 0 hl
  · intro h
    rw [h, Cut.len_bot]

lemma arr_len_add_ker [C.Length] (f : C.Arr) : len f + len f.ker = f.src.rk := by
  have h := (Length.charge C).map f (le_refl f.src.full)
  rw [inf_eq_right.mpr (ker_le_full f)] at h
  exact h

lemma arr_len_map_mono [C.Length] {f : C.Arr} (hf : f.Mono) {U : C.Cut} (h : U ≤ f.src.full) :
    len (f.map U) = len U := by
  have hm := (Length.charge C).map f h
  rw [hf, inf_bot_eq, (Length.charge C).zero, add_zero] at hm
  exact hm

lemma arr_len_eq_of_mono [C.Length] {f : C.Arr} (hf : f.Mono) : len f = f.src.rk :=
  arr_len_map_mono hf le_rfl

lemma arr_len_eq_of_epi [C.Length] {f : C.Arr} (hf : f.Epi) : len f = f.tgt.rk := by
  change len f.im = len f.tgt.full
  rw [hf]

lemma arr_iso_of_mono_le [C.Length] [C.Ranked] {f : C.Arr} (hf : f.Mono)
    (h : f.tgt.rk ≤ f.src.rk) : f.Iso := by
  refine ⟨hf, ?_⟩
  have hl : len f.im = f.src.rk := arr_len_eq_of_mono hf
  have hge : len f.tgt.full ≤ len f.im := by rw [hl]; exact h
  by_contra hne
  have hlt : f.im < f.tgt.full := lt_of_le_of_ne (im_le_full f) hne
  exact not_lt.mpr hge (Ranked.strict hlt)

lemma arr_len_val [C.Length] (U V : C.Cut) : len (U ⊓ V) + len (U ⊔ V) = len U + len V :=
  (Length.charge C).val U V

lemma arr_len_mono_cut [C.Length] {U V : C.Cut} (h : U ≤ V) : len U ≤ len V :=
  Length.mono h

lemma sca_apply_src [C.Linear ℂ] (X : C.Ob) (a : ℂ) : (X.sca a).src = X :=
  ((Sheet.Linear.scalar a).on X).src

lemma sca_apply_tgt [C.Linear ℂ] (X : C.Ob) (a : ℂ) : (X.sca a).tgt = X :=
  ((Sheet.Linear.scalar a).on X).tgt

lemma src_smul [C.Linear ℂ] (a : ℂ) (f : C.Arr) : (a • f).src = f.src := rfl
lemma tgt_smul [C.Linear ℂ] (a : ℂ) (f : C.Arr) : (a • f).tgt = f.tgt := sca_apply_tgt f.tgt a

lemma smul_comp [C.Linear ℂ] (a : ℂ) (g f : C.Arr) :
    Arr.comp (a • g) f = a • Arr.comp g f :=
  arr_ext rfl rfl fun _ => rfl

lemma comp_smul [C.Linear ℂ] (a : ℂ) (g f : C.Arr) (h : f.tgt = g.src) :
    Arr.comp g (a • f) = a • Arr.comp g f := by
  have hn := (Sheet.Linear.scalar a).natural g
  rw [show g.src = f.tgt from h.symm] at hn
  change Arr.comp g (Arr.comp ((Sheet.Linear.scalar a).app f.tgt) f) = Arr.comp ((Sheet.Linear.scalar a).app g.tgt) (Arr.comp g f)
  rw [← comp_assoc, hn, comp_assoc]

lemma mul_smul_arr [C.Linear ℂ] (a b : ℂ) (f : C.Arr) :
    a • (b • f) = (a * b) • f := by
  have ht : (b • f).tgt = f.tgt := tgt_smul b f
  change Arr.comp ((Sheet.Linear.scalar a).app (b • f).tgt) (Arr.comp ((Sheet.Linear.scalar b).app f.tgt) f) = Arr.comp ((Sheet.Linear.scalar (a * b)).app f.tgt) f
  rw [ht, ← comp_assoc, ← Sheet.Linear.mul f.tgt a b]

lemma one_smul_arr [C.Linear ℂ] (f : C.Arr) : (1 : ℂ) • f = f := by
  change Arr.comp ((Sheet.Linear.scalar (1 : ℂ)).app f.tgt) f = f
  rw [Sheet.Linear.one f.tgt, id_comp rfl]

lemma add_smul_arr [C.Linear ℂ] (a b : ℂ) (f : C.Arr) :
    (a + b) • f = a • f + b • f := by
  change Arr.comp ((Sheet.Linear.scalar (a + b)).app f.tgt) f = Arr.comp (f.tgt.sca a) f + Arr.comp (f.tgt.sca b) f
  rw [Sheet.Linear.add f.tgt a b]
  exact sum_comp ⟨(sca_apply_src f.tgt b).trans (sca_apply_src f.tgt a).symm,
                  (sca_apply_tgt f.tgt b).trans (sca_apply_tgt f.tgt a).symm⟩

lemma sub_smul_arr [C.Linear ℂ] (a b : ℂ) (f : C.Arr) :
    a • f - b • f = (a - b) • f := by
  have h0 : (a - b) • f + b • f = a • f := by
    rw [← add_smul_arr, sub_add_cancel]
  have hp : (b • f).Par (a • f) := ⟨rfl, (tgt_smul b f).trans (tgt_smul a f).symm⟩
  have hp' : (b • f).Par ((a - b) • f) := ⟨rfl, (tgt_smul b f).trans (tgt_smul (a - b) f).symm⟩
  apply arr_ext (by rw [src_sub, src_smul, src_smul]) (by rw [tgt_sub, tgt_smul, tgt_smul])
  intro x
  have h2 := arr_congr_apply h0 x
  rw [sum_apply hp' x] at h2
  rw [sub_apply hp x]
  exact (eq_sub_of_add_eq h2).symm

lemma le_ker_smul [C.Linear ℂ] (t : C.Arr) (x : ℂ) : t.ker ≤ (x • t).ker := by
  have hs : t.tgt = (t.tgt.sca x).src := (sca_apply_src t.tgt x).symm
  rw [show x • t = Arr.comp (t.tgt.sca x) t from rfl, ker_comp hs]
  exact ker_le_comap t _

end LengthAndLinear

section CohAux
variable {W : Coh}

lemma eta_src_arr (f : W.C.Arr) : (W.η.arr f).src = W.η.ob f.src := W.η.src_arr f
lemma eta_tgt_arr (f : W.C.Arr) : (W.η.arr f).tgt = W.η.ob f.tgt := W.η.tgt_arr f
lemma eta_arr_on {f : W.C.Arr} {X Y : W.C.Ob} (h : Arr.On f X Y) :
    Arr.On (W.η.arr f) (W.η.ob X) (W.η.ob Y) :=
  ⟨by rw [eta_src_arr, h.src], by rw [eta_tgt_arr, h.tgt]⟩

lemma eta_arr_id (X : W.C.Ob) : W.η.arr X.id = (W.η.ob X).id :=
  W.η.arr_id' X (W.over.total.all X)

lemma eta_arr_comp {g f : W.C.Arr} (h : f.tgt = g.src) :
    W.η.arr (Arr.comp g f) = Arr.comp (W.η.arr g) (W.η.arr f) :=
  W.η.arr_comp' g f h (W.over.total.all _) (W.over.total.all _) (W.over.total.all _)

lemma eta_arr_add {f g : W.C.Arr} (h : f.Par g) :
    W.η.arr (f + g) = W.η.arr f + W.η.arr g :=
  W.η.arr_add' f g h (W.over.total.all _) (W.over.total.all _)

lemma eta_arr_zero (X Y : W.C.Ob) :
    W.η.arr (X.zero Y) = (W.η.ob X).zero (W.η.ob Y) := by
  have hz : X.zero Y + X.zero Y = X.zero Y := arr_ext rfl rfl fun x => by
    rw [sum_apply ⟨rfl, rfl⟩ x, apply_zero, add_zero]
  have h1 := eta_arr_add (W := W) (f := X.zero Y) (g := X.zero Y) ⟨rfl, rfl⟩
  rw [hz] at h1
  apply arr_ext (eta_src_arr _) (eta_tgt_arr _)
  intro x
  have h2 := arr_congr_apply h1 x
  rw [sum_apply ⟨rfl, rfl⟩ x] at h2
  exact left_eq_add.mp h2

lemma eta_arr_neg (f : W.C.Arr) : W.η.arr (-f) = -(W.η.arr f) := by
  have hpar : (-f).Par f := ⟨rfl, rfl⟩
  have h0 : f + (-f) = f.src.zero f.tgt := arr_ext rfl rfl fun x => by
    rw [sum_apply hpar x, neg_apply, add_neg_cancel, apply_zero]
  have hsum := eta_arr_add (W := W) (f := f) (g := -f) ⟨rfl, rfl⟩
  rw [h0, eta_arr_zero] at hsum
  apply arr_ext (by rw [eta_src_arr, src_neg, src_neg, eta_src_arr]) (by rw [eta_tgt_arr, tgt_neg, tgt_neg, eta_tgt_arr])
  intro x
  have h2 := arr_congr_apply hsum x
  have hp : (W.η.arr (-f)).Par (W.η.arr f) :=
    ⟨(eta_src_arr (-f)).trans (eta_src_arr f).symm, (eta_tgt_arr (-f)).trans (eta_tgt_arr f).symm⟩
  rw [sum_apply hp x, apply_zero] at h2
  rw [neg_apply]
  exact eq_neg_of_add_eq_zero_right h2.symm

lemma eta_cut_ker (f : W.C.Arr) : W.η.cut f.ker = (W.η.arr f).ker := by
  change W.over.pp.cut (f.comap ⊥) = (W.η.arr f).comap ⊥
  have h1 := W.over.pp.comap f ⊥ (W.over.total.all _) (W.over.total.all _) bot_le
  have h2 := W.over.pp.bot
  exact h1.trans (congrArg (W.η.arr f).comap h2)

lemma eta_cut_im (f : W.C.Arr) : W.η.cut f.im = (W.η.arr f).im := by
  change W.over.pp.cut (f.map f.src.full) = (W.η.arr f).map (W.η.arr f).src.full
  have h1 := W.over.pp.map f f.src.full (W.over.total.all _) (W.over.total.all _) le_rfl
  have h2 := W.over.pp.full f.src (W.over.total.all _)
  rw [eta_src_arr]
  exact h1.trans (congrArg (W.η.arr f).map h2)

lemma eta_cut_inf {X : W.C.Ob} {U V : W.C.Cut} (hU : U ≤ X.full) (hV : V ≤ X.full) :
    W.η.cut (U ⊓ V) = W.η.cut U ⊓ W.η.cut V :=
  W.over.pp.inf U V (W.over.total.all X) hU hV

lemma integral_mk {A B : W.C.Ob} {f : W.C.Arr} {g : W.G.Arr}
    (hA : W.Bundle A) (hB : W.Bundle B) (hf : Arr.On f A B) (e : W.η.arr f = g) :
    W.Integral A B g :=
  ⟨hA, hB, e ▸ eta_arr_on hf, f, hf, e⟩

lemma integral_eta_lift {A B : W.C.Ob} {g : W.G.Arr} (h : W.Integral A B g) :
    W.η.arr (W.lift A B g) = g := by
  rw [Coh.lift, dite_eq_left h]
  exact h.lift.choose_spec.2

lemma integral_lift_on (A B : W.C.Ob) (g : W.G.Arr) : Arr.On (W.lift A B g) A B := by
  unfold Coh.lift
  split
  · rename_i h; exact h.lift.choose_spec.1
  · exact ⟨rfl, rfl⟩

lemma integral_comp {A B C : W.C.Ob} {g f : W.G.Arr}
    (hg : W.Integral B C g) (hf : W.Integral A B f) :
    W.Integral A C (Arr.comp g f) := by
  have hl := integral_lift_on B C g
  have hr := integral_lift_on A B f
  refine integral_mk hf.left hg.right (f := Arr.comp (W.lift B C g) (W.lift A B f))
    ⟨hr.src, hl.tgt⟩ ?_
  rw [eta_arr_comp (hr.tgt.trans hl.src.symm), integral_eta_lift hg, integral_eta_lift hf]

lemma integral_add {A B : W.C.Ob} {f g : W.G.Arr}
    (hf : W.Integral A B f) (hg : W.Integral A B g) :
    W.Integral A B (f + g) := by
  have hl := integral_lift_on A B f
  have hr := integral_lift_on A B g
  refine integral_mk hf.left hf.right (f := W.lift A B f + W.lift A B g)
    ⟨hl.src, hl.tgt⟩ ?_
  rw [eta_arr_add ⟨hl.src.trans hr.src.symm, hl.tgt.trans hr.tgt.symm⟩,
      integral_eta_lift hf, integral_eta_lift hg]

lemma integral_smul [W.Linear ℂ] {A B : W.C.Ob} {f : W.G.Arr}
    (hf : W.Integral A B f) (a : ℂ) :
    W.Integral A B (a • f) := by
  have hl := integral_lift_on A B f
  refine integral_mk hf.left hf.right (f := a • W.lift A B f)
    ⟨hl.src, (tgt_smul a _).trans hl.tgt⟩ ?_
  change W.η.arr (Arr.comp ((W.lift A B f).tgt.sca a) (W.lift A B f)) = Arr.comp (f.tgt.sca a) f
  rw [hl.tgt, eta_arr_comp (hl.tgt.trans (sca_apply_src B a).symm),
      W.linearEta.sca B (W.over.total.all B) a, integral_eta_lift hf,
      show f.tgt = W.η.ob B from hf.on.tgt]

structure BundleIsom (W : Coh) (A B : W.C.Ob) (f : W.G.Arr) : Prop extends W.Integral A B f where
  iso_lift : (W.lift A B f).Iso

lemma integral_to_isom {A B : W.C.Ob} {f : W.G.Arr}
    (h : W.Integral A B f) (hf : f.Iso) (hd : W.d B ≤ W.d A) :
    BundleIsom W A B f := by
  let i := W.lift A B f
  have hi_on : Arr.On i A B := integral_lift_on A B f
  have hi_eta : W.η.arr i = f := integral_eta_lift h
  have hi_mono : i.Mono := by
    have hk_le : i.ker ≤ A.full := hi_on.src ▸ ker_le_full i
    have hcut : W.η.cut i.ker = ⊥ := by
      rw [eta_cut_ker, hi_eta, hf.1]
    exact (W.bundle_iff A).mp h.left hk_le hcut
  have hi_epi : i.Epi := by
    let p : W.C.Arr := B.proj i.im
    have hp_src : p.src = B := Coker.proj_src B _ _
    have hp_epi : p.Epi := Coker.proj_epi B _ _
    have hp_ker : p.ker = i.im := by
      rw [show p.ker = i.im ⊓ B.full from Coker.proj_ker B _ _]
      exact inf_eq_left.mpr (hi_on.tgt ▸ im_le_full i)
    let Q := p.tgt
    have hQ_r : W.r Q = 0 := by
      have hp_eta_ker : (W.η.arr p).ker = (W.η.arr p).src.full := by
        rw [← eta_cut_ker, hp_ker, eta_cut_im, hi_eta, hf.2, h.on.tgt, eta_src_arr, hp_src]
      have hp_eta_epi : (W.η.arr p).Epi := by
        rw [Arr.Epi, ← eta_cut_im, hp_epi, eta_tgt_arr]; exact W.over.pp.full Q (W.over.total.all Q)
      have hl := arr_len_add_ker (W.η.arr p)
      rw [hp_eta_ker, arr_len_eq_of_epi hp_eta_epi, eta_tgt_arr] at hl
      have hkr : len (W.η.arr p).src.full = (W.η.arr p).src.rk := rfl
      rw [hkr] at hl
      change (W.η.ob Q).rk = 0
      linarith
    have hcharge_i : W.charge i.im = W.d A := by
      have hc := W.charge.map i (le_refl i.src.full)
      rw [hi_mono, inf_bot_eq, W.charge.zero, add_zero, show i.map i.src.full = i.im from rfl, hi_on.src] at hc
      exact hc
    have hcharge_p : W.d Q + W.charge i.im = W.d B := by
      have hc := W.charge.map p (le_refl p.src.full)
      rw [show p.map p.src.full = p.im from rfl, hp_epi, inf_eq_right.mpr (ker_le_full p), hp_ker, hp_src] at hc
      exact hc
    have hQ_d : W.d Q ≤ 0 := by linarith
    have hQ_bot : Q.full = ⊥ := by
      by_contra hne
      exact not_lt.mpr hQ_d (W.tor_pos hQ_r hne)
    have hB_le : B.full ≤ i.im := by
      intro y hy
      have hyQ : p y ∈ Q.full := apply_mem p y
      rw [hQ_bot] at hyQ
      have hyp : y ∈ p.ker := mem_ker_iff.mpr ⟨hp_src.symm ▸ hy, hyQ⟩
      rwa [hp_ker] at hyp
    rw [Arr.Epi, hi_on.tgt]
    exact le_antisymm (hi_on.tgt ▸ im_le_full i) hB_le
  exact ⟨h, hi_mono, hi_epi⟩

lemma bundleIsom_iso {A B : W.C.Ob} {f : W.G.Arr} (h : BundleIsom W A B f) : f.Iso := by
  have hi_eta := integral_eta_lift h.toIntegral
  rw [← hi_eta]
  refine ⟨?_, ?_⟩
  · rw [Arr.Mono, ← eta_cut_ker, h.iso_lift.1]; exact W.over.pp.bot
  · rw [Arr.Epi, ← eta_cut_im, h.iso_lift.2, eta_tgt_arr]; exact W.over.pp.full _ (W.over.total.all _)

lemma bundleIsom_inv {A B : W.C.Ob} {f : W.G.Arr} (h : BundleIsom W A B f) :
    ∃ g : W.G.Arr, Arr.On g (W.η.ob B) (W.η.ob A) ∧ g.Iso ∧
      W.Integral B A g ∧
      Arr.comp g f = (W.η.ob A).id ∧ Arr.comp f g = (W.η.ob B).id := by
  let i := W.lift A B f
  have hi_on := integral_lift_on A B f
  have hi_eta := integral_eta_lift h.toIntegral
  obtain ⟨j, hj_on, hj_iso, hji, hij⟩ := arr_inv_exists h.iso_lift
  have hj_on' : Arr.On j B A := ⟨hj_on.src.trans hi_on.tgt, hj_on.tgt.trans hi_on.src⟩
  let g := W.η.arr j
  have hg_int : W.Integral B A g := integral_mk h.right h.left hj_on' rfl
  have hg_iso : g.Iso := by
    refine ⟨?_, ?_⟩
    · rw [Arr.Mono, ← eta_cut_ker, hj_iso.1]; exact W.over.pp.bot
    · rw [Arr.Epi, ← eta_cut_im, hj_iso.2, eta_tgt_arr]; exact W.over.pp.full _ (W.over.total.all _)
  have hgf : Arr.comp g f = (W.η.ob A).id := by
    rw [← hi_eta, ← eta_arr_comp hj_on.src.symm, hji, hi_on.src, eta_arr_id]
  have hfg : Arr.comp f g = (W.η.ob B).id := by
    rw [← hi_eta, ← eta_arr_comp hj_on.tgt, hij, hi_on.tgt, eta_arr_id]
  exact ⟨g, eta_arr_on hj_on', hg_iso, hg_int, hgf, hfg⟩

end CohAux

section BackAux
variable {C : Sheet} [BackAPI]

lemma back_src (f : C.Arr) : (arrBack f).src = obBack f.tgt :=
  ((BackAPI.laws C).arr_on f).src

lemma back_tgt (f : C.Arr) : (arrBack f).tgt = obBack f.src :=
  ((BackAPI.laws C).arr_on f).tgt

omit [BackAPI] in
lemma front_back (f : C.Arr) : arrFront (arrBack f) = f :=
  (backKit C).arr.symm_apply_apply f

lemma back_on_iff {f : C.Arr} {X Y : C.Ob} :
    Arr.On (arrBack f) (obBack Y) (obBack X) ↔ Arr.On f X Y := by
  constructor
  · intro h
    exact ⟨(backKit C).ob.injective ((back_tgt f).symm.trans h.tgt),
           (backKit C).ob.injective ((back_src f).symm.trans h.src)⟩
  · intro h
    exact ⟨by rw [back_src, h.tgt], by rw [back_tgt, h.src]⟩

lemma back_perp_im (f : C.Arr) : obPerp f.tgt f.im = (arrBack f).ker :=
  ((BackAPI.laws C).toLaws).perp_im f

lemma back_perp_map (f : C.Arr) (U : C.Cut) :
    obPerp f.tgt (f.map U) = (arrBack f).comap (obPerp f.src U) :=
  ((BackAPI.laws C).toLaws).perp_map f U

lemma back_perp_full (X : C.Ob) : obPerp X X.full = ⊥ :=
  ((BackAPI.laws C).toLaws).perp_full X

lemma back_le_perp_iff {X : C.Ob} {U : C.Cut} {V : (Back C).Cut}
    (hu : U ≤ X.full) (hv : V ≤ (obBack X).full) :
    V ≤ obPerp X U ↔ U ≤ obOrth X V :=
  ((BackAPI.laws C).toLaws).le_perp_iff hu hv

lemma back_perp_le_perp_iff {X : C.Ob} {U U' : C.Cut} (hu : U' ≤ X.full) :
    obPerp X U ≤ obPerp X U' ↔ U' ≤ U :=
  ((BackAPI.laws C).toLaws).perp_le_perp_iff hu

end BackAux

end Conjectures.Bsd.LowerMixFixP461RestorationFixed.SheetAux
