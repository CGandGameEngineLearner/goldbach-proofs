import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureLowerWaveEV1

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open Filter
open scoped Classical Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep TensorWalls qRat RatReal)
open Conjectures.Bsd.SeedC06 (Tower MarkMap Padded)
open Conjectures.Bsd.LowerWaveEV1

/-! ## 1. Sheet arrow inverses, biproducts, pullbacks, and maps -/

section SheetBasic

variable {C : Sheet} {X Y Z W : C.Ob} {f g h k : C.Arr} {U V : C.Cut}

lemma arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x ∈ f.src.full, f x = g x) : f = g :=
  Arr.On.ext ⟨rfl, rfl⟩ ⟨hs.symm, ht.symm⟩ h

lemma arr_id_comp (h : f.tgt = X) : X.id.comp f = f := by
  subst h
  refine arr_ext rfl rfl fun x _ => C.pr_self f.tgt (C.tgt_rule f.good x)

lemma arr_zero_comp (f : C.Arr) (X Y : C.Ob) :
    (X.zero Y).comp f = f.src.zero Y := by
  refine arr_ext rfl rfl fun x _ => ?_
  change (X.zero Y) (f x) = (f.src.zero Y) x
  simp [Ob.zero_apply]

lemma arr_neg_comp (f g : C.Arr) : (-f).comp g = -(f.comp g) :=
  arr_ext rfl rfl fun _ _ => rfl

lemma arr_im_neg (f : C.Arr) : (-f).im = f.im := by
  apply le_antisymm
  · refine Arr.map_le_iff.mpr fun x _ => f.im.sg.neg_mem (f.apply_mem_im x)
  · refine Arr.map_le_iff.mpr fun x _ => ?_
    have hmem : -((-f) x) ∈ (-f).im := (-f).im.sg.neg_mem ((-f).apply_mem_im x)
    have hneg : -((-f) x) = f x := neg_neg (f x)
    rwa [hneg] at hmem

lemma arr_eq_zero_iff_im {f : C.Arr} (hf : f.On X Y) :
    f = X.zero Y ↔ f.im = ⊥ := by
  constructor
  · rintro rfl
    exact Ob.im_zero X Y
  · intro him
    refine Arr.On.ext hf ⟨rfl, rfl⟩ fun x _ => ?_
    have hm : f x ∈ f.im := f.apply_mem_im x
    rw [him] at hm
    rw [Cut.mem_bot.mp hm, Ob.zero_apply]

lemma arr_ker_le_comap (f : C.Arr) (U : C.Cut) : f.ker ≤ f.comap U :=
  f.comap_mono bot_le

lemma arr_map_eq_bot_iff {f : C.Arr} {U : C.Cut} (hu : U ≤ f.src.full) :
    f.map U = ⊥ ↔ U ≤ f.ker := by
  rw [eq_bot_iff, Arr.map_le_iff_le_comap hu]
  rfl

lemma fst_inl_apply (X Y : C.Ob) (x : C.El) : C.fst X Y (C.inl X Y x) = C.pr X x := by
  simpa using C.fst_pair X Y x 0

lemma fst_inr_apply (X Y : C.Ob) (y : C.El) : C.fst X Y (C.inr X Y y) = 0 := by
  simpa using C.fst_pair X Y 0 y

lemma snd_inl_apply (X Y : C.Ob) (x : C.El) : C.snd X Y (C.inl X Y x) = 0 := by
  simpa using C.snd_pair X Y x 0

lemma snd_inr_apply (X Y : C.Ob) (y : C.El) : C.snd X Y (C.inr X Y y) = C.pr Y y := by
  simpa using C.snd_pair X Y 0 y

lemma arr_copair_apply {f g : C.Arr} (ht : f.tgt = g.tgt) (z : C.El) :
    (f.copair g) z = f (C.fst f.src g.src z) + g (C.snd f.src g.src z) := by
  unfold Arr.copair
  have hpar : (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src)) := ⟨rfl, ht⟩
  exact Arr.add_apply hpar z

lemma arr_pair_apply {f g : C.Arr} (hs : f.src = g.src) (x : C.El) :
    (f.pair g) x = C.inl f.tgt g.tgt (f x) + C.inr f.tgt g.tgt (g x) := by
  unfold Arr.pair
  have hpar : ((f.tgt.inl g.tgt).comp f).Par ((f.tgt.inr g.tgt).comp g) := ⟨hs, rfl⟩
  exact Arr.add_apply hpar x

lemma arr_im_copair {f g : C.Arr} (ht : f.tgt = g.tgt) :
    (f.copair g).im = f.im ⊔ g.im := by
  apply le_antisymm
  · refine Arr.map_le_iff.mpr fun z _ => ?_
    rw [arr_copair_apply ht z]
    exact Cut.add_mem_sup (f.apply_mem_im _) (g.apply_mem_im _)
  · refine sup_le ?_ ?_
    · refine Arr.map_le_iff.mpr fun x _ => ?_
      have heq : (f.copair g) ((f.src.inl g.src) x) = f x := by
        rw [arr_copair_apply ht]
        change f (C.fst f.src g.src (C.inl f.src g.src x)) +
          g (C.snd f.src g.src (C.inl f.src g.src x)) = f x
        rw [fst_inl_apply, snd_inl_apply, map_zero, add_zero, C.src_rule f.good x]
      rw [← heq]
      exact (f.copair g).apply_mem_im _
    · refine Arr.map_le_iff.mpr fun y _ => ?_
      have heq : (f.copair g) ((f.src.inr g.src) y) = g y := by
        rw [arr_copair_apply ht]
        change f (C.fst f.src g.src (C.inr f.src g.src y)) +
          g (C.snd f.src g.src (C.inr f.src g.src y)) = g y
        rw [fst_inr_apply, snd_inr_apply, map_zero, zero_add, C.src_rule g.good y]
      rw [← heq]
      exact (f.copair g).apply_mem_im _

lemma arr_copair_inl {f g : C.Arr} (ht : f.tgt = g.tgt) :
    (f.copair g).comp (f.src.inl g.src) = f := by
  refine arr_ext rfl rfl fun x _ => ?_
  change (f.copair g) (C.inl f.src g.src x) = f x
  rw [arr_copair_apply ht, fst_inl_apply, snd_inl_apply, map_zero, add_zero, C.src_rule f.good x]

lemma arr_copair_inr {f g : C.Arr} (ht : f.tgt = g.tgt) :
    (f.copair g).comp (f.src.inr g.src) = g := by
  refine arr_ext rfl ht fun y _ => ?_
  change (f.copair g) (C.inr f.src g.src y) = g y
  rw [arr_copair_apply ht, fst_inr_apply, snd_inr_apply, map_zero, zero_add, C.src_rule g.good y]

lemma arr_copair_plus {f₁ f₂ g₁ g₂ : C.Arr}
    (ht : f₁.tgt = f₂.tgt) (hm1 : g₁.tgt = f₁.src) (hm2 : g₂.tgt = f₂.src) :
    (f₁.copair f₂).comp (g₁.plus g₂) = (f₁.comp g₁).copair (f₂.comp g₂) := by
  refine arr_ext rfl rfl fun z _ => ?_
  change (f₁.copair f₂) ((g₁.plus g₂) z) = ((f₁.comp g₁).copair (f₂.comp g₂)) z
  rw [arr_copair_apply ht, arr_copair_apply (by rw [Arr.tgt_comp, Arr.tgt_comp]; exact ht)]
  change f₁ ((f₁.src.fst f₂.src) ((g₁.plus g₂) z)) +
    f₂ ((f₁.src.snd f₂.src) ((g₁.plus g₂) z)) =
    f₁ (g₁ (C.fst g₁.src g₂.src z)) + f₂ (g₂ (C.snd g₁.src g₂.src z))
  rw [Arr.fst_plus_apply hm1 hm2 z, Arr.snd_plus_apply hm1 hm2 z]
  rfl

lemma arr_comp_copair {h f g : C.Arr} (ht : f.tgt = g.tgt) :
    h.comp (f.copair g) = (h.comp f).copair (h.comp g) := by
  refine arr_ext rfl rfl fun z _ => ?_
  change h ((f.copair g) z) = ((h.comp f).copair (h.comp g)) z
  rw [arr_copair_apply ht, arr_copair_apply (by rw [Arr.tgt_comp, Arr.tgt_comp]), map_add]
  rfl

lemma arr_mono_plus {f g : C.Arr} (hf : f.Mono) (hg : g.Mono) : (f.plus g).Mono := by
  change (f.plus g).ker = ⊥
  rw [Arr.ker_plus, hf, hg]
  apply le_antisymm _ bot_le
  intro z hz
  rw [Ob.mem_box] at hz
  obtain ⟨hzf, h1, h2⟩ := hz
  have h1' : C.fst f.src g.src z = 0 := Cut.mem_bot.mp h1
  have h2' : C.snd f.src g.src z = 0 := Cut.mem_bot.mp h2
  have hp := C.pair_fst_snd f.src g.src z
  rw [h1', h2', map_zero, map_zero, add_zero] at hp
  have hpr : C.pr (C.plus f.src g.src) z = z := C.pr_self _ hzf
  rw [hpr] at hp
  exact Cut.mem_bot.mpr hp.symm

lemma arr_on_pair {f g : C.Arr} (hf : f.On X Y) (hg : g.On X Z) :
    (f.pair g).On X (Y.plus Z) :=
  ⟨hf.src, by change f.tgt.plus g.tgt = Y.plus Z; rw [hf.tgt, hg.tgt]⟩

lemma arr_on_copair {f g : C.Arr} (hf : f.On X Z) (hg : g.On Y Z) :
    (f.copair g).On (X.plus Y) Z :=
  ⟨by change f.src.plus g.src = X.plus Y; rw [hf.src, hg.src], hf.tgt⟩

lemma arr_on_plus {f g : C.Arr} (hf : f.On X Y) (hg : g.On Z W) :
    (f.plus g).On (X.plus Z) (Y.plus W) :=
  ⟨by change f.src.plus g.src = X.plus Z; rw [hf.src, hg.src],
   by change f.tgt.plus g.tgt = Y.plus W; rw [hf.tgt, hg.tgt]⟩

lemma arr_on_neg {f : C.Arr} (hf : f.On X Y) : (-f).On X Y :=
  ⟨hf.src, hf.tgt⟩

lemma mono_inl (X Y : C.Ob) : (X.inl Y).Mono := by
  rw [Arr.mono_iff]
  intro x hx h0
  have := congrArg (X.fst Y) h0
  rw [map_zero] at this
  have hfi : (X.fst Y) ((X.inl Y) x) = C.pr X x := fst_inl_apply X Y x
  rw [hfi, C.pr_self X hx] at this
  exact this

lemma mono_inr (X Y : C.Ob) : (X.inr Y).Mono := by
  rw [Arr.mono_iff]
  intro y hy h0
  have := congrArg (X.snd Y) h0
  rw [map_zero] at this
  have hsi : (X.snd Y) ((X.inr Y) y) = C.pr Y y := snd_inr_apply X Y y
  rw [hsi, C.pr_self Y hy] at this
  exact this

/-! ### Classical inverse of an isomorphism -/

def arrInv (f : C.Arr) : C.Arr :=
  if h : f.Iso then
    let runFn : C.El → C.El := fun y =>
      (h.2.surj (C.pr_mem f.tgt y)).choose
    have hrun_mem : ∀ y, runFn y ∈ f.src.full := fun y =>
      (h.2.surj (C.pr_mem f.tgt y)).choose_spec.1
    have hrun_eq : ∀ y, f (runFn y) = C.pr f.tgt y := fun y =>
      (h.2.surj (C.pr_mem f.tgt y)).choose_spec.2
    let runHom : C.El →+ C.El :=
      { toFun := runFn
        map_zero' := by
          apply h.1.inj (hrun_mem 0) f.src.full.sg.zero_mem
          rw [hrun_eq, map_zero, map_zero]
        map_add' := fun y₁ y₂ => by
          apply h.1.inj (hrun_mem (y₁ + y₂)) (f.src.full.sg.add_mem (hrun_mem y₁) (hrun_mem y₂))
          rw [map_add, hrun_eq, hrun_eq, hrun_eq, map_add] }
    have hrun_mem' : ∀ y, runHom y ∈ f.src.full := hrun_mem
    have hrun_eq' : ∀ y, f (runHom y) = C.pr f.tgt y := hrun_eq
    have hsrc : ∀ y, runHom (C.pr f.tgt y) = runHom y := fun y => by
      apply h.1.inj (hrun_mem (C.pr f.tgt y)) (hrun_mem y)
      rw [hrun_eq, hrun_eq, C.pr_self f.tgt (C.pr_mem f.tgt y)]
    have hgood : runHom ∈ C.arrows f.tgt f.src := by
      apply C.graph_rule f.tgt f.src runHom hsrc hrun_mem
      let sw : C.Arr := (f.src.snd f.tgt).pair (f.src.fst f.tgt)
      have hsw_adm : C.adm (f.graph.sg.map sw.run) := C.adm_map sw.good f.graph.adm
      have hgr_eq : (C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp runHom) =
          f.graph.sg.map sw.run := by
        ext z
        simp only [AddSubgroup.mem_map, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨(f.src.id.pair f) (runHom y), ⟨runHom y, hrun_mem y, rfl⟩, ?_⟩
          dsimp only [sw]
          rw [arr_pair_apply (f := f.src.snd f.tgt) (g := f.src.fst f.tgt) rfl,
            arr_pair_apply (f := f.src.id) (g := f) rfl]
          change C.inl f.tgt f.src (C.snd f.src f.tgt (C.inl f.src f.tgt (C.pr f.src (runHom y)) +
              C.inr f.src f.tgt (f (runHom y)))) +
              C.inr f.tgt f.src (C.fst f.src f.tgt (C.inl f.src f.tgt (C.pr f.src (runHom y)) +
              C.inr f.src f.tgt (f (runHom y)))) =
              C.inl f.tgt f.src y + C.inr f.tgt f.src (runHom y)
          rw [C.snd_pair, C.fst_pair, hrun_eq' y, C.pr_self f.tgt hy,
            C.pr_self f.tgt hy, C.pr_self f.src (hrun_mem' y), C.pr_self f.src (hrun_mem' y)]
        · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨f x, C.tgt_rule f.good x, ?_⟩
          have hrfx : runHom (f x) = x := by
            apply h.1.inj (hrun_mem (f x)) hx
            rw [hrun_eq (f x), C.pr_self f.tgt (C.tgt_rule f.good x)]
          dsimp only [sw]
          rw [arr_pair_apply (f := f.src.snd f.tgt) (g := f.src.fst f.tgt) rfl,
            arr_pair_apply (f := f.src.id) (g := f) rfl]
          change C.inl f.tgt f.src (f x) + C.inr f.tgt f.src (runHom (f x)) =
            C.inl f.tgt f.src (C.snd f.src f.tgt (C.inl f.src f.tgt (C.pr f.src x) +
              C.inr f.src f.tgt (f x))) +
            C.inr f.tgt f.src (C.fst f.src f.tgt (C.inl f.src f.tgt (C.pr f.src x) +
              C.inr f.src f.tgt (f x)))
          rw [hrfx, C.snd_pair, C.fst_pair, C.pr_self f.tgt (C.tgt_rule f.good x),
            C.pr_self f.src hx, C.pr_self f.src hx]
      rw [hgr_eq]
      exact hsw_adm
    { src := f.tgt, tgt := f.src, run := runHom, good := hgood }
  else
    f.tgt.zero f.src

lemma arrInv_src (f : C.Arr) : (arrInv f).src = f.tgt := by
  unfold arrInv; split_ifs <;> rfl

lemma arrInv_tgt (f : C.Arr) : (arrInv f).tgt = f.src := by
  unfold arrInv; split_ifs <;> rfl

lemma arrInv_on {f : C.Arr} (hf : f.On X Y) : (arrInv f).On Y X :=
  ⟨(arrInv_src f).trans hf.tgt, (arrInv_tgt f).trans hf.src⟩

lemma iso_comp_inv {f : C.Arr} (hf : f.Iso) : f.comp (arrInv f) = f.tgt.id := by
  refine arr_ext (arrInv_src f) rfl fun y _ => ?_
  change f ((arrInv f) y) = C.pr f.tgt y
  unfold arrInv
  rw [dite_eq_left hf]
  exact (hf.2.surj (C.pr_mem f.tgt y)).choose_spec.2

lemma iso_inv_comp {f : C.Arr} (hf : f.Iso) : (arrInv f).comp f = f.src.id := by
  refine arr_ext rfl (arrInv_tgt f) fun x hx => ?_
  have hmem : (arrInv f) (f x) ∈ f.src.full := by
    have := C.tgt_rule (arrInv f).good (f x)
    rwa [arrInv_tgt] at this
  have hpr : C.pr f.src x ∈ f.src.full := by
    rw [C.pr_self f.src hx]; exact hx
  apply hf.1.inj hmem hpr
  have h1 : f ((arrInv f) (f x)) = (f.comp (arrInv f)) (f x) := rfl
  rw [h1, iso_comp_inv hf, C.pr_self f.src hx]
  exact C.pr_self f.tgt (C.tgt_rule f.good x)

lemma iso_inv {f : C.Arr} (hf : f.Iso) : (arrInv f).Iso :=
  ⟨Arr.mono_of_left_inv (by rw [arrInv_src]; exact iso_comp_inv hf),
   Arr.epi_of_right_inv (by rw [arrInv_tgt]; exact iso_inv_comp hf)⟩

/-! ### Ranked length criteria -/

section Ranked

variable [C.Length] [C.Ranked]

lemma ranked_eq_of_le {U V : C.Cut} (hUV : U ≤ V) (hlen : len V ≤ len U) : U = V := by
  by_contra hne
  exact (Ranked.strict (lt_of_le_of_ne hUV hne)).not_ge hlen

lemma mono_of_rk_le {f : C.Arr} (h : f.src.rk ≤ len f) : f.Mono := by
  apply Cut.len_eq_zero.mp
  have hk := Arr.len_add_ker f
  have hnn : 0 ≤ len f.ker := Cut.len_nonneg _
  linarith

lemma epi_of_rk_le {f : C.Arr} (h : f.tgt.rk ≤ len f) : f.Epi :=
  ranked_eq_of_le f.im_le_full h

lemma mono_iso_of_le {f : C.Arr} (m : f.Mono) (h : f.tgt.rk ≤ f.src.rk) : f.Iso :=
  ⟨m, epi_of_rk_le (h.trans m.len_eq.ge)⟩

lemma epi_iso_of_le {f : C.Arr} (e : f.Epi) (h : f.src.rk ≤ f.tgt.rk) : f.Iso :=
  ⟨mono_of_rk_le (h.trans e.len_eq.ge), e⟩

end Ranked

/-! ### Pullback squares -/

structure IsPullback (f g h k : C.Arr) : Prop where
  src_eq : f.src = g.src
  tgt_f : f.tgt = h.src
  tgt_g : g.tgt = k.src
  tgt_eq : h.tgt = k.tgt
  mono : (f.pair g).Mono
  exact : Exact (f.pair g) ((-h).copair k)

lemma isPullback_im_pair_le {f g h k : C.Arr}
    (hs : f.src = g.src) (hf : f.tgt = h.src) (hg : g.tgt = k.src) (ht : h.tgt = k.tgt)
    (comm : h.comp f = k.comp g) :
    (f.pair g).im ≤ ((-h).copair k).ker := by
  refine Arr.map_le_iff.mpr fun x _ => ?_
  change (f.pair g) x ∈ ((-h).copair k).comap ⊥
  rw [Arr.mem_comap]
  have h1 : (f.pair g) x ∈ (h.src.plus k.src).full := by
    rw [← hf, ← hg]
    exact C.tgt_rule (f.pair g).good x
  refine ⟨h1, Cut.mem_bot.mpr ?_⟩
  rw [arr_copair_apply (f := -h) (g := k) ht]
  have hfst : C.fst h.src k.src ((f.pair g) x) = f x := by
    rw [← hf, ← hg, arr_pair_apply hs]
    rw [C.fst_pair, C.pr_self f.tgt (C.tgt_rule f.good x)]
  have hsnd : C.snd h.src k.src ((f.pair g) x) = g x := by
    rw [← hf, ← hg, arr_pair_apply hs]
    rw [C.snd_pair, C.pr_self g.tgt (C.tgt_rule g.good x)]
  have hcm : h (f x) = k (g x) := congrArg (fun a : C.Arr => a x) comm
  change (-h) (C.fst h.src k.src ((f.pair g) x)) + k (C.snd h.src k.src ((f.pair g) x)) = 0
  rw [hfst, hsnd]
  change -(h (f x)) + k (g x) = 0
  rw [hcm, neg_add_cancel]

lemma IsPullback.comap_im {f g h k : C.Arr} (pb : IsPullback f g h k) :
    k.comap h.im = g.im := by
  apply le_antisymm
  · intro y hy
    rw [Arr.mem_comap] at hy
    obtain ⟨hyk, x, _, hxy⟩ := hy
    let z : C.El := C.inl h.src k.src x + C.inr h.src k.src y
    have hzk : z ∈ ((-h).copair k).ker := by
      change z ∈ ((-h).copair k).comap ⊥
      rw [Arr.mem_comap]
      refine ⟨?_, Cut.mem_bot.mpr ?_⟩
      · exact (h.src.plus k.src).full.sg.add_mem
          (C.tgt_rule (C.inl_rule h.src k.src) x) (C.tgt_rule (C.inr_rule h.src k.src) y)
      · rw [arr_copair_apply (f := -h) (g := k) pb.tgt_eq]
        have hfst : C.fst h.src k.src z = C.pr h.src x := C.fst_pair h.src k.src x y
        have hsnd : C.snd h.src k.src z = C.pr k.src y := C.snd_pair h.src k.src x y
        change (-h) (C.fst h.src k.src z) + k (C.snd h.src k.src z) = 0
        rw [hfst, hsnd]
        change (-h) (C.pr (-h).src x) + k (C.pr k.src y) = 0
        rw [C.src_rule (-h).good x, C.pr_self k.src hyk]
        change -(h x) + k y = 0
        rw [hxy, neg_add_cancel]
    rw [← pb.exact.eq] at hzk
    obtain ⟨w, _, hw⟩ := hzk
    refine ⟨C.pr g.src w, C.pr_mem g.src w, ?_⟩
    have hsnd := congrArg (C.snd h.src k.src) hw
    rw [show C.snd h.src k.src z = C.pr k.src y from C.snd_pair h.src k.src x y,
      C.pr_self k.src hyk] at hsnd
    have hgw : C.snd h.src k.src ((f.pair g) w) = g w := by
      rw [← pb.tgt_f, ← pb.tgt_g, arr_pair_apply pb.src_eq]
      rw [C.snd_pair, C.pr_self g.tgt (C.tgt_rule g.good w)]
    rw [hgw] at hsnd
    rw [C.src_rule g.good w]
    exact hsnd
  · refine Arr.map_le_iff.mpr fun w _ => ?_
    rw [Arr.mem_comap]
    refine ⟨by rw [← pb.tgt_g]; exact C.tgt_rule g.good w, ?_⟩
    have hmem : (f.pair g) w ∈ ((-h).copair k).ker := by
      rw [← pb.exact.eq]
      exact (f.pair g).apply_mem_im w
    change (f.pair g) w ∈ ((-h).copair k).comap ⊥ at hmem
    rw [Arr.mem_comap] at hmem
    have h0 := Cut.mem_bot.mp hmem.2
    rw [arr_copair_apply (f := -h) (g := k) pb.tgt_eq] at h0
    have hfst : C.fst h.src k.src ((f.pair g) w) = f w := by
      rw [← pb.tgt_f, ← pb.tgt_g, arr_pair_apply pb.src_eq]
      rw [C.fst_pair, C.pr_self f.tgt (C.tgt_rule f.good w)]
    have hsnd : C.snd h.src k.src ((f.pair g) w) = g w := by
      rw [← pb.tgt_f, ← pb.tgt_g, arr_pair_apply pb.src_eq]
      rw [C.snd_pair, C.pr_self g.tgt (C.tgt_rule g.good w)]
    change (-h) (C.fst h.src k.src ((f.pair g) w)) + k (C.snd h.src k.src ((f.pair g) w)) = 0 at h0
    rw [hfst, hsnd] at h0
    have heq : h (f w) = k (g w) := by
      change -(h (f w)) + k (g w) = 0 at h0
      exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h0)).symm
    rw [← heq]
    exact h.apply_mem_im (f w)

/-! ### Sheet.Map convenience lemmas -/

def idMap (C : Sheet) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

instance (C : Sheet) : (idMap C).Total := ⟨fun _ => trivial⟩

instance (C : Sheet) : (idMap C).PP where
  cut U := U
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ _ _ _ _ := rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl

section MapTotal

variable {D : Sheet} (F : C.Map D)

lemma map_arr_on {f : C.Arr} (hf : f.On X Y) : (F.arr f).On (F.ob X) (F.ob Y) :=
  ⟨(F.src_arr f).trans (congrArg F.ob hf.src), (F.tgt_arr f).trans (congrArg F.ob hf.tgt)⟩

variable [F.Total]

lemma map_arr_idT (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id' X (Map.Total.all X)

lemma map_arr_addT {f g : C.Arr} (p : f.Par g) : F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add' f g p (Map.Total.all _) (Map.Total.all _)

lemma map_arr_compT {g f : C.Arr} (mid : f.tgt = g.src) :
    F.arr (g.comp f) = (F.arr g).comp (F.arr f) :=
  F.arr_comp' g f mid (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)

lemma map_arr_zeroT (X Y : C.Ob) : F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  have hz : X.zero Y + X.zero Y = X.zero Y := Arr.add_zero_arr _ _ _
  have hpar : (X.zero Y).Par (X.zero Y) := ⟨rfl, rfl⟩
  have h1 : F.arr (X.zero Y) + F.arr (X.zero Y) = F.arr (X.zero Y) := by
    rw [← map_arr_addT F hpar, hz]
  refine arr_ext (F.src_arr _) (F.tgt_arr _) fun x _ => ?_
  have h2 := congrArg (fun a : D.Arr => a x) h1
  rw [Arr.add_apply ⟨rfl, rfl⟩] at h2
  have h3 : (F.arr (X.zero Y)) x = 0 := by
    exact add_left_cancel (a := (F.arr (X.zero Y)) x) (b := (F.arr (X.zero Y)) x) (c := 0)
      (by rw [add_zero]; exact h2)
  rw [h3, Ob.zero_apply]

lemma map_arr_comp_of_injective (hi : Function.Injective F.ob) (g f : C.Arr) :
    F.arr (g.comp f) = (F.arr g).comp (F.arr f) := by
  by_cases he : g.src = f.tgt
  · exact map_arr_compT F he.symm
  · have he' : (F.arr g).src ≠ (F.arr f).tgt := by
      rw [F.src_arr, F.tgt_arr]
      exact fun e => he (hi e)
    rw [Arr.comp_of_ne he, Arr.comp_of_ne he', map_arr_zeroT, F.src_arr, F.tgt_arr]

lemma map_iso_arrT {f : C.Arr} (hf : f.Iso) : (F.arr f).Iso := by
  have hL : (F.arr (arrInv f)).comp (F.arr f) = (F.arr f).src.id := by
    rw [F.src_arr, ← map_arr_idT F, ← iso_inv_comp hf]
    exact (map_arr_compT F (arrInv_src f).symm).symm
  have hR : (F.arr f).comp (F.arr (arrInv f)) = (F.arr f).tgt.id := by
    rw [F.tgt_arr, ← map_arr_idT F, ← iso_comp_inv hf]
    exact (map_arr_compT F (arrInv_tgt f)).symm
  exact ⟨Arr.mono_of_left_inv hL, Arr.epi_of_right_inv hR⟩

lemma map_mono_arrT [F.PP] {f : C.Arr} (hf : f.Mono) : (F.arr f).Mono := by
  change (F.arr f).comap ⊥ = ⊥
  rw [← Map.PP.bot (F := F),
    ← Map.PP.comap (F := F) f ⊥ (Map.Total.all _) (Map.Total.all _) bot_le]
  exact congrArg (Map.PP.cut (F := F)) hf

lemma map_epi_arrT [F.PP] {f : C.Arr} (hf : f.Epi) : (F.arr f).Epi := by
  change (F.arr f).map (F.arr f).src.full = (F.arr f).tgt.full
  rw [F.src_arr, F.tgt_arr, ← Map.PP.full (F := F) f.src (Map.Total.all _),
    ← Map.PP.full (F := F) f.tgt (Map.Total.all _),
    ← Map.PP.map (F := F) f f.src.full (Map.Total.all _) (Map.Total.all _) le_rfl]
  exact congrArg (Map.PP.cut (F := F)) hf

end MapTotal

/-! ### Tensor functors and Compatible-free unit-sum scaling -/

section TensorHelpers

variable [C.Tensor]

lemma arr_id_mul_comp (R : C.Ob) {f g : C.Arr} (mid : g.tgt = f.src) :
    (R.id * f).comp (R.id * g) = R.id * (f.comp g) := by
  rw [← Tensor.comp_mul_comp (f := R.id) (g := R.id) (h := f) (k := g) rfl mid]
  have hid : R.id.comp R.id = R.id := arr_id_comp rfl
  rw [hid]

lemma arr_comp_mul_id (R : C.Ob) {f g : C.Arr} (mid : g.tgt = f.src) :
    (f * R.id).comp (g * R.id) = (f.comp g) * R.id := by
  rw [← Tensor.comp_mul_comp (f := f) (g := g) (h := R.id) (k := R.id) mid rfl]
  have hid : R.id.comp R.id = R.id := arr_id_comp rfl
  rw [hid]

lemma arr_mul_add {h f g : C.Arr} (p : f.Par g) :
    h * (f + g) = h * f + h * g := by
  have hnat := Tensor.braid_nat h (f + g)
  have h1 := congrArg (fun a : C.Arr => (Tensor.braid (f + g).tgt h.tgt).comp a) hnat
  have hsrc : (f + g).src = f.src := rfl
  have htgt : (f + g).tgt = f.tgt := rfl
  have hpar2 : (f * h).Par (g * h) :=
    ⟨by rw [Tensor.src_mul, Tensor.src_mul, p.src], by rw [Tensor.tgt_mul, Tensor.tgt_mul, p.tgt]⟩
  have hpar3 : ((f * h).comp (Tensor.braid h.src f.src)).Par
      ((g * h).comp (Tensor.braid h.src f.src)) :=
    ⟨rfl, by rw [Arr.tgt_comp, Arr.tgt_comp, Tensor.tgt_mul, Tensor.tgt_mul, p.tgt]⟩
  have hL : (Tensor.braid f.tgt h.tgt).comp ((Tensor.braid h.tgt f.tgt).comp (h * (f + g))) =
      h * (f + g) := by
    rw [← Arr.comp_assoc, Tensor.braid_braid, arr_id_comp (by rw [Tensor.tgt_mul]; rfl)]
  have hR1 : (Tensor.braid f.tgt h.tgt).comp ((f * h + g * h).comp (Tensor.braid h.src f.src)) =
      (Tensor.braid f.tgt h.tgt).comp ((f * h).comp (Tensor.braid h.src f.src)) +
      (Tensor.braid f.tgt h.tgt).comp ((g * h).comp (Tensor.braid h.src f.src)) := by
    rw [Arr.add_comp hpar2, Arr.comp_add _ hpar3]
  have hR2 : (Tensor.braid f.tgt h.tgt).comp ((f * h).comp (Tensor.braid h.src f.src)) = h * f := by
    rw [← Tensor.braid_nat h f, ← Arr.comp_assoc, Tensor.braid_braid,
      arr_id_comp (by rw [Tensor.tgt_mul])]
  have hR3 : (Tensor.braid f.tgt h.tgt).comp ((g * h).comp (Tensor.braid h.src f.src)) = h * g := by
    rw [p.tgt, p.src, ← Tensor.braid_nat h g, ← Arr.comp_assoc, Tensor.braid_braid,
      arr_id_comp (by rw [Tensor.tgt_mul])]
  rw [htgt, hsrc] at h1
  rw [← hL, h1, Tensor.add_mul p h, hR1, hR2, hR3]

def tensorLeft (R : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := R * X
  arr f := R.id * f
  src_arr f := by rw [Tensor.src_mul]; rfl
  tgt_arr f := by rw [Tensor.tgt_mul]; rfl
  arr_id' X _ := (Tensor.id_mul R X).symm
  arr_add' _ _ p _ _ := arr_mul_add p
  arr_comp' _ _ mid _ _ _ := (arr_id_mul_comp R mid).symm

instance (R : C.Ob) : (tensorLeft R).Total := ⟨fun _ => trivial⟩

def tensorRight (R : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X * R
  arr f := f * R.id
  src_arr f := by rw [Tensor.src_mul]; rfl
  tgt_arr f := by rw [Tensor.tgt_mul]; rfl
  arr_id' X _ := (Tensor.id_mul X R).symm
  arr_add' _ _ p _ _ := Tensor.add_mul p R.id
  arr_comp' _ _ mid _ _ _ := (arr_comp_mul_id R mid).symm

instance (R : C.Ob) : (tensorRight R).Total := ⟨fun _ => trivial⟩

/-- Positive-integer direct sum of tensor units: `unitSumPos C n` is the `(n + 1)`-fold sum of `1`. -/
def unitSumPos (C : Sheet) [C.Tensor] : ℕ → C.Ob
  | 0 => (1 : C.Ob)
  | n + 1 => (unitSumPos C n).plus (1 : C.Ob)

lemma unitSumPos_rk [C.Length] (n : ℕ) :
    (unitSumPos C n).rk = ((n + 1 : ℕ) : ℝ) * (1 : C.Ob).rk := by
  induction n with
  | zero => simp [unitSumPos]
  | succ n ih =>
    change ((unitSumPos C n).plus (1 : C.Ob)).rk = _
    rw [Ob.rk_plus, ih]
    push_cast
    ring

private lemma inl_fst_add_inr_snd (A B : C.Ob) :
    (A.inl B).comp (A.fst B) + (A.inr B).comp (A.snd B) = (A.plus B).id := by
  refine arr_ext rfl rfl fun z _ => ?_
  have hpar : ((A.inl B).comp (A.fst B)).Par ((A.inr B).comp (A.snd B)) := ⟨rfl, rfl⟩
  rw [Arr.add_apply hpar]
  exact C.pair_fst_snd A B z

/-- Without any `C.Compatible K` assumption, left tensoring with `unitSumPos C n`
automatically intertwines every `C.Linear K` scalar action! -/
lemma unitSumPos_sca_left {K : Type*} [Field K] [C.Linear K] (n : ℕ) (X : C.Ob) (a : K) :
    (unitSumPos C n * X).sca a = (unitSumPos C n).id * X.sca a := by
  induction n with
  | zero =>
    change ((1 : C.Ob) * X).sca a = (1 : C.Ob).id * X.sca a
    rw [one_mul, Tensor.id_one, one_mul]
  | succ n ih =>
    set A := unitSumPos C n
    set B : C.Ob := 1
    have hB : (B * X).sca a = B.id * X.sca a := by
      dsimp only [B]; rw [one_mul, Tensor.id_one, one_mul]
    have hpar0 : ((A.inl B).comp (A.fst B)).Par ((A.inr B).comp (A.snd B)) := ⟨rfl, rfl⟩
    have hdecomp : ((A.inl B * X.id).comp (A.fst B * X.id)) +
        ((A.inr B * X.id).comp (A.snd B * X.id)) = (A.plus B * X).id := by
      rw [arr_comp_mul_id X rfl, arr_comp_mul_id X rfl,
        ← Tensor.add_mul hpar0 X.id, inl_fst_add_inr_snd, Tensor.id_mul]
    have hL1 : ((A.plus B * X).sca a).comp (A.inl B * X.id) =
        ((A.plus B).id * X.sca a).comp (A.inl B * X.id) := by
      have hnat := (Linear.scalar a).natural (A.inl B * X.id)
      have hsrc : (A.inl B * X.id).src = A * X := by rw [Tensor.src_mul]; rfl
      have htgt : (A.inl B * X.id).tgt = A.plus B * X := by rw [Tensor.tgt_mul]; rfl
      rw [hsrc, htgt] at hnat
      unfold Ob.sca
      rw [← hnat]
      change (A.inl B * X.id).comp ((A * X).sca a) = ((A.plus B).id * X.sca a).comp (A.inl B * X.id)
      have hc1 : (A.inl B).comp A.id = A.inl B := Arr.comp_id (f := A.inl B) (X := A) rfl
      have hc2 : X.id.comp (X.sca a) = X.sca a := arr_id_comp (f := X.sca a) ((Linear.scalar a).on X).tgt
      have hc3 : (A.plus B).id.comp (A.inl B) = A.inl B := arr_id_comp (f := A.inl B) rfl
      have hc4 : (X.sca a).comp X.id = X.sca a := Arr.comp_id (f := X.sca a) ((Linear.scalar a).on X).src
      rw [ih, ← Tensor.comp_mul_comp (f := A.inl B) (g := A.id) (h := X.id) (k := X.sca a)
        rfl ((Linear.scalar a).on X).tgt, hc1, hc2,
        ← Tensor.comp_mul_comp (f := (A.plus B).id) (g := A.inl B) (h := X.sca a) (k := X.id)
        rfl ((Linear.scalar a).on X).src.symm, hc3, hc4]
    have hL2 : ((A.plus B * X).sca a).comp (A.inr B * X.id) =
        ((A.plus B).id * X.sca a).comp (A.inr B * X.id) := by
      have hnat := (Linear.scalar a).natural (A.inr B * X.id)
      have hsrc : (A.inr B * X.id).src = B * X := by rw [Tensor.src_mul]; rfl
      have htgt : (A.inr B * X.id).tgt = A.plus B * X := by rw [Tensor.tgt_mul]; rfl
      rw [hsrc, htgt] at hnat
      unfold Ob.sca
      rw [← hnat]
      change (A.inr B * X.id).comp ((B * X).sca a) = ((A.plus B).id * X.sca a).comp (A.inr B * X.id)
      have hc1 : (A.inr B).comp B.id = A.inr B := Arr.comp_id (f := A.inr B) (X := B) rfl
      have hc2 : X.id.comp (X.sca a) = X.sca a := arr_id_comp (f := X.sca a) ((Linear.scalar a).on X).tgt
      have hc3 : (A.plus B).id.comp (A.inr B) = A.inr B := arr_id_comp (f := A.inr B) rfl
      have hc4 : (X.sca a).comp X.id = X.sca a := Arr.comp_id (f := X.sca a) ((Linear.scalar a).on X).src
      rw [hB, ← Tensor.comp_mul_comp (f := A.inr B) (g := B.id) (h := X.id) (k := X.sca a)
        rfl ((Linear.scalar a).on X).tgt, hc1, hc2,
        ← Tensor.comp_mul_comp (f := (A.plus B).id) (g := A.inr B) (h := X.sca a) (k := X.id)
        rfl ((Linear.scalar a).on X).src.symm, hc3, hc4]
    have hpar : ((A.inl B * X.id).comp (A.fst B * X.id)).Par
        ((A.inr B * X.id).comp (A.snd B * X.id)) :=
      ⟨by rw [Arr.src_comp, Tensor.src_mul, Arr.src_comp, Tensor.src_mul]; rfl,
       by rw [Arr.tgt_comp, Tensor.tgt_mul, Arr.tgt_comp, Tensor.tgt_mul]; rfl⟩
    have hon1 : ((A.plus B * X).sca a).src = A.plus B * X := ((Linear.scalar a).on _).src
    have hon2 : ((A.plus B).id * X.sca a).src = A.plus B * X := by
      rw [Tensor.src_mul]; unfold Ob.sca; rw [((Linear.scalar a).on X).src]; rfl
    calc (A.plus B * X).sca a
        = ((A.plus B * X).sca a).comp (A.plus B * X).id := (Arr.comp_id hon1).symm
      _ = ((A.plus B * X).sca a).comp (((A.inl B * X.id).comp (A.fst B * X.id)) +
            ((A.inr B * X.id).comp (A.snd B * X.id))) := by rw [hdecomp]
      _ = ((A.plus B * X).sca a).comp ((A.inl B * X.id).comp (A.fst B * X.id)) +
            ((A.plus B * X).sca a).comp ((A.inr B * X.id).comp (A.snd B * X.id)) :=
          Arr.comp_add _ hpar
      _ = (((A.plus B * X).sca a).comp (A.inl B * X.id)).comp (A.fst B * X.id) +
            (((A.plus B * X).sca a).comp (A.inr B * X.id)).comp (A.snd B * X.id) := by
          rw [Arr.comp_assoc, Arr.comp_assoc]
      _ = (((A.plus B).id * X.sca a).comp (A.inl B * X.id)).comp (A.fst B * X.id) +
            (((A.plus B).id * X.sca a).comp (A.inr B * X.id)).comp (A.snd B * X.id) := by
          rw [hL1, hL2]
      _ = ((A.plus B).id * X.sca a).comp ((A.inl B * X.id).comp (A.fst B * X.id)) +
            ((A.plus B).id * X.sca a).comp ((A.inr B * X.id).comp (A.snd B * X.id)) := by
          rw [← Arr.comp_assoc, ← Arr.comp_assoc]
      _ = ((A.plus B).id * X.sca a).comp (((A.inl B * X.id).comp (A.fst B * X.id)) +
            ((A.inr B * X.id).comp (A.snd B * X.id))) := (Arr.comp_add _ hpar).symm
      _ = ((A.plus B).id * X.sca a).comp (A.plus B * X).id := by rw [hdecomp]
      _ = (A.plus B).id * X.sca a := Arr.comp_id hon2

end TensorHelpers

end SheetBasic

/-! ## 2. WallDom and WallRep core helpers -/

section WallBasics

variable {J : Type} {C C' : Sheet} {D D' : WallDom} {W W' W'' : WallRep C J}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}

lemma WallDom.Closed.zero (dc : D.Closed) : D.Scalar 0 := dc.rat RatReal.zero
lemma WallDom.Closed.one (dc : D.Closed) : D.Scalar 1 := dc.rat RatReal.one

lemma WallDom.Closed.nsmul (dc : D.Closed) {t : ℝ} (ht : D.Scalar t) (n : ℕ) :
    D.Scalar (n • t) := by
  induction n with
  | zero => simpa using dc.zero
  | succ n ih => rw [succ_nsmul]; exact dc.add ih ht

lemma WallDom.Closed.step (dc : D.Closed) (hA : D.Valid A) (hp : D.Step p) :
    D.Valid (A + p.wt) :=
  dc.step' hA hp.ray hp.scalar

lemma WallDom.Closed.back' (dc : D.Closed) {v : QRow ℕ} {t : ℝ}
    (hA : D.Valid A) (hv : D.Ray v) (ht : D.Scalar t) :
    D.Valid (A - t • v.sq) := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact dc.step' hA hv (dc.neg ht)

lemma WallDom.Closed.back (dc : D.Closed) (hA : D.Valid A) (hp : D.Step p) :
    D.Valid (A - p.wt) :=
  dc.back' hA hp.ray hp.scalar

lemma WallDom.Closed.pad (dc : D.Closed) {v : QRow ℕ} (hA : D.Valid A) (hv : D.Ray v) (n : ℕ) :
    D.Valid (A + n • v.sq) := by
  simpa only [Nat.cast_smul_eq_nsmul] using dc.step' hA hv (dc.rat (RatReal.natCast n))

lemma WallDom.Step.setT {t : ℝ} (hp : D.Step p) (ht : D.Scalar t) (pos : 0 ≤ t) :
    D.Step ⟨p.v, p.j, t⟩ :=
  ⟨hp.ray, ht, pos⟩

lemma WallDom.Step.exists_alt [Nontrivial J] (hp : D.Step p) {t : ℝ}
    (ht : D.Scalar t) (pos : 0 ≤ t) :
    ∃ q : Wall J, D.Step q ∧ p.Alt q ∧ q.t = t :=
  let ⟨j, hj⟩ := exists_ne p.j
  ⟨⟨p.v, j, t⟩, ⟨hp.ray, ht, pos⟩, ⟨rfl, hj.symm⟩, rfl⟩

lemma WallDom.Step.mono (h : D ≤ D') (hp : D.Step p) : D'.Step p :=
  ⟨h.ray hp.ray, h.scalar hp.scalar, hp.nonneg⟩

lemma WallDom.Closed.step_nsmul (dc : D.Closed) (hp : D.Step p) (n : ℕ) :
    D.Step (n • p) :=
  ⟨hp.ray, dc.nsmul hp.scalar n, nsmul_nonneg hp.nonneg n⟩

lemma qrat_of_rat (r : ℚ) : (((r : ℝ) : ℍ) ∈ qRat) := by
  exact SeedC04.mem_qRat.mpr ⟨r, Quaternion.coe_ratCast r⟩

lemma WallDom.rat_closed (s : Finset ℕ) : (WallDom.rat s).Closed where
  rat h := h
  add h1 h2 := RatReal.add h1 h2
  neg h := RatReal.neg h
  step' {A v t} hA hv ht := by
    have hmul (i j : ℕ) : v.sq i j = star (v () i) * v () j := by
      simp only [HMat.mat_sq, QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply]
    have hvrow : ∀ i j, v.sq i j ≠ 0 → i ∈ s := by
      intro i j hij
      rw [hmul] at hij
      exact hv.1 (by intro h0; apply hij; rw [h0, star_zero, zero_mul])
    have hvcol : ∀ i j, v.sq i j ≠ 0 → j ∈ s := by
      intro i j hij
      rw [hmul] at hij
      exact hv.1 (by intro h0; apply hij; rw [h0, mul_zero])
    refine ⟨⟨?_, ?_⟩, fun i j => ?_⟩
    · intro i j hij
      change A i j + t • v.sq i j ≠ 0 at hij
      by_cases h1 : A i j = 0
      · rw [h1, zero_add] at hij
        exact hvrow i j fun h0 => hij (by rw [h0, smul_zero])
      · exact hA.1.1 h1
    · intro i j hij
      change A i j + t • v.sq i j ≠ 0 at hij
      by_cases h1 : A i j = 0
      · rw [h1, zero_add] at hij
        exact hvcol i j fun h0 => hij (by rw [h0, smul_zero])
      · exact hA.1.2 h1
    · obtain ⟨r, rfl⟩ := ht
      change A i j + (r : ℝ) • v.sq i j ∈ qRat
      rw [hmul, ← Quaternion.coe_mul_eq_smul]
      exact add_mem (hA.2 i j) (mul_mem (qrat_of_rat r) (mul_mem (star_mem (hv.2.1 () i)) (hv.2.1 () j)))

lemma WallDom.valid_zero (s : Finset ℕ) : (WallDom.rat s).Valid 0 :=
  ⟨⟨fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩, fun _ _ => zero_mem _⟩

lemma WallDom.valid_add {s : Finset ℕ} {A B : HMat ℕ}
    (hA : (WallDom.rat s).Valid A) (hB : (WallDom.rat s).Valid B) :
    (WallDom.rat s).Valid (A + B) := by
  refine ⟨⟨?_, ?_⟩, fun i j => add_mem (hA.2 i j) (hB.2 i j)⟩
  · intro i j hij
    change A i j + B i j ≠ 0 at hij
    by_cases h1 : A i j = 0
    · rw [h1, zero_add] at hij; exact hB.1.1 hij
    · exact hA.1.1 h1
  · intro i j hij
    change A i j + B i j ≠ 0 at hij
    by_cases h1 : A i j = 0
    · rw [h1, zero_add] at hij; exact hB.1.2 hij
    · exact hA.1.2 h1

lemma WallDom.valid_neg {s : Finset ℕ} {A : HMat ℕ}
    (hA : (WallDom.rat s).Valid A) : (WallDom.rat s).Valid (-A) :=
  ⟨⟨fun _ _ h => hA.1.1 (neg_ne_zero.mp h), fun _ _ h => hA.1.2 (neg_ne_zero.mp h)⟩,
   fun i j => neg_mem (hA.2 i j)⟩

lemma WallDom.valid_mono {s t : Finset ℕ} (st : s ⊆ t) {A : HMat ℕ}
    (hA : (WallDom.rat s).Valid A) : (WallDom.rat t).Valid A :=
  ⟨⟨fun _ _ h => st (hA.1.1 h), fun _ _ h => st (hA.1.2 h)⟩, hA.2⟩

lemma WallDom.ray_mono {s t : Finset ℕ} (st : s ⊆ t) {v : QRow ℕ}
    (hv : (WallDom.rat s).Ray v) : (WallDom.rat t).Ray v :=
  ⟨fun _ _ h => st (hv.1 h), hv.2⟩

lemma WallDom.step_mono_finset {s t : Finset ℕ} (st : s ⊆ t) {p : Wall J}
    (hp : (WallDom.rat s).Step p) : (WallDom.rat t).Step p :=
  ⟨WallDom.ray_mono st hp.ray, hp.scalar, hp.nonneg⟩

lemma WallDom.markClosed_rat {s r : Finset ℕ} (hr : r ⊆ s) :
    (WallDom.rat s).MarkClosed (WallDom.rat r).Valid where
  zero := WallDom.valid_zero r
  add h1 h2 := WallDom.valid_add h1 h2
  valid hA hH := WallDom.valid_add hA (WallDom.valid_mono hr hH)

lemma WallDom.valid_diagId (s : Finset ℕ) : (WallDom.rat s).Valid (HMat.diagId s) := by
  refine ⟨⟨?_, ?_⟩, fun i j => ?_⟩
  · intro i j hij
    change QMat.diagId s i j ≠ 0 at hij
    by_contra hi
    exact hij (by simp [QMat.diagId_apply, hi])
  · intro i j hij
    change QMat.diagId s i j ≠ 0 at hij
    by_contra hj
    by_cases h : i = j
    · subst h; exact hij (by simp [QMat.diagId_apply, hj])
    · exact hij (by simp [QMat.diagId_apply, h])
  · change QMat.diagId s i j ∈ qRat
    rw [QMat.diagId_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

lemma WallDom.valid_smul {s : Finset ℕ} {A : HMat ℕ} {t : ℝ}
    (hA : (WallDom.rat s).Valid A) (ht : RatReal t) :
    (WallDom.rat s).Valid (t • A) := by
  refine ⟨⟨fun i j h => hA.1.1 fun h0 => h (by change t • A i j = 0; rw [h0, smul_zero]),
    fun i j h => hA.1.2 fun h0 => h (by change t • A i j = 0; rw [h0, smul_zero])⟩, fun i j => ?_⟩
  obtain ⟨r, rfl⟩ := ht
  change (r : ℝ) • A i j ∈ qRat
  rw [← Quaternion.coe_mul_eq_smul]
  exact mul_mem (qrat_of_rat r) (hA.2 i j)

end WallBasics

end Conjectures.Bsd.DiagFirst
