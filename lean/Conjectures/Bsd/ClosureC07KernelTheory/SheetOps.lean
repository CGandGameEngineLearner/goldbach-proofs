import Conjectures.Bsd.ClosureExportRadcomProviders2

/-
Basic Sheet, tensor, biproduct, graph, projector, and strict-map helpers
for proving Conjectures.Bsd.RadcomProviders1.PhaseRF.LocalTheory.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
Cat/Basic, Cat/Cancel, Cat/Plus, Cat/Graph, Cat/Projector, Cat/Tensor/{Basic,Central,Plus},
Cat/Maps/{Total,TotalTensor}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07KernelAux

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Biproducts, zip, pair, plus -/

section SheetPlus
variable {C : Sheet} {X Y Z W : C.Ob} {f g h k : C.Arr} {U V : C.Cut} {x y z : C.El}

theorem src_fst (X Y : C.Ob) : (X.fst Y).src = X.plus Y := rfl
theorem tgt_fst (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
theorem src_snd (X Y : C.Ob) : (X.snd Y).src = X.plus Y := rfl
theorem tgt_snd (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
theorem src_inl (X Y : C.Ob) : (X.inl Y).src = X := rfl
theorem tgt_inl (X Y : C.Ob) : (X.inl Y).tgt = X.plus Y := rfl
theorem src_inr (X Y : C.Ob) : (X.inr Y).src = Y := rfl
theorem tgt_inr (X Y : C.Ob) : (X.inr Y).tgt = X.plus Y := rfl

theorem fst_on (X Y : C.Ob) : Arr.On (X.fst Y) (X.plus Y) X := ⟨rfl, rfl⟩
theorem snd_on (X Y : C.Ob) : Arr.On (X.snd Y) (X.plus Y) Y := ⟨rfl, rfl⟩
theorem inl_on (X Y : C.Ob) : Arr.On (X.inl Y) X (X.plus Y) := ⟨rfl, rfl⟩
theorem inr_on (X Y : C.Ob) : Arr.On (X.inr Y) Y (X.plus Y) := ⟨rfl, rfl⟩
theorem id_on (X : C.Ob) : Arr.On X.id X X := ⟨rfl, rfl⟩
theorem zero_on (X Y : C.Ob) : Arr.On (X.zero Y) X Y := ⟨rfl, rfl⟩

theorem mem_cut_sup {U V : C.Cut} {x : C.El} :
    x ∈ U ⊔ V ↔ ∃ u ∈ U, ∃ v ∈ V, u + v = x :=
  AddSubgroup.mem_sup

theorem mem_cut_inf {U V : C.Cut} {x : C.El} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V :=
  Iff.rfl

theorem mem_cut_bot {x : C.El} : x ∈ (⊥ : C.Cut) ↔ x = 0 :=
  Iff.rfl

theorem cut_add_mem_sup {U V : C.Cut} {u v : C.El} (hu : u ∈ U) (hv : v ∈ V) :
    u + v ∈ U ⊔ V :=
  mem_cut_sup.mpr ⟨u, hu, v, hv, rfl⟩

theorem fst_inl_apply (X Y : C.Ob) (x : C.El) : X.fst Y (X.inl Y x) = X.id x := by
  have h := C.fst_pair X Y x 0
  rw [map_zero, add_zero] at h
  exact h

theorem snd_inl_apply (X Y : C.Ob) (x : C.El) : X.snd Y (X.inl Y x) = 0 := by
  have h := C.snd_pair X Y x 0
  rw [map_zero, add_zero, map_zero] at h
  exact h

theorem fst_inr_apply (X Y : C.Ob) (y : C.El) : X.fst Y (X.inr Y y) = 0 := by
  have h := C.fst_pair X Y 0 y
  rw [map_zero, zero_add, map_zero] at h
  exact h

theorem snd_inr_apply (X Y : C.Ob) (y : C.El) : X.snd Y (X.inr Y y) = Y.id y := by
  have h := C.snd_pair X Y 0 y
  rw [map_zero, zero_add] at h
  exact h

theorem fst_comp_inl (X Y : C.Ob) : Arr.comp (X.fst Y) (X.inl Y) = X.id :=
  Arr.ext rfl rfl (fst_inl_apply X Y)

theorem snd_comp_inl (X Y : C.Ob) : Arr.comp (X.snd Y) (X.inl Y) = X.zero Y :=
  Arr.ext rfl rfl (snd_inl_apply X Y)

theorem fst_comp_inr (X Y : C.Ob) : Arr.comp (X.fst Y) (X.inr Y) = Y.zero X :=
  Arr.ext rfl rfl (fst_inr_apply X Y)

theorem snd_comp_inr (X Y : C.Ob) : Arr.comp (X.snd Y) (X.inr Y) = Y.id :=
  Arr.ext rfl rfl (snd_inr_apply X Y)

theorem arr_add_apply' (p : f.Par g) (x : C.El) :
    (f + g).run x = f.run x + g.run x :=
  Arr.add_apply p x

theorem arr_sub_apply' (p : f.Par g) (x : C.El) :
    (f - g).run x = f.run x - g.run x :=
  Arr.sub_apply p x

theorem inl_fst_add_inr_snd (X Y : C.Ob) :
    Arr.comp (X.inl Y) (X.fst Y) + Arr.comp (X.inr Y) (X.snd Y) = (X.plus Y).id := by
  refine Arr.ext rfl rfl fun z => ?_
  rw [Arr.add_apply (f := (X.inl Y).comp (X.fst Y)) (g := (X.inr Y).comp (X.snd Y)) ⟨rfl, rfl⟩ z]
  exact C.pair_fst_snd X Y z

def zip (X Y : C.Ob) (x y : C.El) : C.El := X.inl Y x + X.inr Y y

theorem zip_mem (X Y : C.Ob) (x y : C.El) : zip X Y x y ∈ (X.plus Y).full :=
  (X.plus Y).full.add_mem ((X.inl Y).apply_mem x) ((X.inr Y).apply_mem y)

theorem fst_zip (X Y : C.Ob) (x y : C.El) : X.fst Y (zip X Y x y) = X.id x :=
  C.fst_pair X Y x y

theorem snd_zip (X Y : C.Ob) (x y : C.El) : X.snd Y (zip X Y x y) = Y.id y :=
  C.snd_pair X Y x y

theorem zip_id_left (X Y : C.Ob) (x y : C.El) : zip X Y (X.id x) y = zip X Y x y := by
  simp only [zip, Arr.apply_id (src_inl X Y) x]

theorem zip_id_right (X Y : C.Ob) (x y : C.El) : zip X Y x (Y.id y) = zip X Y x y := by
  simp only [zip, Arr.apply_id (src_inr X Y) y]

theorem zip_zero_left (X Y : C.Ob) (y : C.El) : zip X Y 0 y = X.inr Y y := by
  simp [zip]

theorem zip_zero_right (X Y : C.Ob) (x : C.El) : zip X Y x 0 = X.inl Y x := by
  simp [zip]

theorem zip_zero_zero (X Y : C.Ob) : zip X Y 0 0 = 0 := by
  simp [zip]

theorem zip_add (X Y : C.Ob) (x₁ x₂ y₁ y₂ : C.El) :
    zip X Y (x₁ + x₂) (y₁ + y₂) = zip X Y x₁ y₁ + zip X Y x₂ y₂ := by
  simp only [zip, map_add]; abel

theorem unzip (X Y : C.Ob) {z : C.El} (hz : z ∈ (X.plus Y).full) :
    zip X Y (X.fst Y z) (X.snd Y z) = z :=
  (C.pair_fst_snd X Y z).trans (Ob.id_apply hz)

theorem zip_eq_iff {X Y : C.Ob} {x₁ x₂ y₁ y₂ : C.El}
    (hx₁ : x₁ ∈ X.full) (hy₁ : y₁ ∈ Y.full) (hx₂ : x₂ ∈ X.full) (hy₂ : y₂ ∈ Y.full) :
    zip X Y x₁ y₁ = zip X Y x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (X.fst Y) h
      simpa only [fst_zip, Ob.id_apply hx₁, Ob.id_apply hx₂] using this
    · have := congrArg (X.snd Y) h
      simpa only [snd_zip, Ob.id_apply hy₁, Ob.id_apply hy₂] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem src_pair (f g : C.Arr) : (f.pair g).src = f.src := rfl
theorem tgt_pair (f g : C.Arr) : (f.pair g).tgt = f.tgt.plus g.tgt := rfl
theorem src_copair (f g : C.Arr) : (f.copair g).src = f.src.plus g.src := rfl
theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl

theorem pair_on (hf : Arr.On f X Y) (hg : Arr.On g X Z) :
    Arr.On (f.pair g) X (Y.plus Z) :=
  ⟨hf.src, by rw [tgt_pair, hf.tgt, hg.tgt]⟩

theorem copair_on (hf : Arr.On f X Z) (hg : Arr.On g Y Z) :
    Arr.On (f.copair g) (X.plus Y) Z :=
  ⟨by rw [src_copair, hf.src, hg.src], hf.tgt⟩

theorem pair_apply (h : f.src = g.src) (x : C.El) :
    (f.pair g).run x = zip f.tgt g.tgt (f.run x) (g.run x) := by
  unfold Arr.pair
  rw [Arr.add_apply (f := (f.tgt.inl g.tgt).comp f) (g := (f.tgt.inr g.tgt).comp g) ⟨h, rfl⟩ x]
  rfl

theorem copair_apply (h : f.tgt = g.tgt) (x : C.El) :
    (f.copair g).run x = f.run ((f.src.fst g.src).run x) + g.run ((f.src.snd g.src).run x) := by
  unfold Arr.copair
  rw [Arr.add_apply (f := f.comp (f.src.fst g.src)) (g := g.comp (f.src.snd g.src)) ⟨rfl, h⟩ x]
  rfl

theorem fst_comp_pair (h : f.src = g.src) :
    Arr.comp (f.tgt.fst g.tgt) (f.pair g) = f := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, pair_apply h, fst_zip, Arr.id_apply_apply rfl]

theorem snd_comp_pair (h : f.src = g.src) :
    Arr.comp (f.tgt.snd g.tgt) (f.pair g) = g := by
  refine Arr.ext h rfl fun x => ?_
  rw [Arr.comp_apply, pair_apply h, snd_zip, Arr.id_apply_apply rfl]

theorem pair_comp (h : f.src = g.src) (k : C.Arr) :
    Arr.comp (f.pair g) k = (Arr.comp f k).pair (Arr.comp g k) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, pair_apply h, pair_apply (f := Arr.comp f k) (g := Arr.comp g k) rfl,
    Arr.comp_apply, Arr.comp_apply, Arr.tgt_comp, Arr.tgt_comp]

theorem comp_copair (h : f.tgt = g.tgt) (k : C.Arr) :
    Arr.comp k (f.copair g) = (Arr.comp k f).copair (Arr.comp k g) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, copair_apply h, map_add,
    copair_apply (f := Arr.comp k f) (g := Arr.comp k g) rfl,
    Arr.comp_apply, Arr.comp_apply, Arr.src_comp, Arr.src_comp]

theorem copair_pair (hf : f.tgt = g.tgt) (hg : h.src = k.src)
    (m1 : h.tgt = f.src) (m2 : k.tgt = g.src) :
    Arr.comp (f.copair g) (h.pair k) = Arr.comp f h + Arr.comp g k := by
  refine Arr.ext (by rw [Arr.src_comp, src_pair, Arr.src_add, Arr.src_comp]) rfl fun x => ?_
  rw [Arr.comp_apply, pair_apply hg, copair_apply hf, m1, m2, fst_zip, snd_zip,
    Arr.apply_id (f := f) rfl (h.run x), Arr.apply_id (f := g) rfl (k.run x),
    Arr.add_apply (f := f.comp h) (g := g.comp k) ⟨hg, hf⟩ x, Arr.comp_apply, Arr.comp_apply]

theorem pair_fst_snd_id (X Y : C.Ob) :
    (X.fst Y).pair (X.snd Y) = (X.plus Y).id :=
  inl_fst_add_inr_snd X Y

theorem arr_plus_def (f g : C.Arr) :
    HasPlus.plus f g = (Arr.comp f (f.src.fst g.src)).pair (Arr.comp g (f.src.snd g.src)) :=
  rfl

theorem src_arr_plus (f g : C.Arr) : (HasPlus.plus f g).src = f.src.plus g.src := rfl
theorem tgt_arr_plus (f g : C.Arr) : (HasPlus.plus f g).tgt = f.tgt.plus g.tgt := rfl

theorem arr_plus_on (hf : Arr.On f X Y) (hg : Arr.On g Z W) :
    Arr.On (HasPlus.plus f g) (X.plus Z) (Y.plus W) :=
  ⟨by rw [src_arr_plus, hf.src, hg.src], by rw [tgt_arr_plus, hf.tgt, hg.tgt]⟩

theorem arr_plus_apply (f g : C.Arr) (x : C.El) :
    (HasPlus.plus f g).run x = zip f.tgt g.tgt (f.run ((f.src.fst g.src).run x)) (g.run ((f.src.snd g.src).run x)) :=
  pair_apply (f := Arr.comp f (f.src.fst g.src)) (g := Arr.comp g (f.src.snd g.src)) rfl x

theorem fst_arr_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    Arr.comp (X.fst Y) (HasPlus.plus f g) = Arr.comp f (f.src.fst g.src) := by
  subst X; subst Y
  exact fst_comp_pair rfl

theorem snd_arr_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    Arr.comp (X.snd Y) (HasPlus.plus f g) = Arr.comp g (f.src.snd g.src) := by
  subst X; subst Y
  exact snd_comp_pair rfl

theorem arr_plus_pair (hf : f.src = g.src) (h1 : h.src = f.tgt) (h2 : k.src = g.tgt) :
    Arr.comp (HasPlus.plus h k) (f.pair g) = (Arr.comp h f).pair (Arr.comp k g) := by
  refine Arr.ext rfl (by rw [Arr.tgt_comp, tgt_arr_plus, tgt_pair, Arr.tgt_comp, Arr.tgt_comp]) fun x => ?_
  rw [Arr.comp_apply, pair_apply hf, arr_plus_apply, h1, h2, fst_zip, snd_zip,
    Arr.apply_id h1 _, Arr.apply_id h2 _, pair_apply (f := Arr.comp h f) (g := Arr.comp k g) hf,
    Arr.comp_apply, Arr.comp_apply, Arr.tgt_comp, Arr.tgt_comp]

theorem copair_arr_plus (hf : f.tgt = g.tgt) (h1 : h.tgt = f.src) (h2 : k.tgt = g.src) :
    Arr.comp (f.copair g) (HasPlus.plus h k) = (Arr.comp f h).copair (Arr.comp g k) := by
  refine Arr.ext (by rw [Arr.src_comp, src_arr_plus, src_copair, Arr.src_comp, Arr.src_comp]) rfl fun x => ?_
  rw [Arr.comp_apply, arr_plus_apply, copair_apply hf, h1, h2, fst_zip, snd_zip,
    Arr.id_apply_apply h1, Arr.id_apply_apply h2,
    copair_apply (f := Arr.comp f h) (g := Arr.comp g k) hf,
    Arr.comp_apply, Arr.comp_apply, Arr.src_comp, Arr.src_comp]

theorem arr_plus_comp_plus (hf : h.tgt = f.src) (hg : k.tgt = g.src) :
    Arr.comp (HasPlus.plus f g) (HasPlus.plus h k) = HasPlus.plus (Arr.comp f h) (Arr.comp g k) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, arr_plus_apply, arr_plus_apply, hf, hg, fst_zip, snd_zip,
    Arr.id_apply_apply hf, Arr.id_apply_apply hg, arr_plus_apply]
  simp only [Arr.comp_apply, Arr.src_comp, Arr.tgt_comp]

theorem id_plus_id (X Y : C.Ob) :
    HasPlus.plus X.id Y.id = (X.plus Y).id := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [arr_plus_apply]
  change zip X Y (X.id ((X.fst Y) x)) (Y.id ((X.snd Y) x)) = (X.plus Y).id x
  rw [Arr.id_apply_apply (tgt_fst X Y), Arr.id_apply_apply (tgt_snd X Y)]
  exact C.pair_fst_snd X Y x

theorem arr_plus_inl (hf : f.src = X) (hg : g.src = Y) :
    Arr.comp (HasPlus.plus f g) (X.inl Y) = Arr.comp (f.tgt.inl g.tgt) f := by
  refine Arr.ext hf.symm rfl fun x => ?_
  rw [Arr.comp_apply, arr_plus_apply, hf, hg, fst_inl_apply, snd_inl_apply,
    Arr.apply_id hf, map_zero, zip_zero_right, Arr.comp_apply]

theorem arr_plus_inr (hf : f.src = X) (hg : g.src = Y) :
    Arr.comp (HasPlus.plus f g) (X.inr Y) = Arr.comp (f.tgt.inr g.tgt) g := by
  refine Arr.ext hg.symm rfl fun x => ?_
  rw [Arr.comp_apply, arr_plus_apply, hf, hg, fst_inr_apply, snd_inr_apply,
    Arr.apply_id hg, map_zero, zip_zero_left, Arr.comp_apply]

theorem box_full_full (X Y : C.Ob) : X.box Y X.full Y.full = (X.plus Y).full := by
  apply le_antisymm
  · exact sup_le (Arr.map_le_full _ _) (Arr.map_le_full _ _)
  · intro z hz
    rw [← unzip X Y hz]
    exact cut_add_mem_sup (Arr.mem_map_of_mem _ ((X.fst Y).apply_mem z))
      (Arr.mem_map_of_mem _ ((X.snd Y).apply_mem z))

theorem box_bot_bot (X Y : C.Ob) : X.box Y ⊥ ⊥ = ⊥ := by
  simp [Ob.box, Arr.map_bot]

theorem box_inj {X Y : C.Ob} {U U' V V' : C.Cut}
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.box Y U V = X.box Y U' V' ↔ U = U' ∧ V = V' := by
  constructor
  · intro h
    have hf1 : (X.fst Y).map (X.box Y U V) = U := by
      rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
        fst_comp_inl, fst_comp_inr, Ob.map_id, Ob.map_zero_arr, sup_bot_eq, inf_eq_left.mpr hu]
    have hf2 : (X.fst Y).map (X.box Y U' V') = U' := by
      rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
        fst_comp_inl, fst_comp_inr, Ob.map_id, Ob.map_zero_arr, sup_bot_eq, inf_eq_left.mpr hu']
    have hs1 : (X.snd Y).map (X.box Y U V) = V := by
      rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
        snd_comp_inl, snd_comp_inr, Ob.map_id, Ob.map_zero_arr, bot_sup_eq, inf_eq_left.mpr hv]
    have hs2 : (X.snd Y).map (X.box Y U' V') = V' := by
      rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp,
        snd_comp_inl, snd_comp_inr, Ob.map_id, Ob.map_zero_arr, bot_sup_eq, inf_eq_left.mpr hv']
    exact ⟨by rw [← hf1, h, hf2], by rw [← hs1, h, hs2]⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem full_eq_bot_iff [C.Ab] [C.StrictZero] (X : C.Ob) : X.full = ⊥ ↔ X = 0 :=
  ⟨StrictZero.eq_zero X, fun h => by rw [h, Ob.full_zero]⟩

theorem mono_id (X : C.Ob) : X.id.Mono := Ob.ker_id X
theorem epi_id (X : C.Ob) : X.id.Epi := Ob.im_id X
theorem iso_id (X : C.Ob) : X.id.Iso := ⟨mono_id X, epi_id X⟩

theorem mono_ker_bot (hf : f.Mono) : f.ker = ⊥ := hf
theorem epi_im_full (hf : f.Epi) : f.im = f.tgt.full := hf

theorem mono_cancel_left (hf : f.Mono) (hg : g.tgt = f.src) (hh : h.tgt = f.src)
    (e : Arr.comp f g = Arr.comp f h) : g = h := by
  have src_eq : g.src = h.src := by
    simpa only [Arr.src_comp] using congrArg Arr.src e
  refine Arr.ext src_eq (hg.trans hh.symm) fun x => ?_
  have hd : g x - h x ∈ f.ker := by
    refine Arr.mem_ker.mpr ⟨?_, ?_⟩
    · exact f.src.full.sub_mem (hg ▸ g.apply_mem x) (hh ▸ h.apply_mem x)
    · rw [map_sub, ← Arr.comp_apply, ← Arr.comp_apply, e, sub_self]
  rw [mono_ker_bot hf, mem_cut_bot, sub_eq_zero] at hd
  exact hd

theorem epi_cancel_right (hf : f.Epi) (hg : g.src = f.tgt) (hh : h.src = f.tgt)
    (e : Arr.comp g f = Arr.comp h f) : g = h := by
  have tgt_eq : g.tgt = h.tgt := by
    simpa only [Arr.tgt_comp] using congrArg Arr.tgt e
  refine Arr.ext (hg.trans hh.symm) tgt_eq fun y => ?_
  have hy : f.tgt.id y ∈ f.im := by rw [epi_im_full hf]; exact f.tgt.id_mem y
  obtain ⟨x, _, hxy⟩ := Arr.mem_im.mp hy
  rw [← Arr.apply_id hg y, ← Arr.apply_id hh y, ← hxy]
  exact congrArg (fun a : C.Arr => a x) e

theorem epi_cancel_iff (hf : f.Epi) (hg : g.src = f.tgt) (hh : h.src = f.tgt) :
    Arr.comp g f = Arr.comp h f ↔ g = h :=
  ⟨epi_cancel_right hf hg hh, fun e => congrArg (fun a => Arr.comp a f) e⟩

theorem mono_of_left_inv (h : Arr.comp g f = f.src.id) : f.Mono := by
  apply bot_unique
  intro x hx
  have hx' := Arr.mem_ker.mp hx
  have := congrArg (fun a : C.Arr => a x) h
  rw [Arr.comp_apply, hx'.2, map_zero, Ob.id_apply hx'.1] at this
  exact mem_cut_bot.mpr this.symm

theorem epi_of_right_inv (h : Arr.comp f g = f.tgt.id) : f.Epi := by
  apply le_antisymm f.im_le_full
  intro y hy
  have := congrArg (fun a : C.Arr => a y) h
  rw [Arr.comp_apply, Ob.id_apply hy] at this
  rw [← this]
  exact f.apply_mem_im (g y)

theorem ker_pair (h : f.src = g.src) : (f.pair g).ker = f.ker ⊓ g.ker := by
  apply Cut.ext
  intro x
  rw [Arr.mem_ker, mem_cut_inf, Arr.mem_ker, Arr.mem_ker, pair_apply h]
  constructor
  · rintro ⟨hx, h0⟩
    have hf0 : f x = 0 := by
      have := congrArg (f.tgt.fst g.tgt) h0
      rw [fst_zip, map_zero, Ob.id_apply (f.apply_mem x)] at this
      exact this
    have hg0 : g x = 0 := by
      have := congrArg (f.tgt.snd g.tgt) h0
      rw [snd_zip, map_zero, Ob.id_apply (g.apply_mem x)] at this
      exact this
    exact ⟨⟨hx, hf0⟩, ⟨h ▸ hx, hg0⟩⟩
  · rintro ⟨⟨hx, hf0⟩, ⟨_, hg0⟩⟩
    exact ⟨hx, by rw [hf0, hg0, zip_zero_zero]⟩

theorem mono_pair_left (hf : f.Mono) (h : f.src = g.src) : (f.pair g).Mono := by
  change (f.pair g).ker = ⊥
  rw [ker_pair h, mono_ker_bot hf, bot_inf_eq]

theorem mono_pair_right (hg : g.Mono) (h : f.src = g.src) : (f.pair g).Mono := by
  change (f.pair g).ker = ⊥
  rw [ker_pair h, mono_ker_bot hg, inf_bot_eq]

theorem mono_inl (X Y : C.Ob) : (X.inl Y).Mono :=
  mono_of_left_inv (g := X.fst Y) (fst_comp_inl X Y)

theorem mono_inr (X Y : C.Ob) : (X.inr Y).Mono :=
  mono_of_left_inv (g := X.snd Y) (snd_comp_inr X Y)

theorem mono_comp (hg : g.Mono) (hf : f.Mono) (mid : f.tgt = g.src) : (Arr.comp g f).Mono := by
  change (Arr.comp g f).ker = ⊥
  rw [Arr.ker_comp mid, mono_ker_bot hg, Arr.comap_bot, mono_ker_bot hf]

theorem epi_comp (hg : g.Epi) (hf : f.Epi) (mid : f.tgt = g.src) : (Arr.comp g f).Epi := by
  change (Arr.comp g f).im = (Arr.comp g f).tgt.full
  rw [Arr.im_comp, epi_im_full hf, mid, Arr.map_full rfl, epi_im_full hg, Arr.tgt_comp]

theorem exact_inl_snd (X Y : C.Ob) : Exact (X.inl Y) (X.snd Y) := by
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · rw [Arr.im, Arr.map_le_iff]
    intro x _
    exact ⟨(X.inl Y).apply_mem x, snd_inl_apply X Y x⟩
  · intro z hz
    have hz' := Arr.mem_ker.mp hz
    refine Arr.mem_im.mpr ⟨X.fst Y z, (X.fst Y).apply_mem z, ?_⟩
    have := unzip X Y hz'.1
    rw [hz'.2, zip_zero_right] at this
    exact this

theorem epi_snd (X Y : C.Ob) : (X.snd Y).Epi :=
  epi_of_right_inv (g := X.inr Y) (snd_comp_inr X Y)

theorem shortExact_inl_snd (X Y : C.Ob) : ShortExact (X.inl Y) (X.snd Y) :=
  ⟨exact_inl_snd X Y, mono_inl X Y, epi_snd X Y⟩

theorem len_pair_id_left [C.Length] (f : C.Arr) :
    len (f.src.id.pair f) = f.src.rk := by
  have m : (f.src.id.pair f).Mono := mono_pair_left (mono_id _) rfl
  exact (Arr.Mono.len_eq m).trans rfl

theorem mem_graph : z ∈ f.graph ↔ z ∈ (f.src.plus f.tgt).full ∧ f (f.src.fst f.tgt z) = f.src.snd f.tgt z := by
  rw [Arr.graph, Arr.mem_im]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [pair_apply (f := f.src.id) (g := f) rfl, Ob.tgt_id]
    refine ⟨zip_mem _ _ _ _, ?_⟩
    rw [fst_zip, snd_zip, Arr.id_apply_apply (Ob.tgt_id f.src), Arr.apply_id rfl, Ob.id_apply (f.apply_mem x)]
  · rintro ⟨hz, heq⟩
    refine ⟨f.src.fst f.tgt z, (f.src.fst f.tgt).apply_mem z, ?_⟩
    rw [pair_apply (f := f.src.id) (g := f) rfl, Ob.tgt_id,
      Arr.id_apply_apply (tgt_fst f.src f.tgt), heq]
    exact unzip f.src f.tgt hz

theorem zip_mem_graph (hy : y ∈ f.tgt.full) :
    zip f.src f.tgt x y ∈ f.graph ↔ f x = y := by
  rw [mem_graph]
  constructor
  · rintro ⟨_, he⟩
    rw [fst_zip, snd_zip, Arr.apply_id rfl, Ob.id_apply hy] at he
    exact he
  · intro he
    refine ⟨zip_mem _ _ _ _, ?_⟩
    rw [fst_zip, snd_zip, Arr.apply_id rfl, Ob.id_apply hy, he]

theorem graph_le_full (f : C.Arr) : f.graph ≤ (f.src.plus f.tgt).full :=
  fun _ hz => (mem_graph.mp hz).1

theorem graph_le_full_on (hf : Arr.On f X Y) : f.graph ≤ (X.plus Y).full := by
  rw [← hf.src, ← hf.tgt]
  exact graph_le_full f

theorem graph_inj (h : f.Par g) : f.graph = g.graph ↔ f = g := by
  constructor
  · intro he
    refine Arr.ext h.src h.tgt fun x => ?_
    have hx : zip f.src f.tgt x (f x) ∈ g.graph :=
      he ▸ (zip_mem_graph (f := f) (f.apply_mem x)).mpr rfl
    have hy : zip g.src g.tgt x (f x) ∈ g.graph := by
      simpa only [h.src, h.tgt] using hx
    exact ((zip_mem_graph (f := g) (h.tgt ▸ f.apply_mem x)).mp hy).symm
  · rintro rfl; rfl

theorem len_graph [C.Length] (f : C.Arr) : len f.graph = f.src.rk :=
  len_pair_id_left f

theorem map_graph_le_iff {a b : C.Arr} (ha : a.src = f.src) (hb : b.src = f.tgt)
    (hta : a.tgt = g.src) (htb : b.tgt = g.tgt) :
    (HasPlus.plus a b).map f.graph ≤ g.graph ↔ Arr.comp b f = Arr.comp g a := by
  constructor
  · intro h
    refine Arr.ext (by rw [Arr.src_comp, Arr.src_comp, ha]) htb fun x => ?_
    have hx : zip f.src f.tgt x (f x) ∈ f.graph := (zip_mem_graph (f.apply_mem x)).mpr rfl
    have hm : (HasPlus.plus a b) (zip f.src f.tgt x (f x)) ∈ g.graph :=
      h (Arr.mem_map_of_mem _ hx)
    rw [arr_plus_apply, ha, hb, fst_zip, snd_zip, Arr.apply_id (ha.trans rfl) _,
      Arr.apply_id (hb.trans rfl) _] at hm
    have hm' : zip g.src g.tgt (a x) (b (f x)) ∈ g.graph := by
      simpa only [hta, htb] using hm
    have eq := (zip_mem_graph (f := g) (htb ▸ b.apply_mem (f x))).mp hm'
    rw [Arr.comp_apply, Arr.comp_apply, eq]
  · intro sq
    rw [Arr.map_le_iff]
    intro z hz
    obtain ⟨_, heq⟩ := mem_graph.mp hz
    rw [arr_plus_apply, ha, hb, ← heq]
    have hm : zip g.src g.tgt (a (f.src.fst f.tgt z)) (b (f (f.src.fst f.tgt z))) ∈ g.graph :=
      (zip_mem_graph (htb ▸ b.apply_mem _)).mpr (congrArg (fun r : C.Arr => r _) sq).symm
    simpa only [hta, htb] using hm

theorem map_graph_le_of_sq {a b : C.Arr} (ha : a.src = f.src) (hb : b.src = f.tgt)
    (hta : a.tgt = g.src) (htb : b.tgt = g.tgt)
    (sq : Arr.comp b f = Arr.comp g a) :
    (HasPlus.plus a b).map f.graph ≤ g.graph :=
  (map_graph_le_iff ha hb hta htb).mpr sq

theorem graph_comp_eq (hs : f.src = X) (hc : g.src = f.tgt) :
    (Arr.comp g f).graph = (HasPlus.plus X.id g).map f.graph := by
  rw [Arr.graph, Arr.graph, ← Arr.im_comp,
    arr_plus_pair (f := f.src.id) (g := f) rfl (by rw [Ob.src_id, Ob.tgt_id, hs]) hc,
    Arr.src_comp, hs, Arr.id_comp (by rw [Ob.tgt_id])]

def rest (p : C.Arr) : C.Arr := p.src.id - p

theorem src_rest (p : C.Arr) : (rest p).src = p.src := rfl
theorem tgt_rest (p : C.Arr) : (rest p).tgt = p.src := rfl

structure IsProj (p : C.Arr) (X : C.Ob) : Prop where
  on : Arr.On p X X
  idem : Arr.comp p p = p

theorem isProj_rest_apply {p : C.Arr} (hp : Arr.On p X X) (x : C.El) :
    (rest p).run x = X.id.run x - p.run x := by
  unfold rest
  rw [hp.src, arr_sub_apply' ⟨hp.src.symm, hp.tgt.symm⟩ x]

theorem isProj_rest_rest {p : C.Arr} (hp : Arr.On p X X) :
    rest (rest p) = p := by
  refine Arr.ext (by rw [src_rest, src_rest]) (by rw [tgt_rest, src_rest, hp.src, hp.tgt]) fun x => ?_
  rw [isProj_rest_apply (⟨hp.src, hp.src⟩ : Arr.On (rest p) X X), isProj_rest_apply hp, sub_sub_cancel]

theorem isProj_fix {p : C.Arr} (hp : IsProj p X) {x : C.El} (hx : x ∈ p.im) :
    p x = x := by
  obtain ⟨y, _, rfl⟩ := Arr.mem_im.mp hx
  exact congrArg (fun a : C.Arr => a y) hp.idem

theorem isProj_apply_apply {p : C.Arr} (hp : IsProj p X) (x : C.El) :
    p (p x) = p x :=
  congrArg (fun a : C.Arr => a x) hp.idem

theorem isProj_mem_im {p : C.Arr} (hp : IsProj p X) : x ∈ p.im ↔ p x = x :=
  ⟨isProj_fix hp, fun e => e ▸ p.apply_mem_im x⟩

theorem isProj_ker_rest {p : C.Arr} (hp : IsProj p X) :
    (rest p).ker = p.im := by
  apply Cut.ext
  intro x
  rw [Arr.mem_ker, src_rest, hp.on.src, isProj_rest_apply hp.on, sub_eq_zero, isProj_mem_im hp]
  constructor
  · rintro ⟨hx, e⟩
    exact e.symm.trans (Ob.id_apply hx)
  · intro h
    have hx : x ∈ X.full := h ▸ hp.on.tgt ▸ p.apply_mem x
    exact ⟨hx, (Ob.id_apply hx).trans h.symm⟩

theorem isProj_rest {p : C.Arr} (hp : IsProj p X) : IsProj (rest p) X := by
  refine ⟨⟨hp.on.src, hp.on.src⟩, Arr.ext rfl rfl fun x => ?_⟩
  rw [Arr.comp_apply, isProj_rest_apply hp.on]
  have hr : p ((rest p) x) = 0 := by
    rw [isProj_rest_apply hp.on, map_sub, Arr.apply_id hp.on.src, isProj_apply_apply hp, sub_self]
  rw [hr, sub_zero, Arr.id_apply_apply (show (rest p).tgt = X from hp.on.src)]

theorem isProj_im_rest {p : C.Arr} (hp : IsProj p X) : (rest p).im = p.ker := by
  rw [← isProj_ker_rest (isProj_rest hp), isProj_rest_rest hp.on]

theorem isProj_comp_of_comm {p q : C.Arr} (hp : IsProj p X) (hq : IsProj q X)
    (hc : Arr.comp p q = Arr.comp q p) :
    IsProj (Arr.comp p q) X := by
  refine ⟨hp.on.comp hq.on, ?_⟩
  calc Arr.comp (Arr.comp p q) (Arr.comp p q)
      = Arr.comp p (Arr.comp (Arr.comp q p) q) := rfl
    _ = Arr.comp p (Arr.comp (Arr.comp p q) q) := by rw [hc]
    _ = Arr.comp (Arr.comp p p) (Arr.comp q q) := rfl
    _ = Arr.comp p q := by rw [hp.idem, hq.idem]

theorem isProj_im_comp_eq_inf {p q : C.Arr} (hp : IsProj p X) (hq : IsProj q X)
    (hc : Arr.comp p q = Arr.comp q p) :
    (Arr.comp p q).im = p.im ⊓ q.im := by
  apply le_antisymm
  · refine le_inf (Arr.im_comp_le_im p q) ?_
    rw [hc]
    exact Arr.im_comp_le_im q p
  · intro x hx
    rw [isProj_mem_im (isProj_comp_of_comm hp hq hc), Arr.comp_apply,
      isProj_fix hq hx.2, isProj_fix hp hx.1]

end SheetPlus

/-! ### Tensor lemmas -/

section SheetTensor
variable {C : Sheet} [C.Tensor] {X Y Z W : C.Ob} {f g h k : C.Arr} {U V : C.Cut}

theorem id_one : (1 : C.Ob).id = 1 := Tensor.id_one
theorem id_mul (X Y : C.Ob) : (X * Y).id = X.id * Y.id := Tensor.id_mul X Y
theorem src_mul (f g : C.Arr) : (f * g).src = f.src * g.src := Tensor.src_mul f g
theorem tgt_mul (f g : C.Arr) : (f * g).tgt = f.tgt * g.tgt := Tensor.tgt_mul f g
theorem src_one : (1 : C.Arr).src = 1 := by rw [← id_one, Ob.src_id]
theorem tgt_one : (1 : C.Arr).tgt = 1 := by rw [← id_one, Ob.tgt_id]

theorem comp_mul_comp (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    Arr.comp f g * Arr.comp h k = Arr.comp (f * h) (g * k) :=
  Tensor.comp_mul_comp e e'

theorem comp_mul_id (e : g.tgt = f.src) (X : C.Ob) :
    Arr.comp f g * X.id = Arr.comp (f * X.id) (g * X.id) := by
  rw [← comp_mul_comp e rfl, Arr.comp_id (Ob.src_id X)]

theorem id_mul_comp (X : C.Ob) (e : g.tgt = f.src) :
    X.id * Arr.comp f g = Arr.comp (X.id * f) (X.id * g) := by
  rw [← comp_mul_comp rfl e, Arr.comp_id (Ob.src_id X)]

theorem mul_eq_comp (f g : C.Arr) :
    f * g = Arr.comp (f * g.tgt.id) (f.src.id * g) := by
  rw [← comp_mul_comp rfl rfl, Arr.comp_id rfl, Arr.id_comp rfl]

theorem mul_eq_comp' (f g : C.Arr) :
    f * g = Arr.comp (f.tgt.id * g) (f * g.src.id) := by
  rw [← comp_mul_comp rfl rfl, Arr.id_comp rfl, Arr.comp_id rfl]

theorem add_mul_arr (p : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h :=
  Tensor.add_mul p h

private theorem arr_eq_zero_of_add_self {C : Sheet} {f : C.Arr} (h : f + f = f) :
    f = f.src.zero f.tgt := by
  refine Arr.ext rfl rfl fun x => ?_
  have hx := congrArg (fun a : C.Arr => a.run x) h
  rw [Arr.add_apply (f := f) (g := f) ⟨rfl, rfl⟩ x] at hx
  have h0 := congrArg (fun a => a - f.run x) hx
  rw [add_sub_cancel_left, sub_self] at h0
  rw [Ob.zero_apply, ← h0]

private theorem arr_eq_neg_of_add_eq_zero {C : Sheet} {f g : C.Arr} (p : f.Par g)
    (h : f + g = f.src.zero f.tgt) : g = -f := by
  refine Arr.ext p.src.symm p.tgt.symm fun x => ?_
  have hx := congrArg (fun a : C.Arr => a.run x) h
  rw [Arr.add_apply p x, Ob.zero_apply] at hx
  exact eq_neg_of_add_eq_zero_right hx

theorem zero_mul_arr (X Y : C.Ob) (f : C.Arr) :
    X.zero Y * f = (X * f.src).zero (Y * f.tgt) := by
  have h := add_mul_arr (f := X.zero Y) (g := X.zero Y) ⟨rfl, rfl⟩ f
  rw [Arr.add_zero_arr] at h
  exact (arr_eq_zero_of_add_self h.symm).trans (by rw [src_mul, tgt_mul, Ob.src_zero, Ob.tgt_zero])

theorem swap_on (X Y : C.Ob) : Arr.On (X.swap Y) (X * Y) (Y * X) :=
  Tensor.braid_on X Y

theorem swap_swap (X Y : C.Ob) : Arr.comp (X.swap Y) (Y.swap X) = (Y * X).id :=
  Tensor.braid_braid X Y

theorem iso_swap (X Y : C.Ob) : (X.swap Y).Iso :=
  ⟨mono_of_left_inv (g := Y.swap X) (by rw [swap_swap, (swap_on X Y).src]),
   epi_of_right_inv (g := Y.swap X) (by rw [swap_swap, (swap_on X Y).tgt])⟩

theorem swap_nat (f g : C.Arr) :
    Arr.comp (f.tgt.swap g.tgt) (f * g) = Arr.comp (g * f) (f.src.swap g.src) :=
  Tensor.braid_nat f g

theorem one_apart (X : C.Ob) : (1 : C.Ob).Apart X := by
  have h : Tensor.braid (C := C) (1 * 1) X =
      Arr.comp (Tensor.braid 1 X * (1 : C.Ob).id) ((1 : C.Ob).id * Tensor.braid 1 X) :=
    Tensor.braid_mul 1 1 X
  rw [one_mul, id_one, mul_one, one_mul] at h
  have b_src : ((1 : C.Ob).swap X).src = 1 * X := (swap_on 1 X).src
  have b_tgt : ((1 : C.Ob).swap X).tgt = 1 * X := by
    rw [(swap_on 1 X).tgt, mul_one, one_mul]
  have e : Arr.comp ((1 : C.Ob).swap X) ((1 : C.Ob).swap X) =
      Arr.comp ((1 : C.Ob).swap X) (1 * X).id :=
    h.symm.trans (Arr.comp_id b_src).symm
  exact mono_cancel_left (iso_swap 1 X).1 (b_tgt.trans b_src.symm) ((Ob.tgt_id _).trans b_src.symm) e

theorem swap_apart_symm (h : X.Apart Y) : Y.Apart X := by
  have e := swap_swap X Y
  rw [show X.swap Y = (X * Y).id from h] at e
  have eq_ob : X * Y = Y * X := by
    have := congrArg Arr.tgt (show X.swap Y = (X * Y).id from h)
    rw [(swap_on X Y).tgt, Ob.tgt_id] at this
    exact this.symm
  change Y.swap X = (Y * X).id
  rw [Arr.id_comp (by rw [(swap_on Y X).tgt, eq_ob])] at e
  exact e

theorem commute_of_apart (hs : f.src.Apart g.src) (ht : f.tgt.Apart g.tgt) :
    f * g = g * f := by
  have n := swap_nat f g
  have hst : g.tgt * f.tgt = f.tgt * g.tgt := by
    have := congrArg Arr.tgt (show f.tgt.swap g.tgt = (f.tgt * g.tgt).id from ht)
    rwa [(swap_on _ _).tgt, Ob.tgt_id] at this
  have hss : g.src * f.src = f.src * g.src := by
    have := congrArg Arr.tgt (show f.src.swap g.src = (f.src * g.src).id from hs)
    rwa [(swap_on _ _).tgt, Ob.tgt_id] at this
  rw [show f.tgt.swap g.tgt = (f.tgt * g.tgt).id from ht,
      show f.src.swap g.src = (f.src * g.src).id from hs,
      Arr.id_comp (tgt_mul f g), Arr.comp_id (by rw [src_mul, hss])] at n
  exact n

theorem mul_add_arr (f : C.Arr) (p : g.Par h) :
    f * (g + h) = f * g + f * h := by
  have nat (k : C.Arr) :
      Arr.comp (f.tgt.swap k.tgt) (f * k) = Arr.comp (k * f) (f.src.swap k.src) :=
    swap_nat f k
  have i := iso_swap f.tgt g.tgt
  apply mono_cancel_left i.1 (by rw [tgt_mul, (swap_on _ _).src, Arr.tgt_add])
    (by rw [Arr.tgt_add, tgt_mul, (swap_on _ _).src])
  have h1 := nat (g + h)
  have hnh := nat h
  rw [← p.tgt, ← p.src] at hnh
  rw [Arr.tgt_add, Arr.src_add, add_mul_arr p f,
    Arr.add_comp (f := g * f) (g := h * f) ⟨by rw [src_mul, src_mul, p.src], by rw [tgt_mul, tgt_mul, p.tgt]⟩,
    ← nat g, ← hnh,
    ← Arr.comp_add _ (f := f * g) (g := f * h) ⟨by rw [src_mul, src_mul, p.src], by rw [tgt_mul, tgt_mul, p.tgt]⟩] at h1
  exact h1

theorem mul_zero_arr (f : C.Arr) (X Y : C.Ob) :
    f * X.zero Y = (f.src * X).zero (f.tgt * Y) := by
  have h := mul_add_arr f (g := X.zero Y) (h := X.zero Y) ⟨rfl, rfl⟩
  rw [Arr.add_zero_arr] at h
  exact (arr_eq_zero_of_add_self h.symm).trans (by rw [src_mul, tgt_mul, Ob.src_zero, Ob.tgt_zero])

theorem neg_mul_arr (f g : C.Arr) : (-f) * g = -(f * g) := by
  have h := add_mul_arr (f := f) (g := -f) ⟨rfl, rfl⟩ g
  rw [Arr.add_neg_arr, zero_mul_arr] at h
  exact arr_eq_neg_of_add_eq_zero
    ⟨by rw [src_mul, src_mul, Arr.src_neg], by rw [tgt_mul, tgt_mul, Arr.tgt_neg]⟩
    (h.symm.trans (by rw [src_mul, tgt_mul]))

theorem mul_neg_arr (f g : C.Arr) : f * (-g) = -(f * g) := by
  have h := mul_add_arr f (g := g) (h := -g) ⟨rfl, rfl⟩
  rw [Arr.add_neg_arr, mul_zero_arr] at h
  exact arr_eq_neg_of_add_eq_zero
    ⟨by rw [src_mul, src_mul, Arr.src_neg], by rw [tgt_mul, tgt_mul, Arr.tgt_neg]⟩
    (h.symm.trans (by rw [src_mul, tgt_mul]))

def mulPlus (Z X Y : C.Ob) : C.Arr :=
  (Z.id * X.fst Y).pair (Z.id * X.snd Y)

private theorem src_id_mul_fst (Z X Y : C.Ob) :
    (Z.id * X.fst Y).src = Z * (X.plus Y) := by
  rw [src_mul, Ob.src_id, src_fst]

private theorem src_id_mul_snd (Z X Y : C.Ob) :
    (Z.id * X.snd Y).src = Z * (X.plus Y) := by
  rw [src_mul, Ob.src_id, src_snd]

private theorem tgt_id_mul_fst (Z X Y : C.Ob) :
    (Z.id * X.fst Y).tgt = Z * X := by
  rw [tgt_mul, Ob.tgt_id, tgt_fst]

private theorem tgt_id_mul_snd (Z X Y : C.Ob) :
    (Z.id * X.snd Y).tgt = Z * Y := by
  rw [tgt_mul, Ob.tgt_id, tgt_snd]

theorem src_mulPlus (Z X Y : C.Ob) : (mulPlus Z X Y).src = Z * (X.plus Y) := by
  rw [mulPlus, src_pair, src_id_mul_fst]

theorem tgt_mulPlus (Z X Y : C.Ob) : (mulPlus Z X Y).tgt = (Z * X).plus (Z * Y) := by
  rw [mulPlus, tgt_pair, tgt_id_mul_fst, tgt_id_mul_snd]

theorem mulPlus_on (Z X Y : C.Ob) :
    Arr.On (mulPlus Z X Y) (Z * (X.plus Y)) ((Z * X).plus (Z * Y)) :=
  ⟨src_mulPlus Z X Y, tgt_mulPlus Z X Y⟩

theorem fst_mulPlus (Z X Y : C.Ob) :
    Arr.comp ((Z * X).fst (Z * Y)) (mulPlus Z X Y) = Z.id * X.fst Y := by
  have h := fst_comp_pair (f := Z.id * X.fst Y) (g := Z.id * X.snd Y)
    ((src_id_mul_fst Z X Y).trans (src_id_mul_snd Z X Y).symm)
  rwa [tgt_id_mul_fst, tgt_id_mul_snd] at h

theorem snd_mulPlus (Z X Y : C.Ob) :
    Arr.comp ((Z * X).snd (Z * Y)) (mulPlus Z X Y) = Z.id * X.snd Y := by
  have h := snd_comp_pair (f := Z.id * X.fst Y) (g := Z.id * X.snd Y)
    ((src_id_mul_fst Z X Y).trans (src_id_mul_snd Z X Y).symm)
  rwa [tgt_id_mul_fst, tgt_id_mul_snd] at h

theorem mulPlus_inl (Z X Y : C.Ob) :
    Arr.comp (mulPlus Z X Y) (Z.id * X.inl Y) = (Z * X).inl (Z * Y) := by
  have hs := (src_id_mul_fst Z X Y).trans (src_id_mul_snd Z X Y).symm
  rw [mulPlus, pair_comp (f := Z.id * X.fst Y) (g := Z.id * X.snd Y) hs,
    ← id_mul_comp Z rfl, ← id_mul_comp Z rfl,
    fst_comp_inl, snd_comp_inl, mul_zero_arr, Ob.src_id, Ob.tgt_id, ← id_mul]
  refine Arr.ext (by rw [src_pair, Ob.src_id, src_inl])
    (by rw [tgt_pair, Ob.tgt_id, Ob.tgt_zero, tgt_inl]) fun x => ?_
  rw [pair_apply (f := (Z * X).id) (g := (Z * X).zero (Z * Y))
      (by rw [Ob.src_id, Ob.src_zero]),
    Ob.tgt_id, Ob.tgt_zero, Ob.zero_apply, zip_zero_right]
  exact Arr.apply_id (src_inl (Z * X) (Z * Y)) x

theorem mulPlus_inr (Z X Y : C.Ob) :
    Arr.comp (mulPlus Z X Y) (Z.id * X.inr Y) = (Z * X).inr (Z * Y) := by
  have hs := (src_id_mul_fst Z X Y).trans (src_id_mul_snd Z X Y).symm
  rw [mulPlus, pair_comp (f := Z.id * X.fst Y) (g := Z.id * X.snd Y) hs,
    ← id_mul_comp Z rfl, ← id_mul_comp Z rfl,
    fst_comp_inr, snd_comp_inr, mul_zero_arr, Ob.src_id, Ob.tgt_id, ← id_mul]
  refine Arr.ext (by rw [src_pair, Ob.src_zero, src_inr])
    (by rw [tgt_pair, Ob.tgt_id, Ob.tgt_zero, tgt_inr]) fun x => ?_
  rw [pair_apply (f := (Z * Y).zero (Z * X)) (g := (Z * Y).id)
      (by rw [Ob.src_id, Ob.src_zero]),
    Ob.tgt_id, Ob.tgt_zero, Ob.zero_apply, zip_zero_left]
  exact Arr.apply_id (src_inr (Z * X) (Z * Y)) x

theorem copair_mulPlus (Z X Y : C.Ob) :
    Arr.comp ((Z.id * X.inl Y).copair (Z.id * X.inr Y)) (mulPlus Z X Y) = (Z * (X.plus Y)).id := by
  have ht : (Z.id * X.inl Y).tgt = (Z.id * X.inr Y).tgt := by
    rw [tgt_mul, tgt_mul, tgt_inl, tgt_inr]
  have hs := (src_id_mul_fst Z X Y).trans (src_id_mul_snd Z X Y).symm
  have m1 : (Z.id * X.fst Y).tgt = (Z.id * X.inl Y).src := by
    rw [tgt_id_mul_fst, src_mul, Ob.src_id, src_inl]
  have m2 : (Z.id * X.snd Y).tgt = (Z.id * X.inr Y).src := by
    rw [tgt_id_mul_snd, src_mul, Ob.src_id, src_inr]
  rw [mulPlus, copair_pair ht hs m1 m2,
    ← id_mul_comp Z rfl, ← id_mul_comp Z rfl,
    ← mul_add_arr Z.id (g := (X.inl Y).comp (X.fst Y)) (h := (X.inr Y).comp (X.snd Y)) ⟨rfl, rfl⟩,
    inl_fst_add_inr_snd, ← id_mul]

theorem mulPlus_copair (Z X Y : C.Ob) :
    Arr.comp (mulPlus Z X Y) ((Z.id * X.inl Y).copair (Z.id * X.inr Y)) =
      ((Z * X).plus (Z * Y)).id := by
  have ht : (Z.id * X.inl Y).tgt = (Z.id * X.inr Y).tgt := by
    rw [tgt_mul, tgt_mul, tgt_inl, tgt_inr]
  rw [comp_copair ht, mulPlus_inl, mulPlus_inr]
  refine Arr.ext (by rw [src_copair, src_inl, src_inr, Ob.src_id])
    (by rw [tgt_copair, tgt_inl, Ob.tgt_id]) fun z => ?_
  rw [copair_apply (f := (Z * X).inl (Z * Y)) (g := (Z * X).inr (Z * Y)) rfl]
  exact C.pair_fst_snd (Z * X) (Z * Y) z

theorem iso_mulPlus (Z X Y : C.Ob) : (mulPlus Z X Y).Iso :=
  ⟨mono_of_left_inv (by rw [copair_mulPlus, src_mulPlus]),
   epi_of_right_inv (by rw [mulPlus_copair, tgt_mulPlus])⟩

theorem mulPlus_pair (h : f.src = g.src) :
    Arr.comp (mulPlus Z f.tgt g.tgt) (Z.id * f.pair g) =
      (Z.id * f).pair (Z.id * g) := by
  have hs := (src_id_mul_fst Z f.tgt g.tgt).trans (src_id_mul_snd Z f.tgt g.tgt).symm
  rw [mulPlus, pair_comp (f := Z.id * f.tgt.fst g.tgt) (g := Z.id * f.tgt.snd g.tgt) hs,
    ← id_mul_comp Z rfl, ← id_mul_comp Z rfl, fst_comp_pair h, snd_comp_pair h]

theorem mulPlus_nat_on {X' Y' : C.Ob} (hZ : Arr.On k Z W) (hf : Arr.On f X X') (hg : Arr.On g Y Y') :
    Arr.comp (mulPlus W X' Y') (k * HasPlus.plus f g) =
      Arr.comp (HasPlus.plus (k * f) (k * g)) (mulPlus Z X Y) := by
  have hsW := (src_id_mul_fst W X' Y').trans (src_id_mul_snd W X' Y').symm
  have hsZ := (src_id_mul_fst Z X Y).trans (src_id_mul_snd Z X Y).symm
  rw [mulPlus, pair_comp (f := W.id * X'.fst Y') (g := W.id * X'.snd Y') hsW,
      ← comp_mul_comp (by rw [Ob.src_id, hZ.tgt]) (by rw [src_fst, tgt_arr_plus, hf.tgt, hg.tgt]),
      ← comp_mul_comp (by rw [Ob.src_id, hZ.tgt]) (by rw [src_snd, tgt_arr_plus, hf.tgt, hg.tgt]),
      Arr.id_comp hZ.tgt, fst_arr_plus hf.tgt hg.tgt, snd_arr_plus hf.tgt hg.tgt]
  rw [mulPlus, arr_plus_pair hsZ
    (by rw [src_mul, hZ.src, hf.src, tgt_id_mul_fst])
    (by rw [src_mul, hZ.src, hg.src, tgt_id_mul_snd])]
  rw [← comp_mul_comp (by rw [Ob.tgt_id, hZ.src]) (by rw [tgt_fst, hf.src]),
      ← comp_mul_comp (by rw [Ob.tgt_id, hZ.src]) (by rw [tgt_snd, hg.src])]
  rw [Arr.comp_id hZ.src, hf.src, hg.src]

end SheetTensor

/-! ### Rectangle, Charge, and Map helpers -/

section SheetRect
variable {C : Sheet} [C.Tensor] [C.Rectangle]

theorem full_one : (1 : C.Ob).full = 1 := Rectangle.full_one
theorem full_mul (X Y : C.Ob) : (X * Y).full = X.full * Y.full := Rectangle.full_mul X Y
theorem bot_mul_cut (U : C.Cut) : ⊥ * U = ⊥ := Rectangle.bot_mul U
theorem mul_bot_cut (U : C.Cut) : U * ⊥ = ⊥ := Rectangle.mul_bot U
theorem map_mul_cut {f g : C.Arr} {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f * g).map (U * V) = f.map U * g.map V :=
  Rectangle.map_mul hu hv

theorem im_mul (f g : C.Arr) : (f * g).im = f.im * g.im := by
  rw [Arr.im, src_mul, full_mul, map_mul_cut le_rfl le_rfl]
  rfl

theorem zero_apart [C.Ab] [C.StrictZero] (X : C.Ob) : (0 : C.Ob).Apart X := by
  have h1 : (0 * X).full = ⊥ := by rw [full_mul, Ob.full_zero, bot_mul_cut]
  have h2 : (X * 0).full = ⊥ := by rw [full_mul, Ob.full_zero, mul_bot_cut]
  have h0 : 0 * X = X * 0 := (StrictZero.eq_zero _ h1).trans (StrictZero.eq_zero _ h2).symm
  exact Arr.ext (by rw [(swap_on 0 X).src, Ob.src_id]) (by rw [(swap_on 0 X).tgt, Ob.tgt_id, h0])
    fun x => by
      have hm : (0 : C.Ob).swap X x ∈ (X * 0).full := (swap_on 0 X).tgt ▸ ((0 : C.Ob).swap X).apply_mem x
      have hi : (0 * X).id x ∈ (0 * X).full := (0 * X).id_mem x
      rw [h2, mem_cut_bot] at hm
      rw [h1, mem_cut_bot] at hi
      rw [hm, hi]

omit [C.Tensor] [C.Rectangle] in
theorem charge_obj_plus (q : C.Charge) (X Y : C.Ob) : q.obj (X.plus Y) = q.obj X + q.obj Y :=
  q.shortExact (shortExact_inl_snd X Y)

omit [C.Tensor] [C.Rectangle] in
theorem charge_strict_mono_lt {q : C.Charge} {W : C.Cut} (hq : q.Strict W)
    {U V : C.Cut} (hv : V ≤ W) (h : U < V) : q U < q V :=
  hq (h.le.trans hv) hv h

omit [C.Tensor] [C.Rectangle] in
theorem charge_strict_mono_le {q : C.Charge} {W : C.Cut} (hq : q.Strict W)
    {U V : C.Cut} (hv : V ≤ W) (h : U ≤ V) : q U ≤ q V := by
  rcases h.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (hq (lt.le.trans hv) hv lt).le

end SheetRect

/-! ### Total PP Sym Strict Map helpers -/

section MapHelpers
variable {C D : Sheet} (F : C.Map D) [F.Total]

theorem dom_all (X : C.Ob) : F.Dom X := Map.Total.all X

theorem arr_idT (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id' X (dom_all F X)

theorem arr_addT {f g : C.Arr} (p : f.Par g) : F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add' f g p (dom_all F f.src) (dom_all F f.tgt)

theorem arr_compT {g f : C.Arr} (mid : f.tgt = g.src) :
    F.arr (Arr.comp g f) = Arr.comp (F.arr g) (F.arr f) :=
  F.arr_comp' g f mid (dom_all F f.src) (dom_all F f.tgt) (dom_all F g.tgt)

theorem arr_zeroT (X Y : C.Ob) : F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  have h := arr_addT F (f := X.zero Y) (g := X.zero Y) ⟨rfl, rfl⟩
  rw [Arr.add_zero_arr] at h
  exact (arr_eq_zero_of_add_self h.symm).trans (by rw [F.src_arr, F.tgt_arr, Ob.src_zero, Ob.tgt_zero])

theorem arr_negT (f : C.Arr) : F.arr (-f) = -(F.arr f) := by
  have h := arr_addT F (f := f) (g := -f) ⟨rfl, rfl⟩
  rw [Arr.add_neg_arr, arr_zeroT] at h
  exact arr_eq_neg_of_add_eq_zero
    ⟨by rw [F.src_arr, F.src_arr, Arr.src_neg], by rw [F.tgt_arr, F.tgt_arr, Arr.tgt_neg]⟩
    (h.symm.trans (by rw [F.src_arr, F.tgt_arr]))

theorem arr_fstT [F.StrictAdd] (X Y : C.Ob) : F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) :=
  Map.StrictAdd.fst X Y (dom_all F X) (dom_all F Y)

theorem arr_sndT [F.StrictAdd] (X Y : C.Ob) : F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) :=
  Map.StrictAdd.snd X Y (dom_all F X) (dom_all F Y)

theorem ob_plusT [F.StrictAdd] (X Y : C.Ob) : F.ob (X.plus Y) = (F.ob X).plus (F.ob Y) := by
  have := congrArg Arr.src (arr_fstT F X Y)
  rwa [F.src_arr, src_fst, src_fst] at this

theorem arr_inlT [F.StrictAdd] (X Y : C.Ob) : F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  have hf := arr_compT F (g := X.fst Y) (f := X.inl Y) rfl
  rw [fst_comp_inl, arr_idT, arr_fstT] at hf
  have hs := arr_compT F (g := X.snd Y) (f := X.inl Y) rfl
  rw [snd_comp_inl, arr_zeroT, arr_sndT] at hs
  refine Arr.ext (by rw [F.src_arr, src_inl, src_inl])
    (by rw [F.tgt_arr, tgt_inl, tgt_inl, ob_plusT]) fun x => ?_
  have h1 := congrArg (fun a : D.Arr => a.run x) hf
  have h2 := congrArg (fun a : D.Arr => a.run x) hs
  rw [Arr.comp_apply] at h1 h2
  have hz := unzip (F.ob X) (F.ob Y)
    (by rw [← ob_plusT, ← tgt_inl X Y, ← F.tgt_arr]; exact (F.arr (X.inl Y)).apply_mem x)
  rw [← hz, ← h1, ← h2, Ob.zero_apply, zip_zero_right]
  exact Arr.apply_id (src_inl (F.ob X) (F.ob Y)) x

theorem arr_inrT [F.StrictAdd] (X Y : C.Ob) : F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  have hf := arr_compT F (g := X.fst Y) (f := X.inr Y) rfl
  rw [fst_comp_inr, arr_zeroT, arr_fstT] at hf
  have hs := arr_compT F (g := X.snd Y) (f := X.inr Y) rfl
  rw [snd_comp_inr, arr_idT, arr_sndT] at hs
  refine Arr.ext (by rw [F.src_arr, src_inr, src_inr])
    (by rw [F.tgt_arr, tgt_inr, tgt_inr, ob_plusT]) fun x => ?_
  have h1 := congrArg (fun a : D.Arr => a.run x) hf
  have h2 := congrArg (fun a : D.Arr => a.run x) hs
  rw [Arr.comp_apply] at h1 h2
  have hz := unzip (F.ob X) (F.ob Y)
    (by rw [← ob_plusT, ← tgt_inr X Y, ← F.tgt_arr]; exact (F.arr (X.inr Y)).apply_mem x)
  rw [← hz, ← h1, ← h2, Ob.zero_apply, zip_zero_left]
  exact Arr.apply_id (src_inr (F.ob X) (F.ob Y)) x

theorem arr_pairT [F.StrictAdd] {f g : C.Arr} (h : f.src = g.src) :
    F.arr (f.pair g) = (F.arr f).pair (F.arr g) := by
  unfold Arr.pair
  rw [arr_addT F (f := Arr.comp (f.tgt.inl g.tgt) f) (g := Arr.comp (f.tgt.inr g.tgt) g) ⟨h, rfl⟩,
    arr_compT F rfl, arr_compT F rfl, arr_inlT, arr_inrT, F.tgt_arr, F.tgt_arr]

theorem arr_copairT [F.StrictAdd] {f g : C.Arr} (h : f.tgt = g.tgt) :
    F.arr (f.copair g) = (F.arr f).copair (F.arr g) := by
  unfold Arr.copair
  rw [arr_addT F (f := Arr.comp f (f.src.fst g.src)) (g := Arr.comp g (f.src.snd g.src)) ⟨rfl, h⟩,
    arr_compT F rfl, arr_compT F rfl, arr_fstT, arr_sndT, F.src_arr, F.src_arr]

theorem arr_plusT [F.StrictAdd] (f g : C.Arr) :
    F.arr (HasPlus.plus f g) = HasPlus.plus (F.arr f) (F.arr g) := by
  rw [arr_plus_def, arr_pairT F (f := Arr.comp f (f.src.fst g.src)) (g := Arr.comp g (f.src.snd g.src)) rfl,
    arr_compT F rfl, arr_compT F rfl, arr_fstT, arr_sndT, arr_plus_def, F.src_arr, F.src_arr]

omit [F.Total] in
theorem ob_oneT [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul] : F.ob 1 = 1 := by
  have h := F.splits.unit_on
  rw [show F.splits.unit = 1 from Map.StrictMul.unit_one (F := F)] at h
  exact h.src.symm.trans src_one

theorem ob_mulT [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul] (X Y : C.Ob) :
    F.ob (X * Y) = F.ob X * F.ob Y := by
  have h := F.splits.split_on X Y
  rw [show F.splits.split X Y = (F.ob X * F.ob Y).id from
    Map.StrictMul.split_id (F := F) X Y (dom_all F X) (dom_all F Y)] at h
  exact h.src.symm

theorem arr_mulT [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul] (f g : C.Arr) :
    F.arr (f * g) = F.arr f * F.arr g := by
  have h := Map.Sym.natural (F := F) f g (dom_all F f.src) (dom_all F f.tgt) (dom_all F g.src) (dom_all F g.tgt)
  change Arr.comp (F.arr f * F.arr g) (F.split f.src g.src) =
    Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g)) at h
  rw [show F.split f.src g.src = (F.ob f.src * F.ob g.src).id from
        Map.StrictMul.split_id (F := F) f.src g.src (dom_all F f.src) (dom_all F g.src),
      show F.split f.tgt g.tgt = (F.ob f.tgt * F.ob g.tgt).id from
        Map.StrictMul.split_id (F := F) f.tgt g.tgt (dom_all F f.tgt) (dom_all F g.tgt),
      Arr.comp_id (by rw [src_mul, F.src_arr, F.src_arr]),
      Arr.id_comp (by rw [F.tgt_arr, tgt_mul, ob_mulT])] at h
  exact h.symm

theorem cut_fullT [F.PP] (X : C.Ob) : F.cut X.full = (F.ob X).full :=
  Map.PP.full X (dom_all F X)

theorem cut_mapT [F.PP] {f : C.Arr} {U : C.Cut} (hu : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  Map.PP.map f U (dom_all F f.src) (dom_all F f.tgt) hu

theorem cut_comapT [F.PP] {f : C.Arr} {U : C.Cut} (hu : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  Map.PP.comap f U (dom_all F f.src) (dom_all F f.tgt) hu

omit [F.Total] in
theorem cut_botT [F.PP] : F.cut ⊥ = ⊥ :=
  Map.PP.bot (F := F)

theorem cut_imT [F.PP] (f : C.Arr) : F.cut f.im = (F.arr f).im := by
  rw [Arr.im, cut_mapT F le_rfl, cut_fullT, ← F.src_arr]
  rfl

theorem cut_kerT [F.PP] (f : C.Arr) : F.cut f.ker = (F.arr f).ker := by
  rw [Arr.ker, cut_comapT F bot_le, cut_botT F]
  rfl

theorem cut_graphT [F.StrictAdd] [F.PP] (f : C.Arr) :
    F.cut f.graph = (F.arr f).graph := by
  rw [Arr.graph, Arr.graph, cut_imT, arr_pairT F (f := f.src.id) (g := f) rfl, arr_idT, F.src_arr]

omit [F.Total] in
theorem cut_mono [F.PP] {U V : C.Cut} (h : U ≤ V) : F.cut U ≤ F.cut V := by
  have he : U ⊔ V = V := sup_eq_right.mpr h
  have := congrArg F.cut he
  rw [show F.cut (U ⊔ V) = F.cut U ⊔ F.cut V from Map.PP.sup (F := F) U V] at this
  exact le_sup_left.trans_eq this

theorem mono_arrT [F.PP] {f : C.Arr} (hf : f.Mono) : (F.arr f).Mono := by
  change (F.arr f).ker = ⊥
  rw [← cut_kerT, mono_ker_bot hf, cut_botT F]

theorem epi_arrT [F.PP] {f : C.Arr} (hf : f.Epi) : (F.arr f).Epi := by
  change (F.arr f).im = (F.arr f).tgt.full
  rw [← cut_imT, epi_im_full hf, cut_fullT, F.tgt_arr]

theorem full_ob_zero [F.StrictAdd] [F.PP] : (F.ob 0).full = ⊥ := by
  rw [← cut_fullT F 0, Ob.full_zero, cut_botT F]

end MapHelpers

end Conjectures.Bsd.ClosureC07KernelAux
