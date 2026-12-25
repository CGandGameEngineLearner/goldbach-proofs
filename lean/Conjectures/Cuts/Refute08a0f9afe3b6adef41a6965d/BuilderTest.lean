import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

/-!
SPDX-License-Identifier: Apache-2.0
Ported from github.com/openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2
Source file: OAI/NumberTheory/BSD/RADCOM/Cat/Builder/Test.lean
-/

/-!
# Tests and covers

Test an arrow against a cut and a pair of wires: if we use inputs
from this cut, does its composition with the first wire agree with
the second wire? If the first wire covers the domain, this test
determines the arrow if it exists. Existence only needs a kernel
inclusion.
-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

open Sheet Ob Arr
variable {C : Sheet} {f g a b : C.Arr} {U V : C.Cut} {X : C.Ob}


private theorem local_pair_apply {C : Sheet} {f g : C.Arr} (h : f.src = g.src) (x : C.El) :
    (f.pair g) x = f.tgt.zip g.tgt (f x) (g x) := by
  have hp : Arr.Par ((f.tgt.inl g.tgt).comp f) ((f.tgt.inr g.tgt).comp g) := ⟨h, rfl⟩
  rw [Arr.pair, Arr.add_apply hp, Arr.comp_apply, Arr.comp_apply]
  rfl

private theorem local_fst_comp_pair {C : Sheet} (f g : C.Arr) :
    (f.tgt.fst g.tgt).comp (f.pair g) = f := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, Arr.pair]
  change (f.tgt.fst g.tgt) ((f.tgt.inl g.tgt) (f x) +
    (f.tgt.plus g.tgt).id ((f.tgt.inr g.tgt) (g (f.src.id x)))) = f x
  have hmem : (f.tgt.inr g.tgt).run (g.run (f.src.id.run x)) ∈ (f.tgt.plus g.tgt).full := (f.tgt.inr g.tgt).apply_mem _
  rw [Ob.id_apply hmem]
  change (f.tgt.fst g.tgt) (f.tgt.zip g.tgt (f x) (g (f.src.id x))) = f x
  rw [Ob.fst_zip, Ob.id_apply (f.apply_mem x)]

private theorem local_mem_graph_apply {C : Sheet} (f : C.Arr) (x : C.El) :
    f.src.zip f.tgt (f.src.id x) (f x) ∈ f.graph := by
  refine ⟨f.src.id x, f.src.id_mem x, ?_⟩
  rw [local_pair_apply (f := f.src.id) (g := f) rfl, Ob.id_apply (f.src.id_mem x), Arr.apply_id (f := f) rfl]; rfl

private theorem local_graph_total {C : Sheet} (f : C.Arr) :
    (f.src.fst f.tgt).map f.graph = f.src.full := by
  apply le_antisymm (Arr.map_le_full _ _)
  intro x hx
  refine ⟨f.src.zip f.tgt x (f x), ?_, by rw [Ob.fst_zip, Ob.id_apply (X := f.src) hx]⟩
  have h1 := local_mem_graph_apply f x
  have hx' : x ∈ f.src.full := hx
  rwa [Ob.id_apply hx'] at h1


private theorem local_isGraph_exists_arr {C : Sheet} {X Y : C.Ob} {U : C.Cut}
    (hu : U ≤ (HasPlus.plus X Y).full)
    (htot : (X.fst Y).map U = X.full)
    (hsingle : (X.inr Y).comap U = ⊥) :
    ∃ f : C.Arr, Arr.On f X Y ∧ f.graph = U := by
  have hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    intro x hx
    have : x ∈ (X.fst Y).map U := htot.symm ▸ hx
    obtain ⟨z, hz, rfl⟩ := this
    have hzip : X.zip Y (X.fst Y z) (X.snd Y z) ∈ U := by
      have huz : X.zip Y (X.fst Y z) (X.snd Y z) = z := by
        change (X.inl Y) ((X.fst Y) z) + (X.inr Y) ((X.snd Y) z) = z
        exact (C.pair_fst_snd X Y z).trans (C.pr_self (C.plus X Y) (hu hz))
      rw [huz]; exact hz
    refine ⟨X.snd Y z, ⟨Ob.snd_mem (X := X) (Y := Y) z, hzip⟩, ?_⟩
    rintro y ⟨hy, hzip'⟩
    have hsub := U.sg.sub_mem hzip' hzip
    have hsub' : X.inr Y (y - X.snd Y z) ∈ U := by
      have : X.zip Y (X.fst Y z) y - X.zip Y (X.fst Y z) (X.snd Y z) = X.inr Y (y - X.snd Y z) := by
        change ((X.inl Y) ((X.fst Y) z) + (X.inr Y) y) - ((X.inl Y) ((X.fst Y) z) + (X.inr Y) ((X.snd Y) z)) = (X.inr Y) (y - (X.snd Y) z); rw [add_sub_add_left_eq_sub, ← map_sub]
      rwa [this] at hsub
    have hmem : y - X.snd Y z ∈ (X.inr Y).comap U :=
      ⟨Y.full.sg.sub_mem hy (Ob.snd_mem (X := X) (Y := Y) z), hsub'⟩
    rw [hsingle, Sheet.Cut.mem_bot, sub_eq_zero] at hmem
    exact hmem
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [Ob.zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq Y.full.sg.zero_mem (by rw [Ob.zip_zero_zero]; exact U.sg.zero_mem)
    map_add' := fun x x' => uniq (Y.full.sg.add_mem (mem x) (mem x')) (by
      rw [Ob.zip_add]; exact U.sg.add_mem (zipval x) (zipval x'))
  }
  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro x; exact uniq (x := X.id x) (mem x) (by rw [Ob.zip_id_left]; exact zipval x)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip Y x (val x) = z) ↔ z ∈ U
        constructor
        · rintro ⟨x, _, rfl⟩; exact zipval x
        · intro hz
          have huz : X.zip Y (X.fst Y z) (X.snd Y z) = z := by
            change (X.inl Y) ((X.fst Y) z) + (X.inr Y) ((X.snd Y) z) = z
            exact (C.pair_fst_snd X Y z).trans (C.pr_self (C.plus X Y) (hu hz))
          refine ⟨X.fst Y z, Ob.fst_mem (X := X) (Y := Y) z, ?_⟩
          rw [uniq (Ob.snd_mem (X := X) (Y := Y) z) (huz.symm ▸ hz), huz]
      rw [e]; exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : Arr.On f X Y := ⟨rfl, rfl⟩
  refine ⟨f, hf, ?_⟩
  apply Sheet.Cut.sg_injective; ext z; constructor
  · rintro ⟨x, _, rfl⟩
    rw [local_pair_apply (f := f.src.id) (g := f) rfl]
    change X.zip Y (X.id x) (val x) ∈ U
    rw [Ob.zip_id_left]; exact zipval x
  · intro hz
    have huz : X.zip Y (X.fst Y z) (X.snd Y z) = z := by
      change (X.inl Y) ((X.fst Y) z) + (X.inr Y) ((X.snd Y) z) = z
      exact (C.pair_fst_snd X Y z).trans (C.pr_self (C.plus X Y) (hu hz))
    have hv : val (X.fst Y z) = X.snd Y z := uniq (Ob.snd_mem (X := X) (Y := Y) z) (huz.symm ▸ hz)
    refine ⟨X.fst Y z, Ob.fst_mem (X := X) (Y := Y) z, ?_⟩
    rw [local_pair_apply (f := f.src.id) (g := f) rfl]
    change X.zip Y (X.id (X.fst Y z)) (val (X.fst Y z)) = z
    rw [Ob.zip_id_left, hv, huz]


structure Test (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop where
  mid : a.src = b.src
  src : a.tgt = f.src
  tgt : b.tgt = f.tgt
  full : U ≤ a.src.full
  eq (x) : x ∈ U → f (a x) = b x

structure Cover (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop extends Test f U a b where
  surj : a.map U = f.src.full

theorem Test.graph (h : Test f U a b) : (a.pair b).map U ≤ f.graph := by
  rw [map_le_iff]
  intro x hx
  rw [local_pair_apply h.mid, h.src, h.tgt, ← h.eq x hx]
  have h0 := local_mem_graph_apply f (a x)
  rwa [Ob.id_apply (h.src ▸ a.apply_mem x)] at h0

theorem Test.ker (h : Test f U a b) : U ⊓ a.ker ≤ b.ker := by
  intro x hx
  rw [mem_ker, ← h.mid, ← h.eq x hx.1, (mem_ker.mp hx.2).2, map_zero]
  exact ⟨h.full hx.1,rfl⟩

namespace Cover
variable (h : Cover f U a b)
include h

theorem lift {y} (hy : y ∈ f.src.full) : ∃ x ∈ U, a x = y := by
  rw [← h.surj] at hy; exact hy

theorem ext (p : f.Par g) (e : ∀ x ∈ U, g (a x) = b x) : f = g := by
  refine Arr.ext_mem p ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.lift hy
  exact (h.eq x hx).trans (e x hx).symm

theorem unique (t : Test g U a b) : f = g :=
  h.ext ⟨h.src.symm.trans t.src,h.tgt.symm.trans t.tgt⟩ t.eq

theorem map (hv : V ≤ f.src.full) : f.map V = b.map (U ⊓ a.comap V) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := h.lift (hv hy)
    exact ⟨x, ⟨hx,h.full hx,hy⟩, (h.eq x hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨a x,hx.2.2,h.eq x hx.1⟩

theorem comap (V) : f.comap V = a.map (U ⊓ b.comap V) := by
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
theorem graph (f : C.Arr) : Cover f f.graph (f.src.fst f.tgt) (f.src.snd f.tgt) where
  mid := rfl
  src := rfl
  tgt := rfl
  full := f.graph_le_full
  eq _ hx := (mem_graph.mp hx).2
  surj := local_graph_total f

theorem self (f : C.Arr) : Cover f f.src.full f.src.id f where
  mid := rfl
  src := rfl
  tgt := rfl
  full := le_rfl
  eq _ _ := apply_id rfl _
  surj := im_id _

theorem exists_of_ker (mid : a.src = b.src) (hu : U ≤ a.src.full)
    (surj : a.map U = a.tgt.full) (ker : U ⊓ a.ker ≤ b.ker) :
    ∃ f, Cover f U a b := by
  have hg : ((a.pair b).map U ≤ (HasPlus.plus a.tgt b.tgt).full) ∧ ((a.tgt.fst b.tgt).map ((a.pair b).map U) = a.tgt.full) ∧ ((a.tgt.inr b.tgt).comap ((a.pair b).map U) = ⊥) := by
    refine ⟨map_le_full .., ?_, le_bot_iff.mp ?_⟩
    · rw [← Arr.map_comp, local_fst_comp_pair, surj]
    · intro y hy
      obtain ⟨hy, x,hx,e⟩ := mem_comap.mp hy
      have ea : a x = 0 := by have h1 := congrArg (a.tgt.fst b.tgt) e; rw [local_pair_apply mid, Ob.fst_zip, Ob.id_apply (a.apply_mem x), Ob.fst_inr_apply] at h1; exact h1
      change y ∈ b.tgt.full at hy
      have eb : b x = y := by have h2 := congrArg (a.tgt.snd b.tgt) e; rw [local_pair_apply mid, Ob.snd_zip, Ob.id_apply (b.apply_mem x), Ob.snd_inr_apply, Ob.id_apply hy] at h2; exact h2
      exact eb ▸ (mem_ker.mp (ker ⟨hx,hu hx,ea⟩)).2
  obtain ⟨f,hf,he⟩ := local_isGraph_exists_arr hg.1 hg.2.1 hg.2.2
  refine ⟨f, ⟨mid,hf.src.symm,hf.tgt.symm,hu,?_⟩, by rw [surj, hf.src]⟩
  intro x hx
  have hzmem : a.tgt.zip b.tgt (a x) (b x) ∈ f.graph := by rw [he]; exact ⟨x, hx, local_pair_apply mid x⟩
  obtain ⟨u, _, hu2⟩ := hzmem
  rw [local_pair_apply (f := f.src.id) (g := f) rfl] at hu2
  have h1 := congrArg (a.tgt.fst b.tgt) hu2
  have h2 := congrArg (a.tgt.snd b.tgt) hu2
  rw [hf.src, hf.tgt] at hu2 h1 h2
  simp only [Ob.tgt_id, Ob.fst_zip, Ob.snd_zip, Ob.id_apply (a.apply_mem x), Ob.id_apply (b.apply_mem x)] at h1 h2
  rw [Ob.id_apply (X := b.tgt) (hf.tgt ▸ f.apply_mem u)] at h2
  rw [← h1, Arr.apply_id (f := f) hf.src, Arr.apply_id (f := f) hf.src, h2]

end Cover

end Conjectures.Bsd.SeedC03.Builder
