import Mathlib
import Conjectures.Bsd.ClosureExportRadcomP07P13Sig

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC10C13c

/- The tensor-dependent inverse lemmas cannot be used for a mere linear
   sheet. We construct the inverse by its graph as in ClosureP15RfLocalIso,
   and identify it with the specified unique choice. -/
private theorem pickShape {C : Sheet} (X Y : C.Ob) (P : C.Arr → Prop) :
    (Arr.pick X Y P).On X Y := by
  unfold Arr.pick
  split
  · rename_i h
    exact h.exists.choose_spec.1
  · exact ⟨rfl, rfl⟩

private theorem invShape {C : Sheet} (f : C.Arr) : f.inv.On f.tgt f.src :=
  pickShape f.tgt f.src (fun i => f.comp i = f.tgt.id)

private theorem invData {C : Sheet} {a : C.Arr} (ha : a.Iso) :
    a.comp a.inv = a.tgt.id ∧ a.inv.Iso := by
  have ex (x : C.El) := ha.2.surj (a.tgt.id_mem x)
  choose g hg he using ex

  let b : C.El →+ C.El := {
    toFun := g
    map_zero' := by
      apply ha.1.inj (hg _) (Cut.zero_mem _)
      rw [he, map_zero, map_zero]
    map_add' := by
      intro x y
      apply ha.1.inj (hg _) (Cut.add_mem _ (hg _) (hg _))
      rw [he, map_add, map_add, he, he]
  }
  have left (x : C.El) : g (a x) = a.src.id x := by
    apply ha.1.inj (hg _) (a.src.id_mem x)
    rw [he, Ob.id_apply (a.apply_mem x), Arr.apply_id (f := a) rfl]
  have good : b ∈ C.arrows a.tgt a.src := by
    refine C.graph_rule a.tgt a.src b ?_ hg ?_
    · intro x
      change g (a.tgt.id x) = g x
      ·
        apply ha.1.inj (hg _) (hg _)
        rw [he, he, Ob.id_apply (a.tgt.id_mem x)]
    · have eq : (C.fiber a.tgt).map
          (C.inl a.tgt a.src + (C.inr a.tgt a.src).comp b) = (a.pair a.src.id).im.sg := by
        ext t
        change (∃ x ∈ a.tgt.full, a.tgt.zip a.src x (g x) = t) ↔ t ∈ (a.pair a.src.id).im
        rw [Arr.mem_im]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨g x, hg x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, he, Ob.id_apply hx,
            Ob.id_apply (hg x), Ob.tgt_id]
        · rintro ⟨x, hx, rfl⟩
          refine ⟨a x, a.apply_mem x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, Ob.tgt_id, left]
      rw [eq]
      exact (a.pair a.src.id).im.adm
  let i : C.Arr := ⟨a.tgt, a.src, b, good⟩
  have li : Arr.comp i a = a.src.id := Arr.extA _ _ rfl rfl left
  have ri : Arr.comp a i = a.tgt.id := Arr.extA _ _ rfl rfl he
  have uq : ∃! g : C.Arr, g.On a.tgt a.src ∧ a.comp g = a.tgt.id := by
    refine ⟨i, ⟨⟨rfl, rfl⟩, ri⟩, ?_⟩
    intro g h
    exact ha.mono.cancel h.1.tgt rfl (h.2.trans ri.symm)
  have ei : a.inv = i := by
    change Arr.pick a.tgt a.src (fun j => a.comp j = a.tgt.id) = i
    unfold Arr.pick
    rw [dite_eq_left uq]
    exact uq.unique uq.exists.choose_spec ⟨⟨rfl,rfl⟩,ri⟩
  rw [ei]
  exact ⟨ri, Arr.mono_of_left_inv (f := i) (g := a) ri,
    Arr.epi_of_right_inv (f := i) (g := a) li⟩

private theorem reverseGridSquare {C : Sheet} {X Y : C.Ob} {f : C.Arr}
    (hf : f.On Y X) (hi : f.Iso) {a : X.End} {b : Y.End}
    (h : a.arr.comp f = f.comp b.arr) :
    b.arr.comp f.inv = f.inv.comp a.arr := by
  apply hi.mono.cancel
  · rw [Arr.tgt_comp, b.on.tgt, hf.src]
  · rw [Arr.tgt_comp, (invShape f).tgt]
  rw [← Arr.comp_assoc, ← h, Arr.comp_assoc, (invData hi).1, ← Arr.comp_assoc,
    (invData hi).1, hf.tgt, a.arr_comp_id, a.id_comp_arr]

private theorem joinGridSquares {C : Sheet} {f l a b c : C.Arr}
    (h : a.comp f = f.comp b) (k : b.comp l = l.comp c) :
    a.comp (f.comp l) = (f.comp l).comp c := by
  rw [← Arr.comp_assoc, h, Arr.comp_assoc, k, Arr.comp_assoc]


theorem Conjectures.Bsd.ClosureP07GridReindexService : (∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Linear Conjectures.Bsd.SeedC03.KB] (Γ : Type) [AddCommGroup Γ], Conjectures.Bsd.P07P13Sig.GridReindexService C Γ) := by
  intro C _ Γ _
  constructor
  · intro X I L g
    refine ⟨⟨rfl,rfl⟩, X.iso_id, ?_, ?_⟩
    · intro a
      rw [Ob.Hom.arr_comp_id, Ob.Hom.id_comp_arr]
      rfl
    · intro u
      rw [Ob.Hom.arr_comp_id, Ob.Hom.id_comp_arr]
      rfl
  · intro X Y Z I L J M K N g h k e b d c f l r s
    refine ⟨r.on.comp s.on, r.iso.comp s.iso (s.on.tgt.trans r.on.src.symm), ?_, ?_⟩
    · intro a
      exact joinGridSquares (r.σ a) (s.σ (fun i => a (e i)))
    · intro u
      exact joinGridSquares (r.B (fun w => u (c w.1, fun i => w.2 (d i)))) (s.B u)
  · intro X Y I L J M g h e b f r
    refine ⟨⟨(invShape f).src.trans r.on.tgt, (invShape f).tgt.trans r.on.src⟩,
      (invData r.iso).2, ?_, ?_⟩
    · intro a
      have q := reverseGridSquare r.on r.iso (r.σ (fun i => a (e.symm i)))
      simpa only [Equiv.symm_apply_apply] using q
    · intro u
      have q := reverseGridSquare r.on r.iso
        (r.B (fun w => u (b.symm w.1, fun i => w.2 (e.symm i))))
      simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Prod.mk.eta] using q
  · intro X I L g h r
    apply Grid.ext
    · intro u
      apply Ob.Hom.ext
      simpa only [Ob.Hom.arr_comp_id, Ob.Hom.id_comp_arr, Equiv.refl_apply, Prod.mk.eta] using r.B u
    · intro a
      apply Ob.Hom.ext
      simpa only [Ob.Hom.arr_comp_id, Ob.Hom.id_comp_arr, Equiv.refl_apply] using r.σ a
