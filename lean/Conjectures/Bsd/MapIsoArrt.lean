import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

/- Source of the statement: OpenAI, openai/math (Apache-2.0), 25d68c071b,
OAI/NumberTheory/BSD/RADCOM/Cat/Maps/Total.lean, iso_arrT.
The construction below uses an admissible swapped graph and transports the two
inverse equations. The graph criterion is from the exported Sheet API. -/
open Conjectures.Bsd.SeedC03.Sheet

theorem Conjectures.Bsd.MapIsoArrt : (∀ {C D : Conjectures.Bsd.SeedC03.Sheet} (F : C.Map D) [F.Total] {f : C.Arr} (i : f.Iso), (F.arr f).Iso) := by
  intro C D F _ f i
  have pre (y : C.El) : ∃ x ∈ f.src.full, f x = f.tgt.id y :=
    i.epi.surj (f.tgt.id_mem y)
  choose u hu he using pre
  have uniq (y x : C.El) (hx : x ∈ f.src.full) (e : f x = f.tgt.id y) : u y = x :=
    i.mono.inj (hu y) hx ((he y).trans e.symm)
  let v : C.El →+ C.El := {
    toFun := u
    map_zero' := uniq 0 0 (Cut.zero_mem _) (by simp)
    map_add' := fun y z => uniq _ _ (Cut.add_mem _ (hu y) (hu z))
      (by rw [map_add, he, he, map_add])
  }
  have vl (x : C.El) : v (f x) = f.src.id x :=
    uniq _ _ (f.src.id_mem x) (by rw [Arr.apply_id (f := f) rfl, Ob.id_apply (f.apply_mem x)])
  have good : v ∈ C.arrows f.tgt f.src := by
    refine C.graph_rule _ _ _ ?_ hu ?_
    · intro y
      exact uniq _ _ (hu y) ((he y).trans (Ob.id_apply (f.tgt.id_mem y)).symm)
    · have eq : (C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp v) =
          (f.pair f.src.id).im.sg := by
        ext z
        change (∃ y ∈ f.tgt.full, f.tgt.zip f.src y (v y) = z) ↔
          (∃ x ∈ f.src.full, f.pair f.src.id x = z)
        have pair (x : C.El) : f.pair f.src.id x = f.tgt.zip f.src (f x) (f.src.id x) :=
          Arr.pair_apply (f := f) (g := f.src.id) rfl x
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨u y, hu y, ?_⟩
          rw [pair, he, Ob.id_apply hy, Ob.id_apply (hu y)]
          rfl
        · rintro ⟨x, _, rfl⟩
          exact ⟨f x, f.apply_mem x, by rw [vl, pair]⟩
      rw [eq]
      exact (f.pair f.src.id).im.adm
  let g : C.Arr := ⟨f.tgt, f.src, v, good⟩
  have left : g.comp f = f.src.id := Arr.extA _ _ rfl rfl vl
  have right : f.comp g = f.tgt.id := Arr.extA _ _ rfl rfl he
  refine ⟨Arr.mono_of_left_inv (g := F.arr g) ?_, Arr.epi_of_right_inv (g := F.arr g) ?_⟩
  · rw [← F.arr_compT g f rfl, left, F.arr_idT, F.src_arr]
  · rw [← F.arr_compT f g rfl, right, F.arr_idT, F.tgt_arr]
