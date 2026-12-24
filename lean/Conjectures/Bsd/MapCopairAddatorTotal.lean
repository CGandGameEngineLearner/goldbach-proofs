import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

/- Source of statement: OpenAI, openai/math (Apache-2.0), RADCOM
   Cat/Maps/Link.lean and Cat/Maps/TotalTensor.lean.
   We prove the expanded identity from the exported pair formula and
   functoriality of sums and compositions in ClosureExportRadcomC04Exact3. -/

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet

private theorem reduce_pair {D : Sheet} (a b i j : D.Arr) (ht : a.tgt = b.tgt)
    (hi : i.tgt = a.src) (hj : j.tgt = b.src) (hs : i.src = j.src) :
    Arr.comp (a.copair b) (i.pair j) = Arr.comp a i + Arr.comp b j := by
  have hp : (Arr.comp a (a.src.fst b.src)).Par (Arr.comp b (a.src.snd b.src)) :=
    ⟨rfl, ht⟩
  have hq : (Arr.comp a i).Par (Arr.comp b j) := ⟨hs, ht⟩
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Arr.comp_apply, Arr.copair, Arr.add_apply hp, Arr.add_apply hq]
  simp only [Arr.comp_apply]
  rw [Arr.pair_apply hs, ← hi, ← hj, Ob.fst_zip, Ob.snd_zip,
    Ob.id_apply (i.apply_mem x), Ob.id_apply (j.apply_mem x)]

theorem Conjectures.Bsd.MapCopairAddatorTotal : (∀ {C D : Conjectures.Bsd.SeedC03.Sheet} (F : C.Map D) [F.Total] {f g : C.Arr} (h : f.tgt = g.tgt), Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((F.arr f).copair (F.arr g)) ((F.arr (f.src.fst g.src)).pair (F.arr (f.src.snd g.src))) = F.arr (f.copair g)) := by
  intro C D F inst f g h
  have ht : (F.arr f).tgt = (F.arr g).tgt := by rw [F.tgt_arr, F.tgt_arr, h]
  have hi : (F.arr (f.src.fst g.src)).tgt = (F.arr f).src := by
    rw [F.tgt_arr, F.src_arr, Ob.tgt_fst]
  have hj : (F.arr (f.src.snd g.src)).tgt = (F.arr g).src := by
    rw [F.tgt_arr, F.src_arr, Ob.tgt_snd]
  have hs : (F.arr (f.src.fst g.src)).src = (F.arr (f.src.snd g.src)).src := by
    rw [F.src_arr, F.src_arr, Ob.src_fst, Ob.src_snd]
  have hp : (Arr.comp f (f.src.fst g.src)).Par (Arr.comp g (f.src.snd g.src)) :=
    ⟨rfl, h⟩
  rw [reduce_pair _ _ _ _ ht hi hj hs, Arr.copair, F.arr_addT _ _ hp,
    F.arr_compT f _ (Ob.tgt_fst f.src g.src), F.arr_compT g _ (Ob.tgt_snd f.src g.src)]
