import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

/-!
Task L-bsd-closure-p15-rf-raw-laws-map-core.
The two radial law fields are the given premises. The other six fields are the
source laws pushed through the total map: arr_compT and arr_idT of C04Exact3
carry composites and identities, src_arr and tgt_arr carry the endpoints, and a
small zero-arrow lemma (from arr_addT and the C06Ext7 arrow API: Arr.ext,
Arr.add_zero_arr, Arr.add_apply, Ob.zero_apply) carries zero arrows.
-/

namespace ClosureP15RfRawLawsMapCoreAux

/-- A total map sends zero arrows to zero arrows. -/
theorem arr_zeroT {C D : Conjectures.Bsd.SeedC03.Sheet} (F : C.Map D) [F.Total]
    (X Y : C.Ob) : F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  refine Conjectures.Bsd.SeedC03.Sheet.Arr.ext (by rw [F.src_arr]; rfl)
    (by rw [F.tgt_arr]; rfl) (fun x => ?_)
  have h := Conjectures.Bsd.SeedC03.Sheet.Arr.congr_apply
    (F.arr_addT (X.zero Y) (X.zero Y)
      (Conjectures.Bsd.SeedC03.Sheet.Arr.Par.refl (X.zero Y))) x
  rw [Conjectures.Bsd.SeedC03.Sheet.Arr.add_zero_arr,
    Conjectures.Bsd.SeedC03.Sheet.Arr.add_apply
      (Conjectures.Bsd.SeedC03.Sheet.Arr.Par.refl (F.arr (X.zero Y))) x] at h
  rw [Conjectures.Bsd.SeedC03.Sheet.Ob.zero_apply]
  have h2 : (F.arr (X.zero Y)).run x + (F.arr (X.zero Y)).run x
      = 0 + (F.arr (X.zero Y)).run x := by
    rw [zero_add]; exact h.symm
  exact add_right_cancel h2

/-- A map carries endpoints of arrows. -/
theorem on_map {C D : Conjectures.Bsd.SeedC03.Sheet} (F : C.Map D) {f : C.Arr}
    {A B : C.Ob} (h : Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B) :
    Conjectures.Bsd.SeedC03.Sheet.Arr.On (F.arr f) (F.ob A) (F.ob B) :=
  ⟨(F.src_arr f).trans (congrArg F.ob h.src), (F.tgt_arr f).trans (congrArg F.ob h.tgt)⟩

/-- A total map carries a commuting square of composable arrows. -/
theorem comp_map {C D : Conjectures.Bsd.SeedC03.Sheet} (F : C.Map D) [F.Total]
    {g f g' f' : C.Arr} {Y Y' : C.Ob}
    (h : Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f
      = Conjectures.Bsd.SeedC03.Sheet.Arr.comp g' f')
    (hf : f.tgt = Y) (hg : g.src = Y) (hf' : f'.tgt = Y') (hg' : g'.src = Y') :
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp (F.arr g) (F.arr f)
      = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (F.arr g') (F.arr f') :=
  (F.arr_compT g f (hf.trans hg.symm)).symm.trans
    ((congrArg F.arr h).trans (F.arr_compT g' f' (hf'.trans hg'.symm)))

/-- A total map carries a composition identity of composable arrows. -/
theorem comp_map1 {C D : Conjectures.Bsd.SeedC03.Sheet} (F : C.Map D) [F.Total]
    {g f k : C.Arr} {Y : C.Ob}
    (h : Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = k)
    (hf : f.tgt = Y) (hg : g.src = Y) :
    Conjectures.Bsd.SeedC03.Sheet.Arr.comp (F.arr g) (F.arr f) = F.arr k :=
  (F.arr_compT g f (hf.trans hg.symm)).symm.trans (congrArg F.arr h)

end ClosureP15RfRawLawsMapCoreAux

theorem Conjectures.Bsd.ClosureP15RfRawLawsMapCore : (∀ (C D : Conjectures.Bsd.SeedC03.Sheet)
  (φ : C.Map D) [φ.Total] (P : Conjectures.Bsd.SeedC04.GoodSet)
  (X : C.RF), X.RFLaws P →
  (φ.table X).tape.RadialLaws P →
  (∀ B : Conjectures.Bsd.SeedC04.Box, ((φ.table X).slot B).RadialLaws P) →
  (φ.table X).RFLaws P) := by
  intro C D φ _ P X hX ht hs
  refine ⟨ht, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    refine ⟨fun w => ?_, fun e => ?_⟩
    · have h := ClosureP15RfRawLawsMapCoreAux.on_map φ ((hX.eval_hom B).on w)
      exact h
    · have h := ClosureP15RfRawLawsMapCoreAux.comp_map φ ((hX.eval_hom B).comm e)
        (hX.tape_laws.valid e).tgt ((hX.eval_hom B).on _).src
        ((hX.eval_hom B).on _).tgt ((hX.slot_laws B).valid e).src
      exact h
  · intro B A
    refine ⟨fun w => ?_, fun e => ?_⟩
    · have h := ClosureP15RfRawLawsMapCoreAux.on_map φ ((hX.res_hom B A).on w)
      exact h
    · have h := ClosureP15RfRawLawsMapCoreAux.comp_map φ ((hX.res_hom B A).comm e)
        ((hX.slot_laws B).valid e).tgt ((hX.res_hom B A).on _).src
        ((hX.res_hom B A).on _).tgt ((hX.slot_laws A).valid e).src
      exact h
  · intro B A h w
    have h1 := (congrArg φ.arr (hX.res_zero h w)).trans
      (ClosureP15RfRawLawsMapCoreAux.arr_zeroT φ _ _)
    exact h1
  · intro B w
    have h1 := (congrArg φ.arr (hX.res_self B w)).trans (φ.arr_idT _)
    exact h1
  · intro B A E ha hd w
    have h1 := ClosureP15RfRawLawsMapCoreAux.comp_map1 φ (hX.res_comp ha hd w)
      ((hX.res_hom B A).on w).tgt ((hX.res_hom A E).on w).src
    exact h1
  · intro B A ha w
    have h1 := ClosureP15RfRawLawsMapCoreAux.comp_map1 φ (hX.res_eval ha w)
      ((hX.eval_hom B).on w).tgt ((hX.res_hom B A).on w).src
    exact h1
