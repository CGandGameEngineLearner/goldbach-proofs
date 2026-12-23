import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

/-! Task L-bsd-closure-p15-rf-radial-laws-reflect.
Each radial law of the source is an equation between parallel arrows (by source validity), so the
faithful field Map.Faithful.inj reduces it to the image equation, which is the target law after
Map.arr_idT, Map.arr_compT and the helper arr_zero (a total map sends zero arrows to zero arrows,
from Map.arr_addT, Arr.add_zero_arr and Arr.add_apply). -/

namespace ClosureP15RfRadialLawsReflectAux

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet in
/-- A total map sends zero arrows to zero arrows. -/
theorem arr_zero {C D : Sheet} (φ : C.Map D) [φ.Total] (A B : C.Ob) :
    φ.arr (A.zero B) = (φ.ob A).zero (φ.ob B) := by
  have h0 : A.zero B + A.zero B = A.zero B := Arr.add_zero_arr (A.zero B) A B
  have h1 : φ.arr (A.zero B + A.zero B) = φ.arr (A.zero B) + φ.arr (A.zero B) :=
    Map.arr_addT φ (A.zero B) (A.zero B) ⟨rfl, rfl⟩
  rw [h0] at h1
  refine Arr.ext (φ.src_arr _) (φ.tgt_arr _) (fun x => ?_)
  have h2 := Arr.congr_apply h1 x
  rw [Arr.add_apply (Arr.Par.refl _) x] at h2
  rw [Ob.zero_apply]
  exact left_eq_add.mp h2

end ClosureP15RfRadialLawsReflectAux

theorem Conjectures.Bsd.ClosureP15RfRadialLawsReflect : (∀ (C D : Conjectures.Bsd.SeedC03.Sheet)
  (φ : C.Map D) [φ.Total] [φ.Faithful]
  (P : Conjectures.Bsd.SeedC04.GoodSet) (X : C.Radial),
  X.Valid → (φ.table X).RadialLaws P → X.RadialLaws P) := by
  intro C D φ hT hF P X hX hL
  have dom : ∀ A : C.Ob, φ.Dom A := fun A =>
    Conjectures.Bsd.SeedC03.Sheet.Map.Total.all (F := φ) A
  have inj : ∀ {f g : C.Arr}, f.Par g → φ.arr f = φ.arr g → f = g := fun {f g} hp he =>
    Conjectures.Bsd.SeedC03.Sheet.Map.Faithful.inj (F := φ) hp (dom _) (dom _) he
  have on := fun (p : Nat.Primes) (u v : ℝ) =>
    Conjectures.Bsd.SeedC03.Sheet.Table.Valid.rad hX p u v
  refine ⟨hX, ?_, ?_, ?_, ?_⟩
  · intro p u v h
    apply inj
    · exact on p u v
    · rw [ClosureP15RfRadialLawsReflectAux.arr_zero φ (X.obj u) (X.obj v)]
      exact hL.rad_zero h
  · intro p hp u
    apply inj
    · exact on p u u
    · rw [Conjectures.Bsd.SeedC03.Sheet.Map.arr_idT φ (X.obj u)]
      exact hL.rad_self hp u
  · intro p u v w hu hv
    apply inj
    · exact ⟨(on p u v).src.trans (on p u w).src.symm, (on p v w).tgt.trans (on p u w).tgt.symm⟩
    · rw [Conjectures.Bsd.SeedC03.Sheet.Map.arr_compT φ _ _
        ((on p u v).tgt.trans (on p v w).src.symm)]
      exact hL.rad_comp p hu hv
  · intro p q u v v' w h
    apply inj
    · exact ⟨(on p u v).src.trans (on q u v').src.symm,
        (on q v w).tgt.trans (on p v' w).tgt.symm⟩
    · rw [Conjectures.Bsd.SeedC03.Sheet.Map.arr_compT φ _ _
          ((on p u v).tgt.trans (on q v w).src.symm),
        Conjectures.Bsd.SeedC03.Sheet.Map.arr_compT φ _ _
          ((on q u v').tgt.trans (on p v' w).src.symm)]
      exact hL.rad_comm p q h
