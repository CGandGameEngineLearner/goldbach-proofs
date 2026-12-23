import Conjectures.Bsd.ClosureExportRadcomC04Exact3

/-!
Source: openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), lean/OAI/NumberTheory/BSD/RADCOM/C04/Slot/LawMap.lean,
blob a7b8c55f370e6e17a3996129977976a9132ab961 lines 30--31,
Sheet.Table.RadialLaws.map. Here the proof uses the accepted concrete
radial laws and the total map preservation interfaces.
-/

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04

private theorem mapZeroTotal {C D : Sheet} (φ : C.Map D) [φ.Total]
    (A B : C.Ob) : φ.arr (A.zero B) = (φ.ob A).zero (φ.ob B) := by
  let z := A.zero B
  have hz : z+z=z := by
    apply Arr.extA _ _ (by rfl) (by rfl)
    intro a
    rw [Arr.add_apply (Arr.Par.refl z)]
    change (A.zero B) a + (A.zero B) a = (A.zero B) a
    rw [Ob.zero_apply, zero_add]
  have h : φ.arr z+φ.arr z=φ.arr z := by
    rw [← φ.arr_addT z z (Arr.Par.refl z), hz]
  apply Arr.extA
  · exact φ.src_arr z
  · exact φ.tgt_arr z
  · intro a
    have ha := Arr.congr_apply h a
    rw [Arr.add_apply (Arr.Par.refl (φ.arr z))] at ha
    rw [Ob.zero_apply]
    exact add_left_cancel (show (φ.arr z) a+(φ.arr z) a=(φ.arr z) a+0 by simpa using ha)

theorem Conjectures.Bsd.ClosureP15RfRadialLawsMap : (∀ (C D : Conjectures.Bsd.SeedC03.Sheet)
  (φ : C.Map D) [φ.Total] (P : Conjectures.Bsd.SeedC04.GoodSet)
  (X : C.Radial), X.RadialLaws P → (φ.table X).RadialLaws P) := by
  intro C D φ _ P X h
  constructor
  · intro e
    have he := h.valid e
    exact ⟨(φ.src_arr (X.arr e)).trans (congrArg φ.ob he.src),
      (φ.tgt_arr (X.arr e)).trans (congrArg φ.ob he.tgt)⟩
  · intro p u v hv
    change φ.arr (X.rad p u v) = (φ.ob (X.obj u)).zero (φ.ob (X.obj v))
    rw [h.rad_zero hv, mapZeroTotal φ]
  · intro p hp u
    change φ.arr (X.rad p u u) = (φ.ob (X.obj u)).id
    rw [h.rad_self hp, φ.arr_idT]
  · intro p u v w hu hv
    change Arr.comp (φ.arr (X.rad p v w)) (φ.arr (X.rad p u v)) =
      φ.arr (X.rad p u w)
    rw [← φ.arr_compT _ _ ((h.valid.rad p u v).tgt.trans (h.valid.rad p v w).src.symm),
      h.rad_comp p hu hv]
  · intro p q u v v' w hv
    change Arr.comp (φ.arr (X.rad q v w)) (φ.arr (X.rad p u v)) =
      Arr.comp (φ.arr (X.rad p v' w)) (φ.arr (X.rad q u v'))
    rw [← φ.arr_compT _ _ ((h.valid.rad p u v).tgt.trans (h.valid.rad q v w).src.symm),
      ← φ.arr_compT _ _ ((h.valid.rad q u v').tgt.trans (h.valid.rad p v' w).src.symm),
      h.rad_comm p q hv]
