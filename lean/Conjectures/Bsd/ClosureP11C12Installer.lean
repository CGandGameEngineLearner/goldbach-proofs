import Mathlib
import Conjectures.Bsd.ClosureExportRadcomP10P12Sig

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.P10P12Sig
open Filter

namespace RepeatedLimit

def identity (C : Sheet) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus := by intros;trivial
  dom_iso := by intros;trivial
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' := by intros;rfl
  arr_comp' := by intros;rfl

abbrev keepCuts (C : Sheet) : (identity C).PP where
  cut U := U
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf := by intros;rfl
  map := by intros;rfl
  comap := by intros;rfl

lemma free : ∃ H : Ultrafilter (ULift.{1} ℕ),FreeUl H := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  refine ⟨U.map ULift.up,⟨ULift.down,?_⟩⟩
  change Filter.map ULift.down ((U.map ULift.up) : Filter (ULift.{1} ℕ)) ≤ atTop
  rw [Ultrafilter.coe_map,Filter.map_map]
  change Filter.map id (U : Filter ℕ) ≤ atTop
  rw [Filter.map_id]
  exact Ultrafilter.of_le _

end RepeatedLimit
open RepeatedLimit

theorem Conjectures.Bsd.ClosureP11C12Installer : (Conjectures.Bsd.P10P12Sig.C12Installer) := by
  constructor
  intro up ι U fu V D len len' L pp shifted
  obtain ⟨H,fh⟩ := free
  let M : Joint H D D := ⟨identity _,identity _,Classical.choice
    (Sheet.UPTheory.exists_model H (fun _ => D.C))⟩
  let N : Joint (fubiniUl H (fun _ => U)) V D := ⟨L.mapC,L.mapG,Classical.choice
    (Sheet.UPTheory.exists_model _ (fun _ => V.C))⟩
  let keep : M.mapC.PP := keepCuts _
  let pick : N.mapC.PP := pp
  refine ⟨H,fh,D,M,keep,N,pick,?_,?_,?_⟩
  · exact ⟨fun _ => rfl,fun _ h => h⟩
  · exact ⟨shifted.map_full,shifted.map_nonzero⟩
  · exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
