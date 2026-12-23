import Conjectures.Bsd.ClosureExportRadcomC04Exact3

/-!
Source: openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), lean/OAI/NumberTheory/BSD/RADCOM/C04/Slot/LawMap.lean,
blob a7b8c55f370e6e17a3996129977976a9132ab961 lines 59--61,
Sheet.Table.RFLaws.of_map core reflection. Here the proof uses the accepted concrete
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

private theorem reflectEqOn {C D : Sheet} (φ : C.Map D) [φ.Total] [φ.Faithful]
    {A B : C.Ob} {f g : C.Arr} (hf : f.On A B) (hg : g.On A B)
    (he : φ.arr f=φ.arr g) : f=g :=
  Map.Faithful.inj (F:=φ) (hf.par hg) (Map.Total.all (F:=φ) _) (Map.Total.all (F:=φ) _) he

private theorem reflectRadialHom {C D : Sheet} (φ : C.Map D) [φ.Total] [φ.Faithful]
    {X Y : C.Radial} (vx : X.Valid) (vy : Y.Valid)
    (f : ℝ→C.Arr) (hon : ∀ t, (f t).On (X.obj t) (Y.obj t))
    (h : (φ.table X).IsHom (φ.table Y) (fun t=>φ.arr (f t))) : X.IsHom Y f := by
  refine ⟨hon, ?_⟩
  intro e
  refine reflectEqOn φ (A:=X.obj e.src) (B:=Y.obj e.tgt)
    ⟨(vx e).src,(hon e.tgt).tgt⟩ ⟨(hon e.src).src,(vy e).tgt⟩ ?_
  rw [φ.arr_compT _ _ ((vx e).tgt.trans (hon e.tgt).src.symm),
    φ.arr_compT _ _ ((hon e.src).tgt.trans (vy e).src.symm)]
  exact h.comm e

theorem Conjectures.Bsd.ClosureP15RfRawLawsReflectCore : (∀ (C D : Conjectures.Bsd.SeedC03.Sheet) (φ : C.Map D) [φ.Total] [φ.Faithful] (P : Conjectures.Bsd.SeedC04.GoodSet) (X : C.RF), X.Valid → (φ.table X).RFLaws P → X.tape.RadialLaws P → (∀ B : Conjectures.Bsd.SeedC04.Box, (X.slot B).RadialLaws P) → X.RFLaws P) := by
  intro C D φ _ _ P X hv h ht hs
  refine ⟨ht,hs,?_,?_,?_,?_,?_,?_⟩
  · intro B
    exact reflectRadialHom φ ht.valid (hs B).valid _ (hv.eval B) (h.eval_hom B)
  · intro B A
    exact reflectRadialHom φ (hs B).valid (hs A).valid _ (hv.res B A) (h.res_hom B A)
  · intro B A hab w
    apply reflectEqOn φ (hv.res B A w) ⟨rfl,rfl⟩
    rw [mapZeroTotal φ]
    exact h.res_zero hab w
  · intro B w
    apply reflectEqOn φ (hv.res B B w) ⟨rfl,rfl⟩
    rw [φ.arr_idT]
    exact h.res_self B w
  · intro B A E ha he w
    apply reflectEqOn φ (f:=Arr.comp (X.res A E w) (X.res B A w)) ⟨(hv.res B A w).src,(hv.res A E w).tgt⟩ (hv.res B E w)
    rw [φ.arr_compT _ _ ((hv.res B A w).tgt.trans (hv.res A E w).src.symm)]
    exact h.res_comp ha he w
  · intro B A ha w
    apply reflectEqOn φ (f:=Arr.comp (X.res B A w) (X.eval B w)) ⟨(hv.eval B w).src,(hv.res B A w).tgt⟩ (hv.eval A w)
    rw [φ.arr_compT _ _ ((hv.eval B w).tgt.trans (hv.res B A w).src.symm)]
    exact h.res_eval ha w
