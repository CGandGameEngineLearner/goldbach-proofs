import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomIsosat

/-!
Faithful explicit signature export for `Coh.Ultra.{DiagLaw, Diag, Const, Linear}`
and `Coh.Limit.DiagTheory` over `RadcomC09C10.{FreeUl, UPBundle, UPLink, Ultra, Limit}`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`C03/Limit/{Diag,LinearDefs}.lean`.
-/
noncomputable section
universe u
namespace Conjectures.Bsd.RadcomMegaC09C10.Coh
open Filter Set Topology
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.RadcomC09C10

namespace Ultra

section DiagDefs

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → SeedC03.Coh} {V Z : SeedC03.Coh}
variable [Z.Core] [∀ i, (W i).Core] [V.Core]
variable {up : UPBundle U (fun i => (W i).G)}
variable (L : RadcomC09C10.Ultra U W V up) (F : ∀ i, Z.Strong (W i))

/-- Generic links for a diagonal map (`C03/Limit/Diag.lean:25`). -/
structure DiagLaw (g : Z.G.Map V.G) [g.PP] (l : Z.G.Ob → UPLink up L.g) : Prop where
  src (X) : (l X).src = fun i => (F i).g.ob X
  tgt (X) : (l X).tgt = g.ob X
  arr {X Y f} (hf : Arr.On f X Y) :
    (l X).Arr (l Y) (fun i => (F i).g.arr f) (g.arr f)
  cut {X A} (h : A ≤ X.full) : (l X).Cut (fun i => (F i).g.cut A) (g.cut A)
  one : (l 1).IsOne
  mul (X Y) : (l X).IsMul (l Y) (l (X * Y))
  plus (X Y) : (l X).IsPlus (l Y) (l (Ob.plus X Y))

/-- Diagonal strong extension (`C03/Limit/Diag.lean:35`). -/
structure Diag extends Z.Strong V where
  l : Z.G.Ob → UPLink up L.g
  law : DiagLaw L F g l
  passes {A} : Z.Bundle A →
    L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) (c.ob A)

/-- Identity sheet map (`Cat/Maps/Defs.lean`). -/
def idSheetMap (C : Sheet) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := id
  arr := id
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

local instance idSheetMapTotal (C : Sheet) : (idSheetMap C).Total := ⟨fun _ => trivial⟩
local instance idSheetMapPP (C : Sheet) : (idSheetMap C).PP :=
  ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
local instance idSheetMapSym (C : Sheet) [C.Tensor] : (idSheetMap C).Sym :=
  let arrExt : ∀ {f g : C.Arr}, f.src = g.src → f.tgt = g.tgt → (∀ x, f.run x = g.run x) → f = g := by
    intro f g hs ht h; cases f; cases g; cases hs; cases ht; congr 1; exact AddMonoidHom.ext h
  let idR : ∀ f : C.Arr, Arr.comp f f.src.id = f := fun f => arrExt rfl rfl fun x => C.src_rule f.good x
  let idL : ∀ f : C.Arr, Arr.comp f.tgt.id f = f := fun f => arrExt rfl rfl fun x => C.pr_self f.tgt (C.tgt_rule f.good x)
  let idIso : ∀ X : C.Ob, X.id.Iso := fun X =>
    ⟨by
      apply Cut.sg_injective; ext x
      change x ∈ C.fiber X ∧ C.pr X x = 0 ↔ x = 0
      constructor
      · rintro ⟨hx, hp⟩; rw [← C.pr_self X hx, hp]
      · rintro rfl; exact ⟨(C.fiber X).zero_mem, map_zero _⟩,
     by
      apply Cut.sg_injective; ext x
      change (∃ y ∈ C.fiber X, C.pr X y = x) ↔ x ∈ C.fiber X
      constructor
      · rintro ⟨y, _, rfl⟩; exact C.pr_mem X y
      · intro hx; exact ⟨x, hx, C.pr_self X hx⟩⟩
  { dom_one := trivial, dom_mul := fun _ _ => trivial,
    unit := (1 : C.Ob).id, split := fun X Y => (X * Y).id,
    unit_on := ⟨rfl, rfl⟩, split_on := fun _ _ => ⟨rfl, rfl⟩,
    unit_iso := idIso 1,
    split_iso := fun X Y _ _ => idIso (X * Y),
    split_one_mul := fun X _ => by
      change Arr.comp ((1 : C.Ob).id * X.id) (1 * X).id = X.id
      rw [← Tensor.id_mul, one_mul]; exact idR X.id,
    split_mul_one := fun X _ => by
      change Arr.comp (X.id * (1 : C.Ob).id) (X * 1).id = X.id
      rw [← Tensor.id_mul, mul_one]; exact idR X.id,
    split_assoc := fun X Y Z _ _ _ => by
      change Arr.comp ((X * Y).id * Z.id) (X * Y * Z).id =
        Arr.comp (X.id * (Y * Z).id) (X * (Y * Z)).id
      rw [← Tensor.id_mul, ← Tensor.id_mul, mul_assoc],
    natural := fun f g _ _ _ _ => by
      change Arr.comp (f * g) (f.src * g.src).id = Arr.comp (f.tgt * g.tgt).id (f * g)
      have h1 : (f * g).src = f.src * g.src := Tensor.src_mul f g
      have h2 : (f * g).tgt = f.tgt * g.tgt := Tensor.tgt_mul f g
      rw [← h1, ← h2, idR, idL],
    swap := fun X Y _ _ => by
      change Arr.comp (X.swap Y) (X * Y).id = Arr.comp (Y * X).id (X.swap Y)
      have ho : Arr.On (X.swap Y) (X * Y) (Y * X) := Tensor.braid_on X Y
      rw [← ho.src, ← ho.tgt, idR, idL] }
local instance idSheetMapStrict (C : Sheet) [C.Ab] [C.Tensor] [C.Tag] : (idSheetMap C).Strict :=
  { zero := rfl, fst := fun _ _ _ _ => rfl, snd := fun _ _ _ _ => rfl,
    incl := fun _ _ _ _ _ => rfl,
    proj := fun _ _ _ _ _ => rfl,
    unit_one := Tensor.id_one, split_id := fun _ _ _ _ => rfl,
    enter := fun _ _ _ => rfl }

/-- Identity strong morphism (`C03/Strong/Comp.lean`). -/
def idCohStrong (Z : SeedC03.Coh) [Z.Strict] : Z.Strong Z where
  c := idSheetMap Z.C
  g := idSheetMap Z.G
  cs' := idSheetMapStrict Z.C
  gs' := idSheetMapStrict Z.G
  eta_ob _ := rfl
  eta_arr _ := rfl
  rk _ := rfl
  d _ := rfl
  bundle h := h
  roof _ := rfl
  P_fin _ _ _ _ _ _ := rfl

/-- Extension by constants (`C03/Limit/Diag.lean:41`). -/
abbrev Const {up : UPBundle U (fun _ : ι => Z.G)}
    (L : RadcomC09C10.Ultra U (fun _ : ι => Z) V up) :=
  Coh.Ultra.Diag L (fun _ => idCohStrong Z)

/-- Linearity of the generic comparison map (`C03/Limit/LinearDefs.lean:22`). -/
abbrev Linear (K : Type*) [Field K]
    [up.D.Linear K] [V.G.Linear K] : Prop :=
  L.g.Linear K

end DiagDefs

end Ultra

namespace Limit

/-- Service to construct diagonal strong extensions (`C03/Limit/Diag.lean:175`). -/
class DiagTheory : Prop where
  nonempty {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → SeedC03.Coh} {V Z : SeedC03.Coh} [∀ i, (W i).Core] [V.Core] [Z.Core]
    {up : UPBundle U (fun i => (W i).G)}
    (L : RadcomC09C10.Limit U W V up) (F : ∀ i, Z.Strong (W i)) :
    Nonempty (Coh.Ultra.Diag L.toUltra F)
  given {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → SeedC03.Coh} {V Z : SeedC03.Coh} [∀ i, (W i).Core] [V.Core] [Z.Core]
    {up : UPBundle U (fun i => (W i).G)}
    (L : RadcomC09C10.Limit U W V up) {F : ∀ i, Z.Strong (W i)}
    {g : Z.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
    {l : Z.G.Ob → UPLink up L.g} :
    Coh.Ultra.DiagLaw L.toUltra F g l →
    ∃ D : Coh.Ultra.Diag L.toUltra F, D.toMap.Over g ∧ D.l = l

end Limit

end Conjectures.Bsd.RadcomMegaC09C10.Coh
