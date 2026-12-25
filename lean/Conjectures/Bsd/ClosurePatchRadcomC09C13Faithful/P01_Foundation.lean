import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/-!
Faithful foundation for `Conjectures.Bsd.PatchC09C13Faithful`:
- Reuses `SeedEcTower.{Tower, Curve, Color, KB, HMat, QMat, divFilter}` directly (zero duplicates).
- Reuses `SeedC03.Coh.{Trimmed, Linear, Scaled, TorComplete, Dense, Here, Core, Strict, Metric}`.
- Reuses `RadcomMegaC07C08.{cohN, cohNIncl, cohNuEta, strongN, curveTr, FreeUl, SplitSpine, PadTheory}`
  and `RadcomMegaC07C08.UPP.{upSheet, model, instUPTensor}`.
- Reuses `MegaC14C15.{Coh.Coords, Coh.MapCoords, Coh.RRegular, Coh.IsoSat, LitMult, LitMult.Good}`.
- Adds faithful `Coh.Ultra` / `Coh.Limit` / `DiagTheory` / `FlattenTheory` / `CoordTheory`,
  `Endpt.{Near, Lane, via, Compat, Under, Align}`, `CoreScaling`, `CoreOptimal`,
  `fubiniOn`, `GoodUF`, `IsGoodUl`, `ScalarReps`, and `qb`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PatchC09C13Faithful

open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC07 (QGroup Z Rotation PhaseRF)
open Conjectures.Bsd.SeedC08 (CoreAction Profile PadSupply)
open Conjectures.Bsd.RadcomC08Spine (Rotor HasTapes Optimal PreserveCore)
open Conjectures.Bsd.RadcomMegaC07C08 (FreeUl cohN cohNIncl cohNuEta strongN curveTr)
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet model instUPTensor)

universe u v w

/-! ## 1. Quaternion basis, good ultrafilters, and compatible scalar reps -/

def qUnitI : ℍ := ⟨0, 1, 0, 0⟩
def qUnitJ : ℍ := ⟨0, 0, 1, 0⟩
def qUnitK : ℍ := ⟨0, 0, 0, 1⟩

def qb : Fin 4 → ℍ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => qUnitI
  | ⟨2, _⟩ => qUnitJ
  | ⟨3, _⟩ => qUnitK

def qInt : Subring ℍ := (Int.castRingHom ℍ).range
def qIntI : Subring ℍ := Subring.closure {qUnitI}

def GoodUF {ι : Type u} (U : Ultrafilter ι) (K : Type*) : Prop :=
  ∀ P : Finset K → Set ι, Antitone P → (∀ s, P s ∈ U) →
    ∃ r : ι → Finset K, (∀ k, ∀ᶠ i in (U : Filter ι), k ∈ r i) ∧
      (∀ᶠ i in (U : Filter ι), i ∈ P (r i))

def GoodSize : Type 1 := Σ α : Type, α

def IsGoodUl {ι : Type u} (U : Ultrafilter ι) : Prop :=
  GoodUF U GoodSize

def fubiniOn {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    (U : Ultrafilter ι) (V : ∀ i, Ultrafilter (κ i)) (z : ∀ i, κ i → Ω) : Ultrafilter Ω :=
  Ultrafilter.bind U fun i => Ultrafilter.map (z i) (V i)

def fubiniOnInj {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    (z : ∀ i, κ i → Ω) : Prop :=
  Function.Injective (fun p : Sigma κ => z p.1 p.2)

def natUl : Ultrafilter ℕ := Ultrafilter.of atTop

def nwUl : Ultrafilter (ℕ × ℕ) := natUl.bind fun n => natUl.map fun m => (n, m)

def zS {G : QGroup} (z : Z G) : ℍ := z.R • (z.g : ℍ)

abbrev ZSeq (G : QGroup) (ι : Type*) := ι → Z G

def ZSeq.const {G : QGroup} {ι : Type*} (z : Z G) : ZSeq G ι := fun _ => z

def ZSeq.lim {G : QGroup} {ι : Type*} (U : Ultrafilter ι) (z : ZSeq G ι) : Z G :=
  limUnder U z

def obCross {C : Sheet} [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V

def finTen {ι A : Type*} [Monoid A] (s : Finset ι) (f : ι → A) : A :=
  (s.toList.map f).prod

def meets {α : Type*} {ι : Sort*} [InfSet α] (x : α) (f : ι → α) : α :=
  sInf (Set.insert x (Set.range f))

def obBox {C : Sheet} [C.Ab] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.inl Y).map U ⊔ (X.inr Y).map V

def obPlusArr {C : Sheet} [C.Ab] (f g : C.Arr) : C.Arr :=
  let s := f.src
  let t := g.src
  let s' := f.tgt
  let t' := g.tgt
  Arr.comp (s'.inl t') (Arr.comp f (s.fst t)) + Arr.comp (s'.inr t') (Arr.comp g (s.snd t))

def obPlusCut {C : Sheet} [C.Ab] (X Y : C.Ob) (U V : C.Cut) : C.Cut := obBox X Y U V

/-! ## 2. Minimal Sheet helpers for slices, distances, and UP links -/

structure SheetSlice (C : Sheet) where
  host : C.Ob
  mid : C.Ob
  obj : C.Ob
  i : C.Arr
  p : C.Arr

namespace SheetSlice

variable {C : Sheet} (s : SheetSlice C)

def Valid : Prop :=
  Arr.On s.mid.id s.mid s.mid ∧ Arr.On s.i s.mid s.host ∧ s.i.Mono ∧
    Arr.On s.p s.mid s.obj ∧ s.p.Epi

def lo : C.Cut := s.i.map (s.p.comap ⊥)
def hi : C.Cut := s.i.im

def pull (x : C.Cut) : C.Cut := s.i.map (s.p.comap x)
def push (x : C.Cut) : C.Cut := s.p.map (s.i.comap x)

def act (t : SheetSlice C) (f : C.Arr) : C.Arr :=
  Arr.comp t.p (Arr.comp t.i.inv (Arr.comp f s.i))

def CohSat (W : Coh) (s : SheetSlice W.C) : Prop :=
  s.Valid ∧ W.Bundle s.host ∧ W.Bundle s.obj ∧ W.Saturated s.host s.hi

def mapSlice {D : Sheet} (F : C.Map D) [F.PP] : SheetSlice D where
  host := F.ob s.host
  mid := F.ob s.mid
  obj := F.ob s.obj
  i := F.arr s.i
  p := F.arr s.p

def plus [C.Ab] (t : SheetSlice C) : SheetSlice C where
  host := Ob.plus s.host t.host
  mid := Ob.plus s.mid t.mid
  obj := Ob.plus s.obj t.obj
  i := obPlusArr s.i t.i
  p := obPlusArr s.p t.p

end SheetSlice

/-- Distance proxy on cuts via symmetric rank difference (`Cat/ArrMetric.lean`). -/
def cutDist {C : Sheet} [C.Length] (x y : C.Cut) : ℝ :=
  len (x ⊔ y) - len (x ⊓ y)

/-! `UPTheory` ultraproduct links over `RadcomMegaC07C08.UPP.upSheet` (`Cat/UP/LinkDefs.lean`). -/

namespace Limit

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}

structure UPLink {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
    (g : (upSheet U C).Map D) where
  src : ∀ i, (C i).Ob
  tgt : D.Ob
  fits : UP.Fits U src
  dom : g.Dom ((model U C).data.ob src)
  iso : D.Arr
  iso_on : Arr.On iso (g.ob ((model U C).data.ob src)) tgt
  isIso : iso.Iso

namespace UPLink

variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet} {g : (upSheet U C).Map D}

def Cut [g.PP] (l : UPLink g) (xs : ∀ i, (C i).Cut) (x : D.Cut) : Prop :=
  l.iso.map (g.cut ((model U C).data.cut xs)) = x

def Arr (l m : UPLink g) (fs : ∀ i, (C i).Arr) (f : D.Arr) : Prop :=
  (∀ᶠ i in (U : Filter ι), Arr.On (fs i) (l.src i) (m.src i)) ∧
  Arr.On f l.tgt m.tgt ∧
  Arr.comp m.iso (g.arr ((model U C).data.arr fs)) = Arr.comp f l.iso

def IsZero [∀ i, (C i).Ab] [D.Ab] (l : UPLink g) : Prop :=
  (∀ i, l.src i = 0) ∧ l.tgt = 0

def IsOne [∀ i, (C i).Tensor] [D.Tensor] (l : UPLink g) : Prop :=
  (∀ i, l.src i = 1) ∧ l.tgt = 1

def IsMul [∀ i, (C i).Tensor] [D.Tensor] (l m p : UPLink g) : Prop :=
  (∀ i, p.src i = l.src i * m.src i) ∧ p.tgt = l.tgt * m.tgt

def IsPlus [∀ i, (C i).Ab] [D.Ab] (l m p : UPLink g) : Prop :=
  (∀ i, p.src i = Ob.plus (l.src i) (m.src i)) ∧ p.tgt = Ob.plus l.tgt m.tgt

end UPLink

end Limit

/-! ## 3. Endpoint alignment (`Cat/Endpt/Defs.lean`) -/

namespace Endpt

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet} {F : (upSheet U C).Map D}

structure Near (U : Ultrafilter ι) (s t : ∀ i, SheetSlice (C i)) : Prop where
  src : ∀ᶠ i in (U : Filter ι), (s i).Valid
  tgt : ∀ᶠ i in (U : Filter ι), (t i).Valid
  host : ∀ᶠ i in (U : Filter ι), (s i).host = (t i).host
  lo : Tendsto (fun i => cutDist (s i).lo (t i).lo) (U : Filter ι) (𝓝 0)
  hi : Tendsto (fun i => cutDist (s i).hi (t i).hi) (U : Filter ι) (𝓝 0)

structure Lane (U : Ultrafilter ι) (s t : ∀ i, SheetSlice (C i)) : Prop where
  near : Near U s t
  lo : ∀ᶠ i in (U : Filter ι), (s i).lo ≤ (t i).lo
  hi : ∀ᶠ i in (U : Filter ι), (s i).hi ≤ (t i).hi

def via (s t : ∀ i, SheetSlice (C i)) (i : ι) : (C i).Arr :=
  (s i).act (t i) (s i).host.id

structure Compat (l : Limit.UPLink F) (s : ∀ i, SheetSlice (C i)) : Prop where
  valid : ∀ᶠ i in (U : Filter ι), (s i).Valid
  eq : ∀ᶠ i in (U : Filter ι), l.src i = (s i).obj

structure Under (l : Limit.UPLink F) (s : ∀ i, SheetSlice (C i))
    (m : Limit.UPLink F) (t : ∀ i, SheetSlice (C i)) : Prop where
  src : Compat l s
  tgt : Compat m t
  lane : Lane U s t
  eq : l.tgt = m.tgt
  arr : l.Arr m (via s t) l.tgt.id

def Align (l : Limit.UPLink F) (s : ∀ i, SheetSlice (C i))
    (m : Limit.UPLink F) (t : ∀ i, SheetSlice (C i)) : Prop :=
  ∃ (n : Limit.UPLink F) (u : ∀ i, SheetSlice (C i)),
    Under n u l s ∧ Under n u m t

end Endpt

/-! ## 4. Compatible scalar reps (`Cat/Linear/RepsDefs.lean`) -/

structure ScalarReps {ι : Type u} (U : Ultrafilter ι) (k K : Type*) [Field k] [Field K] where
  rep : K → ι → k

structure ScalarReps.Compatible {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (R : ScalarReps U k K) {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
    [∀ i, (C i).Linear k] [D.Linear K]
    (g : (upSheet U C).Map D) : Prop where
  compat (a : K) (X : ∀ i, (C i).Ob) : UP.Fits U X →
    g.arr ((model U C).data.arr (fun i => (X i).sca (R.rep a i))) = (g.ob ((model U C).data.ob X)).sca a

/-! ## 5. Faithful `Ultra`, `CohLimit`, `DiagTheory`, `FlattenTheory` -/

structure Ultra {ι : Type u} [Small.{1} ι] [UPTheory]
    (U : Ultrafilter ι) (W : ι → Coh) (V : Coh) where
  g : (upSheet U (fun i => (W i).G)).Map V.G
  g_total : g.Total
  g_pp : g.PP
  g_sym : @Map.Sym (upSheet U (fun i => (W i).G)) V.G instUPTensor inferInstance g
  g_equiv : g.IsEquiv
  g_len : g.LengthPreserving
  Pass : (∀ i, (W i).C.Ob) → Limit.UPLink g → V.C.Ob → Prop
  pass_unique {A A' l B B'} : Pass A l B → Pass A' l B' →
    (∀ᶠ i in (U : Filter ι), A i = A' i) → B = B'
  pass_eta {A l B} : Pass A l B →
    (∀ᶠ i in (U : Filter ι), (W i).η.ob (A i) = l.src i) ∧ V.η.ob B = l.tgt
  pass_bundle {A l B} : Pass A l B → V.Bundle B
  Lines : (∀ i, (W i).Place) → V.Place → Prop

namespace Ultra

variable {ι : Type u} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (L : Ultra U W V)

structure BLink where
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  g : Limit.UPLink L.g
  pass : L.Pass src g tgt

def BLink.Recover (a : L.BLink) (X : ∀ i, (W i).G.Cut) (Y : V.G.Cut) : Prop :=
  @Limit.UPLink.Cut _ _ _ _ (fun i => (W i).G) _ V.G L.g L.g_pp a.g X Y ∧
    (∀ᶠ i in (U : Filter ι), (W i).Reg (a.src i) (X i))

def BLink.Arr (a b : L.BLink) (fs : ∀ i, (W i).C.Arr) (f : V.C.Arr) : Prop :=
  (∀ᶠ i in (U : Filter ι), Arr.On (fs i) (a.src i) (b.src i)) ∧
  Arr.On f a.tgt b.tgt ∧
  a.g.Arr b.g (fun i => (W i).η.arr (fs i)) (V.η.arr f)

def Linear (K : Type*) [Field K] [∀ i, (W i).G.Linear K] [V.G.Linear K] : Prop :=
  ∀ (a : K) (X : ∀ i, (W i).G.Ob), UP.Fits U X →
    L.g.arr ((model U (fun i => (W i).G)).data.arr (fun i => (X i).sca a)) =
      (L.g.ob ((model U (fun i => (W i).G)).data.ob X)).sca a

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

section IdStrong

private local instance idSheetMapTotal (C : Sheet) : (idSheetMap C).Total := ⟨fun _ => trivial⟩

private local instance idSheetMapPP (C : Sheet) : (idSheetMap C).PP :=
  ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

private local instance idSheetMapSym (C : Sheet) [C.Tensor] : (idSheetMap C).Sym :=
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

private local instance idSheetMapStrict (C : Sheet) [C.Ab] [C.Tensor] [C.Tag] :
    (idSheetMap C).Strict :=
  { zero := rfl, fst := fun _ _ _ _ => rfl, snd := fun _ _ _ _ => rfl,
    incl := fun _ _ _ _ _ => rfl, proj := fun _ _ _ _ _ => rfl,
    unit_one := Tensor.id_one, split_id := fun _ _ _ _ => rfl,
    enter := fun _ _ _ => rfl }

def idCohStrong (Z : Coh) [Z.Strict] : Z.Strong Z where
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

end IdStrong

structure DiagLaw {Z : Coh} [Z.Strict] [∀ i, (W i).Strict] [V.Strict]
    (F : ∀ i, Z.Strong (W i)) (h : Z.G.Map V.G) [h.PP] (l : Z.G.Ob → Limit.UPLink L.g) : Prop where
  src (X) : (l X).src = fun i => (F i).g.ob X
  tgt (X) : (l X).tgt = h.ob X
  arr {X Y f} (hf : Arr.On f X Y) :
    (l X).Arr (l Y) (fun i => (F i).g.arr f) (h.arr f)
  cut {X A} (hA : A ≤ X.full) :
    @Limit.UPLink.Cut _ _ _ _ (fun i => (W i).G) _ V.G L.g L.g_pp (l X) (fun i => (F i).g.cut A) (h.cut A)
  one : (l 1).IsOne
  mul (X Y) : (l X).IsMul (l Y) (l (X * Y))
  plus (X Y) : (l X).IsPlus (l Y) (l (Ob.plus X Y))

structure Diag {Z : Coh} [Z.Strict] [∀ i, (W i).Strict] [V.Strict]
    (F : ∀ i, Z.Strong (W i)) extends Z.Strong V where
  l : Z.G.Ob → Limit.UPLink L.g
  law : L.DiagLaw F g l
  passes {A} : Z.Bundle A → L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) (c.ob A)

abbrev Const {Z : Coh} [Z.Strict] [V.Strict] (L : Ultra U (fun _ => Z) V) :=
  L.Diag (fun _ => idCohStrong Z)

end Ultra

structure CohLimit {ι : Type u} [Small.{1} ι] [UPTheory]
    (U : Ultrafilter ι) (W : ι → Coh) (V : Coh) extends Ultra U W V where
  formComplete : V.FormComplete
  torComplete : V.TorComplete

abbrev Joint {ι : Type u} [Small.{1} ι] [UPTheory]
    (U : Ultrafilter ι) (V D : Coh) := CohLimit U (fun _ => V) D

class Shifted {ι : Type u} [Small.{1} ι] [UPTheory]
    {U : Ultrafilter ι} {V D : Coh} [V.Here] [D.Here] (L : Joint U V D) : Prop where
  lines : L.Lines (fun _ => V.place none) (D.place none)

class LimitTheory : Prop where
  exists_limit [UPTheory] {ι : Type u} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
      (W : ι → Coh) [∀ i, (W i).Core] :
    ∃ (V : Coh) (_ : V.Core), Nonempty (CohLimit U W V)

class DiagTheory : Prop where
  nonempty [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
      {W : ι → Coh} {V Z : Coh} [∀ i, (W i).Core] [V.Core] [Z.Core]
      (L : CohLimit U W V) (F : ∀ i, Z.Strong (W i)) :
    Nonempty (L.Diag F)
  given [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
      {W : ι → Coh} {V Z : Coh} [∀ i, (W i).Core] [V.Core] [Z.Core]
      (L : CohLimit U W V) {F : ∀ i, Z.Strong (W i)}
      {h : Z.G.Map V.G} [h.Total] [h.PP] [h.Sym] [h.Strict] {l} :
    L.DiagLaw F h l → ∃ D : L.Diag F, D.g = h ∧ D.l = l

structure Flatten {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
    (z : ∀ i, κ i → Ω)
    {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)}
    (W : Ω → Coh) {X : ι → Coh} {Y : Coh}
    (K : ∀ i, CohLimit (V i) (fun j => W (z i j)) (X i))
    (L : CohLimit U X Y) (M : CohLimit (fubiniOn U V z) W Y) where
  inj : fubiniOnInj z
  Glue : (∀ i, Limit.UPLink (K i).g) → Limit.UPLink L.g → Limit.UPLink M.g → Prop
  glue_mid {l m n} : Glue l m n → ∀ᶠ i in (U : Filter ι), (l i).tgt = m.src i
  glue_src {l m n} : Glue l m n → ∀ᶠ i in (U : Filter ι),
    ∀ᶠ j in (V i : Filter (κ i)), n.src (z i j) = (l i).src j
  glue_tgt {l m n} : Glue l m n → n.tgt = m.tgt
  glue_cut {l m n} : Glue l m n →
    ∀ {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f},
      (∀ᶠ i in (U : Filter ι), @Limit.UPLink.Cut _ _ _ _ (fun j => (W (z i j)).G) _ (X i).G (K i).g (K i).g_pp (l i) (fun j => d (z i j)) (e i)) →
      (@Limit.UPLink.Cut _ _ _ _ (fun ω => (W ω).G) _ Y.G M.g M.g_pp n d f ↔
       @Limit.UPLink.Cut _ _ _ _ (fun i => (X i).G) _ Y.G L.g L.g_pp m e f)
  glue_arr {l m n l' m' n'} : Glue l m n → Glue l' m' n' →
    ∀ {d : ∀ ω, (W ω).G.Arr} {e : ∀ i, (X i).G.Arr} {f},
      (∀ᶠ i in (U : Filter ι), (l i).Arr (l' i) (fun j => d (z i j)) (e i)) →
      (n.Arr n' d f ↔ m.Arr m' e f)
  glue_pass {l m n} : Glue l m n →
    ∀ {A : ∀ ω, (W ω).C.Ob} {B : ∀ i, (X i).C.Ob} {C},
      (∀ᶠ i in (U : Filter ι), (K i).Pass (fun j => A (z i j)) (l i) (B i)) →
      (M.Pass A n C ↔ L.Pass B m C)
  glue_zero {l m n} : (∀ i, (l i).IsZero) → m.IsZero → n.IsZero → Glue l m n
  glue_one {l m n} : (∀ i, (l i).IsOne) → m.IsOne → n.IsOne → Glue l m n
  glue_mul {l m n l' m' n' l'' m'' n''} : Glue l m n → Glue l' m' n' →
    (∀ i, (l i).IsMul (l' i) (l'' i)) → m.IsMul m' m'' → n.IsMul n' n'' → Glue l'' m'' n''
  glue_plus {l m n l' m' n' l'' m'' n''} : Glue l m n → Glue l' m' n' →
    (∀ i, (l i).IsPlus (l' i) (l'' i)) → m.IsPlus m' m'' → n.IsPlus n' n'' → Glue l'' m'' n''

class FlattenTheory : Prop where
  exists_flatten
    {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
    {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} [FreeUl U] [∀ i, FreeUl (V i)]
    {z : ∀ i, κ i → Ω} (hz : fubiniOnInj z)
    (W : Ω → Coh) [∀ ω, (W ω).Core]
    {X : ι → Coh} [∀ i, (X i).Core]
    {Y : Coh} [Y.Core]
    (K : ∀ i, CohLimit (V i) (fun j => W (z i j)) (X i))
    (L : CohLimit U X Y) :
    ∃ M, Nonempty (Flatten z W K L M)

/-! ## 6. Coordinate theory over `MegaC14C15.Coh.{Coords, MapCoords, Lit, PreservesLit}` -/

class CoordTheory : Prop where
  install {W : Coh} [W.Here] (L : MegaC14C15.Coh.Lit W ⊤) :
    (∀ r (t : ℝ), L.line (t • MegaC14C15.Bill.atRP r) = (W.place r).line t) →
    ∃ d : MegaC14C15.Coh.Coords W, d.coords = L
  map_here {W V : Coh} [W.Here] [V.Here] [W.Dense] (F : W.Map V) :
    (∀ r t, F.c.ob ((W.place r).line t) = (V.place r).line t) → F.Here
  map_coords {W V : Coh} [MegaC14C15.Coh.Coords W] [MegaC14C15.Coh.Coords V]
      (F : W.Map V) [F.Here] :
    MegaC14C15.Coh.PreservesLit F MegaC14C15.Coh.Coords.coords MegaC14C15.Coh.Coords.coords →
    MegaC14C15.Coh.MapCoords F
  push_here {W V : Coh} [W.Here] [V.Core] [W.Dense] [V.Dense] [V.TorComplete]
      (F : W.Strong V) :
    ∃ (p : ∀ r : RP, V.Place), (∀ r, (p r).weight = (W.place r).weight) ∧
      ∀ r (t : ℝ), F.c.ob ((W.place r).line t) = (p r).line t
  push_lit {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
      {g : Ground} (L : MegaC14C15.Coh.Lit W g) :
    ∃ M : MegaC14C15.Coh.Lit V g, MegaC14C15.Coh.PreservesLit F.toMap L M
  trim_lit {W V : Coh} [W.Core] [V.Core] [W.Dense] [W.Trimmed]
      (F : W.Strong V) [F.Trim] {g : Ground} (M : MegaC14C15.Coh.Lit V g) :
    ∃ L : MegaC14C15.Coh.Lit W g, MegaC14C15.Coh.PreservesLit F.toMap L M

/-! ## 7. `CoreScaling` and `CoreOptimal` (`C08/Section/OptimalDefs.lean`) -/

class CoreScaling {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop where
  reg {A X} : Φ.Code A X → ∀ z, W.Reg A (Φ.tr A X z)
  deg {A X} : Φ.Code A X → ∀ z, W.deg A (Φ.tr A X z) = z.R * W.deg A X

class CoreOptimal {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop
    extends Φ.Basic, CoreScaling Φ where
  ends {A : W.C.Ob} {a b : W.G.Cut} (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (t : ℝ) :
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p t) ∧
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PLo p t)

/-! ## 8. Real neutral sheet `PermObj` and `HasPerm` (`C05/Perm/Defs.lean`) -/

structure PermObj (C : Sheet) [C.Length] [C.Complete] [C.Tensor] (Λ I : Type) [Fintype Λ] where
  total : C.Ob
  part : Λ → C.Ob
  inc : Λ → C.Arr
  pr : Λ → C.Arr
  π : Λ → Equiv.Perm I
  inc_on (l) : Arr.On (inc l) (part l) total
  pr_on (l) : Arr.On (pr l) total (part l)
  rk_total : total.rk = 1
  sum_id : ∀ x ∈ total.full, (∑ l : Λ, (Arr.comp (inc l) (pr l)).run x) = x

def HasPerm (C : Sheet) [C.Length] [C.Complete] [C.Tensor] : Prop :=
  ∀ (r n : ℕ), 0 < r → 0 < n →
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ),
      Nonempty (PermObj C Λ (Fin r))

end Conjectures.Bsd.PatchC09C13Faithful
