import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04_CatExtra

/-!
Auto-ported bundle `M04b_MissingDefs` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
structure Slice (C : Sheet) where
  host : C.Ob
  mid : C.Ob
  obj : C.Ob
  i : C.Arr
  p : C.Arr

variable {C : Sheet}

namespace Slice

structure Valid (s : C.Slice) : Prop where
  i : (Arr.On (s.i) (s.mid) (s.host))
  p : (Arr.On (s.p) (s.mid) (s.obj))
  mono : s.i.Mono
  epi : s.p.Epi

 
def pull (s : C.Slice) (V : C.Cut) : C.Cut := s.i.map (s.p.comap V)

 
def push (s : C.Slice) (U : C.Cut) : C.Cut := s.p.map (s.i.comap U)

def lo (s : C.Slice) : C.Cut := s.pull ⊥
def hi (s : C.Slice) : C.Cut := s.i.im

 
def Rel (s : C.Slice) (x y : C.El) : Prop :=
  ∃ z ∈ s.mid.full, s.i z = x ∧ s.p z = y

 
structure Span (s t : C.Slice) (f : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : (Arr.On (f) (s.host) (t.host))
  lo : f.map s.lo ≤ t.lo
  hi : f.map s.hi ≤ t.hi

 
structure Over (s t : C.Slice) (f g : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : (Arr.On (f) (s.host) (t.host))
  obj : (Arr.On (g) (s.obj) (t.obj))
  sq : ∃ h : C.Arr, ((Arr.On (h) (s.mid) (t.mid))) ∧
    (Arr.comp (f) (s.i)) = (Arr.comp (t.i) (h)) ∧ (Arr.comp (g) (s.p)) = (Arr.comp (t.p) (h))

noncomputable def actChoice (s t : C.Slice) (f : C.Arr) : {g // (∃ g, Over s t f g) → Over s t f g} := by
  classical
  exact if h : ∃ g, Over s t f g then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s.obj.zero t.obj, fun hyp => (h hyp).elim⟩

 
def act (s t : C.Slice) (f : C.Arr) : C.Arr := (actChoice s t f).1

 
structure Same (s t : C.Slice) : Prop where
  src : s.Valid
  tgt : t.Valid
  host : s.host = t.host
  obj : s.obj = t.obj
  rel : s.Rel = t.Rel

 
structure Flatten (s t u : C.Slice) : Prop where
  fst : s.Valid
  snd : t.Valid
  tot : u.Valid
  host : u.host = s.host
  mid : s.obj = t.host
  obj : u.obj = t.obj
  rel (x z) : u.Rel x z ↔ ∃ y, s.Rel x y ∧ t.Rel y z

noncomputable def compositeChoice (s t : C.Slice) : {u // (∃ u, Flatten s t u) → Flatten s t u} := by
  classical
  exact if h : ∃ u, Flatten s t u then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s, fun hyp => (h hyp).elim⟩

def compositeCore (s t : C.Slice) : C.Slice := (compositeChoice s t).1

 
def thenDo (s t : C.Slice) : C.Slice :=
  { compositeCore s t with host := s.host, obj := t.obj }

theorem flatten_thenDo_of_exists {s t : C.Slice} (h : ∃ u, Flatten s t u) :
    Flatten s t (s.thenDo t) := by
  have hc : Flatten s t (compositeCore s t) := by
    exact (compositeChoice s t).2 h
  have e : s.thenDo t = compositeCore s t := by
    unfold thenDo
    generalize compositeCore s t = c at *
    rw [←hc.host, ←hc.obj]
  exact e.symm ▸ hc

instance : HasPlus C.Slice where
  plus s t := ⟨(HasPlus.plus (s.host) (t.host)), (HasPlus.plus (s.mid) (t.mid)), (HasPlus.plus (s.obj) (t.obj)), (HasPlus.plus (s.i) (t.i)), (HasPlus.plus (s.p) (t.p))⟩

end Slice

def Ob.whole (X : C.Ob) : C.Slice := ⟨X, X, X, X.id, X.id⟩

def Ob.slice [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Slice :=
  ⟨X, X.sub hi, X.cell lo hi, X.incl hi, X.cls lo hi⟩

def Ob.subSlice [C.Reg] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X.sub U, X.sub U, X.incl U, (X.sub U).id⟩

def Ob.quotSlice [C.Coker] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X, X.quot U, X.id, X.proj U⟩

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.MapDefs --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} (F : C.Map D)

def slice (s : C.Slice) : D.Slice :=
  ⟨F.ob s.host, F.ob s.mid, F.ob s.obj, F.arr s.i, F.arr s.p⟩

structure SliceDom (s : C.Slice) : Prop where
  host : F.Dom s.host
  mid : F.Dom s.mid
  obj : F.Dom s.obj

@[simp] theorem host_slice (s : C.Slice) :
    (F.slice s).host = F.ob s.host := rfl

@[simp] theorem mid_slice (s : C.Slice) :
    (F.slice s).mid = F.ob s.mid := rfl

@[simp] theorem obj_slice (s : C.Slice) :
    (F.slice s).obj = F.ob s.obj := rfl

@[simp] theorem i_slice (s : C.Slice) :
    (F.slice s).i = F.arr s.i := rfl

@[simp] theorem p_slice (s : C.Slice) :
    (F.slice s).p = F.arr s.p := rfl

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Defs --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Ob

variable {C : Sheet}

def plusSwap (X Y : C.Ob) : C.Arr :=
  (X.snd Y).pair (X.fst Y)

def plusAssoc (X Y Z : C.Ob) : C.Arr :=
  ((Arr.comp (X.fst Y) (((HasPlus.plus (X) (Y))).fst Z))).pair
    (((Arr.comp (X.snd Y) (((HasPlus.plus (X) (Y))).fst Z))).pair (((HasPlus.plus (X) (Y))).snd Z))

variable [C.Tensor]

def plusMul (X Y Z : C.Ob) : C.Arr :=
  (X.fst Y * Z.id).pair (X.snd Y * Z.id)

def mulPlus (X Y Z : C.Ob) : C.Arr :=
  (X.id * Y.fst Z).pair (X.id * Y.snd Z)

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {ι κ : Type*}

 
def Ob.interchange [C.Tensor] (a b c d : C.Ob) : C.Arr :=
  a.id * b.swap c * d.id

 
structure Weave (C : Sheet) (ι : Type*) where
  obj (s : Finset ι) : C.Ob
  unit : C.Arr
  mul (s t : Finset ι) : C.Arr

namespace Weave
open scoped Classical

 
def group (S : C.Weave ι) (f : κ → Finset ι) : C.Weave κ where
  obj s := S.obj (s.biUnion f)
  unit := S.unit
  mul s t := S.mul (s.biUnion f) (t.biUnion f)

variable [C.Tensor]

 
structure Good (S : C.Weave ι) : Prop where
  unit_on : Arr.On S.unit 1 (S.obj ∅)
  mul_on [DecidableEq ι] (s t) : (Arr.On (S.mul s t) (S.obj s * S.obj t) (S.obj (s ∪ t)))
  unit_iso : S.unit.Iso
  mul_iso {s t} : Disjoint s t → (S.mul s t).Iso
  comm {s t} :
    Disjoint s t → (Arr.comp (S.mul t s) ((S.obj s).swap (S.obj t))) = S.mul s t
  unit_mul (s) : Arr.comp (S.mul ∅ s) (S.unit * (S.obj s).id) = (S.obj s).id
  assoc [DecidableEq ι] {s t u} :
    Disjoint s t → Disjoint s u → Disjoint t u →
    (Arr.comp (S.mul (s ∪ t) u) (S.mul s t * (S.obj u).id)) =
    (Arr.comp (S.mul s (t ∪ u)) ((S.obj s).id * S.mul t u))

instance : One (C.Weave ι) :=
  ⟨⟨fun _ => 1, 1, fun _ _ => 1⟩⟩

 
instance : Mul (C.Weave ι) where
  mul S T :=
    { obj := fun s => S.obj s * T.obj s
      unit := S.unit * T.unit
      mul := fun s t => Arr.comp (S.mul s t * T.mul s t)
        ((S.obj s).interchange (T.obj s) (S.obj t) (T.obj t)) }

 
structure Hom (S T : C.Weave ι) (F : Finset ι → C.Arr) : Prop where
  typed (s) : (Arr.On (F s) (S.obj s) (T.obj s))
  unit : Arr.comp (F ∅) S.unit = T.unit
  mul [DecidableEq ι] {s t} : Disjoint s t →
    (Arr.comp (F (s ∪ t)) (S.mul s t)) = (Arr.comp (T.mul s t) (F s * F t))

 
def zip (S T : C.Weave ι) (f : ι → C.Arr) : Finset ι → C.Arr :=
  if h : ∃ F, S.Hom T F ∧
       ∀ i, ((Arr.On (f i) (S.obj {i}) (T.obj {i}))) → F {i} = f i then
    h.choose else fun s => (S.obj s).zero (T.obj s)

variable [C.Rectangle]

 
structure IsRect (S : C.Weave ι) (G : Finset ι → C.Cut) : Prop where
  le (s) : G s ≤ (S.obj s).full
  empty : G ∅ = (S.obj ∅).full
  mul [DecidableEq ι] {s t} : Disjoint s t →
    G (s ∪ t) = (S.mul s t).map (G s * G t)

 
def rect (S : C.Weave ι) (g : ι → C.Cut) : Finset ι → C.Cut :=
  if h : ∃ G, S.IsRect G ∧
       ∀ i, g i ≤ (S.obj {i}).full → G {i} = g i then
    h.choose else fun _ => ⊥

end Weave
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Defs --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
abbrev cyl (W : Coh) (A B : W.C.Ob) : W.G.Cut → W.G.Cut → W.G.Cut :=
  (W.η.ob A).cross (W.η.ob B)

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defs --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh)

 
def loss (f : W.C.Arr) : ℝ :=
  W.deg f.src (W.η.arr f).ker + W.deg f.tgt (W.η.arr f).im - W.d f.src

 
def cutLoss (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  W.deg f.src (X ⊓ (W.η.arr f).comap Y)
    + W.deg f.tgt ((W.η.arr f).map X ⊔ Y)
    - W.deg f.src X - W.deg f.tgt Y

 

namespace Place
variable {W} (v : W.Place)

 
def defect (h : ℝ) (f : W.C.Arr) : ℝ :=
  v.weight * h * len (W.η.arr f) - W.charge (v.redArr h f).im

 
def cutDefect (h : ℝ) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  v.weight * h * gap ((W.η.arr f).map X) Y
    - W.charge.gap ((v.redArr h f).map (v.spec h f.src X)) (v.spec h f.tgt Y)

end Place
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
def qdeg (W : Coh) (A : W.C.Ob) (U : W.G.Cut) : ℝ := W.d A - W.deg A U

 
def Place.qmod {W : Coh} (v : W.Place) (h : ℝ) (A : W.C.Ob) (U : W.C.Cut) : W.C.Ob :=
  v.shift h (v.modif h A U)

end Conjectures.Bsd.SeedC03.Coh

end
