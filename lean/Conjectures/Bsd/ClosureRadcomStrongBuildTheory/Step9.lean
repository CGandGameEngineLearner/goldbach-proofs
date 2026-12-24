import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step8

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
private theorem zeroDiff {T : Type*} [AddGroup T] {x y : T} : x-y = 0 ↔ x=y := sub_eq_zero
section
namespace Conjectures.Bsd.SeedC03.Envelope

open Sheet

structure Logbook (W V : Coh) (g : W.G.Map V.G)
    (R : W.C.Ob → V.C.Ob → Prop) : Prop where
  left {A B} : R A B → W.Bundle A
  right {A B} : R A B → V.Bundle B
  eta {A B} : R A B → V.η.ob B = g.ob (W.η.ob A)
  one : R 1 1
  mul {A B A' B'} : R A B → R A' B' → R (A * A') (B * B')
  plus {A B A' B'} : R A B → R A' B' → R ((HasPlus.plus (A)  (A'))) ((HasPlus.plus (B)  (B')))
  covers {A} : W.Bundle A → ∃ A' B, R A' B ∧ ∃ f, ((Arr.On (f)  (A)  (A'))) ∧ f.Iso

class Transports : Prop where
  extend {W V : Coh} [W.Strict] [V.Strict]
      {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
      {R : W.C.Ob → V.C.Ob → Prop}
      (h : Logbook W V g R)
      (rk : ∀ X, (g.ob X).rk = X.rk)
      (pres : ∀ ⦃A B X⦄, R A B → W.Reg A X →
        V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X) :
    ∃ F : W.Map V, F.Over g ∧ ∀ ⦃A B⦄, R A B → F.c.ob A = B

end Conjectures.Bsd.SeedC03.Envelope
end
-- Cat.Abel.Tile
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

structure Tile (C : Sheet) where
  X : C.Ob
  hi : C.Cut
  lo : C.Cut
  led : lo ≤ hi
  bound : hi ≤ X.full

namespace Tile

variable {C : Sheet} (I J : Tile C)

lemma low : I.lo ≤ I.X.full := I.led.trans I.bound
lemma ext {P Q : Tile C} (a : P.X = Q.X) (b : P.hi = Q.hi) (c : P.lo = Q.lo) : P = Q := by
  cases P
  cases Q
  simp_all


def sub (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : Tile C :=
  ⟨X, U, ⊥, bot_le, h⟩

def all (X : C.Ob) : Tile C := sub X X.full le_rfl

@[simp] lemma all_X (X : C.Ob) : (all X).X = X := rfl
@[simp] lemma all_hi (X : C.Ob) : (all X).hi = X.full := rfl
@[simp] lemma all_lo (X : C.Ob) : (all X).lo = ⊥ := rfl

instance : HasPlus (Tile C) := ⟨fun i j =>
  ⟨_, i.X.box j.X i.hi j.hi, i.X.box j.X i.lo j.lo,
    box_mono _ _ i.led j.led, box_le_full ..⟩⟩

@[simp] lemma plus_X : ((HasPlus.plus (I)  (J))).X = (HasPlus.plus (I.X)  (J.X)) := rfl
lemma plus_hi : ((HasPlus.plus (I)  (J))).hi = I.X.box J.X I.hi J.hi := rfl
lemma plus_lo : ((HasPlus.plus (I)  (J))).lo = I.X.box J.X I.lo J.lo := rfl

lemma all_plus (X Y : C.Ob) : all ((HasPlus.plus (X)  (Y))) = (HasPlus.plus (all X)  (all Y)) := by
  apply Tile.ext <;> simp [plus_hi, plus_lo]

lemma all_injective : Function.Injective (all (C := C)) :=
  fun _ _ h => congrArg Tile.X h

end Tile

variable {C : Sheet}

structure Leg (I J : Tile C) (a : C.Arr) : Prop where
  on : (Arr.On (a)  (I.X)  (J.X))
  hi : a.map I.hi ≤ J.hi

structure Carries (I J : Tile C) (a : C.Arr) : Prop extends Leg I J a where
  lo : a.map I.lo ≤ J.lo

variable {I J K : Tile C} {a b : C.Arr} {x : C.El}

lemma Leg.num (h : Leg I J a) (hx : x ∈ I.hi) : a x ∈ J.hi :=
  map_le_iff.mp h.hi _ hx

lemma Carries.den (h : Carries I J a) (hx : x ∈ I.lo) : a x ∈ J.lo :=
  map_le_iff.mp h.lo _ hx

lemma Leg.comp (k : Leg J K b) (h : Leg I J a) : Leg I K ((Arr.comp (b)  (a))) :=
  ⟨k.on.comp h.on, map_le_iff.mpr fun _ hx => k.num (h.num hx)⟩

lemma Carries.comp (k : Carries J K b) (h : Carries I J a) :
    Carries I K ((Arr.comp (b)  (a))) :=
  ⟨k.toLeg.comp h.toLeg, map_le_iff.mpr fun _ hx => k.den (h.den hx)⟩

lemma Leg.add (h : Leg I J a) (k : Leg I J b) : Leg I J (a + b) :=
  ⟨⟨h.on.src, h.on.tgt⟩, map_le_iff.mpr fun _ hx => by
    rw [add_apply (h.on.par k.on)]
    exact J.hi.add_mem (h.num hx) (k.num hx)⟩

lemma Carries.add (h : Carries I J a) (k : Carries I J b) :
    Carries I J (a + b) :=
  ⟨h.toLeg.add k.toLeg, map_le_iff.mpr fun _ hx => by
    rw [add_apply (h.on.par k.on)]
    exact J.lo.add_mem (h.den hx) (k.den hx)⟩

lemma Carries.neg (h : Carries I J a) : Carries I J (-a) :=
  ⟨⟨h.on.neg, map_le_iff.mpr fun _ hx => J.hi.neg_mem (h.num hx)⟩,
    map_le_iff.mpr fun _ hx => J.lo.neg_mem (h.den hx)⟩

lemma Carries.zero (I J : Tile C) : Carries I J (I.X.zero J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ _ => J.hi.zero_mem⟩,
    map_le_iff.mpr fun _ _ => J.lo.zero_mem⟩

lemma Carries.byId (e : I.X = J.X) (hn : I.hi ≤ J.hi) (hd : I.lo ≤ J.lo) :
    Carries I J I.X.id :=
  ⟨⟨⟨rfl, e⟩, map_le_iff.mpr fun _ hx => hn (id_mem_of_mem _ hx)⟩,
    map_le_iff.mpr fun _ hx => hd (id_mem_of_mem _ hx)⟩

lemma Carries.id (I : Tile C) : Carries I I I.X.id :=
  .byId rfl le_rfl le_rfl

lemma Leg.id (I : Tile C) : Leg I I I.X.id := (Carries.id I).toLeg

lemma Carries.all {X Y : C.Ob} (h : (Arr.On (a)  (X)  (Y))) :
    Carries (.all X) (.all Y) a :=
  ⟨⟨h, map_le_iff.mpr fun x _ => h.apply_mem x⟩,
    by simp⟩

lemma Carries.fst (I J : Tile C) : Carries ((HasPlus.plus (I)  (J))) I (I.X.fst J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩

lemma Carries.snd (I J : Tile C) : Carries ((HasPlus.plus (I)  (J))) J (I.X.snd J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩

lemma Carries.inl (I J : Tile C) : Carries I ((HasPlus.plus (I)  (J))) (I.X.inl J.X) :=
  ⟨⟨on_self _, le_sup_left⟩, le_sup_left⟩

lemma Carries.inr (I J : Tile C) : Carries J ((HasPlus.plus (I)  (J))) (I.X.inr J.X) :=
  ⟨⟨on_self _, le_sup_right⟩, le_sup_right⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

namespace Conjectures.Bsd.SeedC03.Sheet.Abel

structure Realization (C D : Sheet) where
  obj : Tile C → D.Ob
  bij : Function.Bijective obj
  zero : obj (.all 0) = 0
  plus (I J) : obj ((HasPlus.plus (I)  (J))) = (HasPlus.plus (obj I)  (obj J))
  cls : Tile C → C.El → D.El
  mem {I : Tile C} {x} : x ∈ I.hi → cls I x ∈ (obj I).full
  surj (I : Tile C) {y} : y ∈ (obj I).full → ∃ x ∈ I.hi, cls I x = y
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → cls I (x + y) = cls I x + cls I y
  ker {I : Tile C} {x} : x ∈ I.hi → (cls I x = 0 ↔ x ∈ I.lo)
  zip {I J : Tile C} {x y} : x ∈ I.hi → y ∈ J.hi →
    cls ((HasPlus.plus (I)  (J))) (I.X.zip J.X x y) = (obj I).zip (obj J) (cls I x) (cls J y)
  pull (I : Tile C) (V : D.Cut) :
    ∃ U : C.Cut, ∀ x, x ∈ U ↔ x ∈ I.hi ∧ cls I x ∈ V
  induces {I J a} (h : Carries I J a) :
    ∃ f, ((Arr.On (f)  (obj I)  (obj J))) ∧ ∀ x ∈ I.hi, f (cls I x) = cls J (a x)

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Defs
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D E : Sheet}

class Spans (j : C.Map D) : Prop where
  presents (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    ((Arr.On (i)  (P)  (j.ob X))) ∧ i.Mono ∧ ((Arr.On (p)  (P)  (A))) ∧ p.Epi

theorem presents (j : C.Map D) [j.Spans] (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    ((Arr.On (i)  (P)  (j.ob X))) ∧ i.Mono ∧ ((Arr.On (p)  (P)  (A))) ∧ p.Epi :=
  Spans.presents A

class FlatImage [D.Tensor] (j : C.Map D) : Prop where
  flat_sub {X : C.Ob} {P : D.Ob} {i : D.Arr} :
    j.Dom X → ((Arr.On (i)  (P)  (j.ob X))) → i.Mono → P.Flat

instance [D.Tensor] [D.Biexact] (j : C.Map D) : j.FlatImage where
  flat_sub _ _ _ := Biexact.flat _

structure ExtendsAlong (H : D.Map E) (j : C.Map D) (F : C.Map E)
    [H.PP] [j.PP] [F.PP] : Prop where
  dom {X} : j.Dom X → F.Dom X
  ob (X) : j.Dom X → H.ob (j.ob X) = F.ob X
  arr (f : C.Arr) : j.Dom f.src → j.Dom f.tgt → H.arr (j.arr f) = F.arr f
  cut (X) : j.Dom X → ∀ U, U ≤ X.full → H.cut (j.cut U) = F.cut U

structure ExtendsSymAlong [C.Tensor] [D.Tensor] [E.Tensor]
    (H : D.Map E) (j : C.Map D) (F : C.Map E) [H.Sym] [j.Sym] [F.Sym] : Prop where
  unit : (Arr.comp (H.unit)  (H.arr j.unit)) = F.unit
  split (X Y) : j.Dom X → j.Dom Y →
    (Arr.comp (H.split (j.ob X) (j.ob Y))  (H.arr (j.split X Y))) = F.split X Y

structure GeneratorIso (j : C.Map D) (H K : D.Map E) [H.PP] [K.PP]
    (a : C.Ob → E.Arr) : Prop where
  on (X) : j.Dom X → ((Arr.On (a X)  (H.ob (j.ob X))  (K.ob (j.ob X))))
  iso (X) : j.Dom X → (a X).Iso
  natural (f : C.Arr) : j.Dom f.src → j.Dom f.tgt →
    (Arr.comp (K.arr (j.arr f))  (a f.src)) = (Arr.comp (a f.tgt)  (H.arr (j.arr f)))
  cuts (X) : j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) = K.cut U

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Slice.Defs
section
namespace Conjectures.Bsd.SeedC03.Sheet

structure Slice (C : Sheet) where
  host : C.Ob
  mid : C.Ob
  obj : C.Ob
  i : C.Arr
  p : C.Arr

variable {C : Sheet}

namespace Slice

structure Valid (s : C.Slice) : Prop where
  i : (Arr.On (s.i)  (s.mid)  (s.host))
  p : (Arr.On (s.p)  (s.mid)  (s.obj))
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
  arr : (Arr.On (f)  (s.host)  (t.host))
  lo : f.map s.lo ≤ t.lo
  hi : f.map s.hi ≤ t.hi

structure Over (s t : C.Slice) (f g : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : (Arr.On (f)  (s.host)  (t.host))
  obj : (Arr.On (g)  (s.obj)  (t.obj))
  sq : ∃ h : C.Arr, ((Arr.On (h)  (s.mid)  (t.mid))) ∧
    (Arr.comp (f)  (s.i)) = (Arr.comp (t.i)  (h)) ∧ (Arr.comp (g)  (s.p)) = (Arr.comp (t.p)  (h))

def actChoice (s t : C.Slice) (f : C.Arr) : {g // (∃ g, Over s t f g) → Over s t f g} := by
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

def compositeChoice (s t : C.Slice) : {u // (∃ u, Flatten s t u) → Flatten s t u} := by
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
  plus s t := ⟨(HasPlus.plus (s.host)  (t.host)), (HasPlus.plus (s.mid)  (t.mid)), (HasPlus.plus (s.obj)  (t.obj)), (HasPlus.plus (s.i)  (t.i)), (HasPlus.plus (s.p)  (t.p))⟩

end Slice

def Ob.whole (X : C.Ob) : C.Slice := ⟨X, X, X, X.id, X.id⟩

def Ob.slice [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Slice :=
  ⟨X, X.sub hi, X.cell lo hi, X.incl hi, X.cls lo hi⟩

def Ob.subSlice [C.Reg] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X.sub U, X.sub U, X.incl U, (X.sub U).id⟩

def Ob.quotSlice [C.Coker] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X, X.quot U, X.id, X.proj U⟩

end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Abel.Window
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet}

structure Window (j : C.Map D) [j.PP] (I : Tile C) extends Slice D where
  dom : j.Dom I.X
  valid : toSlice.Valid
  eq_host : host = j.ob I.X
  eq_hi : toSlice.hi = j.cut I.hi
  eq_lo : toSlice.lo = j.cut I.lo

namespace Window

variable {j : C.Map D} [j.PP] {I : Tile C} (A : Window j I)

lemma i_on : (Arr.On (A.i)  (A.mid)  (j.ob I.X)) :=
  A.eq_host ▸ A.valid.i

lemma i_im : A.i.im = j.cut I.hi := A.eq_hi

def full (j : C.Map D) [j.PP] (X : C.Ob) (h : j.Dom X) : Window j (.all X) where
  toSlice := (j.ob X).whole
  dom := h
  valid := ⟨on_self _, on_self _, mono_id _, epi_id _⟩
  eq_host := rfl
  eq_hi := (im_id (j.ob X)).trans (Map.PP.full X h).symm
  eq_lo := by
    change (j.ob X).id.map ((j.ob X).id.ker) = j.cut ⊥
    rw [ker_id, map_bot]
    exact (Map.PP.bot (F := j)).symm

end Window

structure Book (j : C.Map D) [j.PP] [j.Total] where
  page (I : Tile C) : Window j I
  bij : Function.Bijective (fun I => (page I).obj)
  page_all (X : C.Ob) : page (.all X) = Window.full j X (Map.Total.all _)

variable {j : C.Map D} [j.PP] [j.Total]

def Book.idx (b : Book j) : Tile C ≃ D.Ob :=
  Equiv.ofBijective _ b.bij

lemma Book.idx_apply (b : Book j) (I) : b.idx I = (b.page I).obj := rfl

lemma Book.idx_all (b : Book j) (X : C.Ob) : b.idx (.all X) = j.ob X := by
  rw [idx_apply, b.page_all]
  rfl

lemma Book.injective (b : Book j) : Function.Injective j.ob := by
  intro X Y h
  rw [← b.idx_all, ← b.idx_all] at h
  exact Tile.all_injective (b.idx.injective h)

lemma Book.spans (b : Book j) : j.Spans where
  presents X := by
    obtain ⟨I, rfl⟩ := b.bij.2 X
    let A := b.page I
    exact ⟨I.X, A.dom, A.mid, A.i, A.p, A.i_on, A.valid.mono, A.valid.p, A.valid.epi⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

namespace Conjectures.Bsd.SeedC03.Sheet.Abel

lemma choose_fixed {α β : Type*} {Data : β → Type*} (P : ∀ b, Data b → Prop)
    {i : α → β} (hinj : Function.Injective i)
    (d : ∀ a, Data (i a)) (hd : ∀ a, P _ (d a)) (hex : ∀ b, ∃ v, P b v) :
    ∃ f : ∀ b, Data b, (∀ b, P b (f b)) ∧ ∀ a, f (i a) = d a := by
  have h (b) : ∃ v : Data b, P b v ∧ ∀ a, i a = b → HEq v (d a) := by
    by_cases e : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := e
      exact ⟨d a, hd a, fun _ e => by cases hinj e; rfl⟩
    · obtain ⟨v, hv⟩ := hex b
      exact ⟨v, hv, fun a h => (e ⟨a,h⟩).elim⟩
  choose f hf e using h
  exact ⟨f, hf, fun a => eq_of_heq (e _ a rfl)⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Slice.Lattice
section
namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Slice

theorem pull_mono (s : C.Slice) (h : U ≤ V) : s.pull U ≤ s.pull V :=
  s.i.map_mono (s.p.comap_mono h)

theorem push_mono (s : C.Slice) (h : U ≤ V) : s.push U ≤ s.push V :=
  s.p.map_mono (s.i.comap_mono h)

@[simp] theorem pull_bot (s : C.Slice) : s.pull ⊥ = s.lo := rfl

theorem lo_le_pull (s : C.Slice) (U : C.Cut) : s.lo ≤ s.pull U := s.pull_mono bot_le

theorem pull_le_hi (s : C.Slice) (U : C.Cut) : s.pull U ≤ s.hi := s.i.map_le_im _

theorem lo_le_hi (s : C.Slice) : s.lo ≤ s.hi := s.pull_le_hi ⊥

theorem lo_eq (s : C.Slice) : s.lo = s.i.map s.p.ker := rfl

theorem hi_eq (s : C.Slice) : s.hi = s.i.im := rfl

theorem push_sup (s : C.Slice) (hV : V ≤ s.hi) (U : C.Cut) : s.push (U ⊔ V) = s.push U ⊔ s.push V := by
  rw [push, s.i.comap_sup hV, Arr.map_sup]; rfl

theorem Rel.hi (h : s.Rel x y) : x ∈ s.hi := by
  obtain ⟨_, _, rfl, _⟩ := h
  exact s.i.apply_mem_im _

theorem rel_zero (s : C.Slice) : s.Rel 0 0 :=
  ⟨0, Cut.zero_mem _, map_zero _, map_zero _⟩

theorem Rel.add {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x + x') (y + y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z + z'), Cut.add_mem _ hz hz', map_add _ _ _, map_add _ _ _⟩

theorem Rel.neg (h : s.Rel x y) :
    s.Rel (-x) (-y) := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨(-z), Cut.neg_mem _ hz, map_neg _ _, map_neg _ _⟩

theorem Rel.sub {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x - x') (y - y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z - z'), Cut.sub_mem _ hz hz', map_sub _ _ _, map_sub _ _ _⟩

theorem rel_of_mem (hz : x ∈ s.mid.full) : s.Rel (s.i x) (s.p x) :=
  ⟨x, hz, rfl, rfl⟩

namespace Valid

variable (h : s.Valid)
include h

theorem hi_le : s.hi ≤ s.host.full := by
  rw [← h.i.tgt]
  exact s.i.im_le_full

theorem lo_le : s.lo ≤ s.host.full := s.lo_le_hi.trans h.hi_le

theorem pull_le (U : C.Cut) : s.pull U ≤ s.host.full := (s.pull_le_hi _).trans h.hi_le

theorem push_le (U : C.Cut) : s.push U ≤ s.obj.full := by
  rw [← h.p.tgt]
  exact s.p.map_le_full _

theorem p_src : s.p.src = s.i.src := h.p.src.trans h.i.src.symm

theorem pull_full : s.pull s.obj.full = s.hi := by
  rw [pull, Arr.comap_full h.p.tgt, h.p_src]; rfl

theorem pull_inf_full (U : C.Cut) : s.pull (U ⊓ s.obj.full) = s.pull U := by
  rw [pull, ← h.p.tgt, Arr.comap_inf_tgt]; rfl

theorem pull_inf (U V : C.Cut) : s.pull (U ⊓ V) = s.pull U ⊓ s.pull V := by
  rw [pull, Arr.comap_inf, h.mono.map_inf]; rfl

theorem pull_sup (U V : C.Cut) : s.pull (U ⊔ V) = s.pull U ⊔ s.pull V := by
  rw [pull, h.epi.comap_sup, Arr.map_sup]; rfl

theorem push_inf_hi (U : C.Cut) : s.push (U ⊓ s.hi) = s.push U := by
  rw [push, Arr.comap_inf, hi, Arr.comap_im, ← h.p_src, Arr.map_inf_src]; rfl

theorem comap_pull (U : C.Cut) : s.i.comap (s.pull U) = s.p.comap U := by
  apply h.mono.comap_map
  rw [← h.p_src]; exact s.p.comap_le_full _

theorem comap_lo : s.i.comap s.lo = s.p.ker := h.comap_pull ⊥

theorem push_inf (hV : s.lo ≤ V) (U : C.Cut) : s.push (U ⊓ V) = s.push U ⊓ s.push V := by
  have hl : s.p.ker ≤ s.i.comap V := h.comap_lo ▸ s.i.comap_mono hV
  rw [push, Arr.comap_inf, Arr.map_inf hl]; rfl

theorem pull_push' (U : C.Cut) : s.pull (s.push U) = U ⊓ s.hi ⊔ s.lo := by
  rw [pull, push, Arr.comap_map, Arr.map_sup, h.p_src, Arr.map_inf_src, Arr.map_comap,
    inf_comm, sup_comm]; rfl

theorem pull_push (hl : s.lo ≤ U) (hu : U ≤ s.hi) : s.pull (s.push U) = U := by
  rw [h.pull_push', inf_eq_left.mpr hu, sup_eq_left.mpr hl]

theorem push_pull' (U : C.Cut) : s.push (s.pull U) = U ⊓ s.obj.full := by
  rw [push, h.comap_pull, Arr.map_comap, h.epi.im, h.p.tgt, inf_comm]

theorem push_pull (hu : U ≤ s.obj.full) : s.push (s.pull U) = U := by
  rw [h.push_pull', inf_eq_left.mpr hu]

theorem pull_le_pull_iff (hu : U ≤ s.obj.full) : s.pull U ≤ s.pull V ↔ U ≤ V := by
  refine ⟨fun hle => ?_, s.pull_mono⟩
  have H := s.push_mono hle
  rwa [h.push_pull hu, h.push_pull', le_inf_iff, and_iff_left hu] at H

theorem pull_inj (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    s.pull U = s.pull V ↔ U = V := by
  rw [le_antisymm_iff, h.pull_le_pull_iff hu, h.pull_le_pull_iff hv, ← le_antisymm_iff]

theorem push_lo : s.push s.lo = ⊥ := h.push_pull bot_le

theorem push_bot : s.push ⊥ = ⊥ :=
  bot_unique ((s.push_mono bot_le).trans h.push_lo.le)

theorem push_hi : s.push s.hi = s.obj.full := h.pull_full ▸ h.push_pull le_rfl

theorem push_full : s.push s.host.full = s.obj.full := by
  rw [← h.push_inf_hi, inf_eq_right.mpr h.hi_le, h.push_hi]

theorem push_sup_lo (U : C.Cut) : s.push (U ⊔ s.lo) = s.push U := by
  rw [s.push_sup s.lo_le_hi, h.push_lo, sup_bot_eq]

theorem push_le_iff (hu : U ≤ s.hi) : s.push U ≤ V ↔ U ≤ s.pull V := by
  rw [← h.pull_le_pull_iff (h.push_le _), h.pull_push', inf_eq_left.mpr hu, sup_le_iff,
      and_iff_left (s.lo_le_pull V)]

theorem push_eq_bot_iff (hu : U ≤ s.hi) : s.push U = ⊥ ↔ U ≤ s.lo := by
  rw [← le_bot_iff, h.push_le_iff hu, pull_bot]

theorem push_le_push_iff (hu : U ≤ s.hi) (hl : s.lo ≤ V) :
    s.push U ≤ s.push V ↔ U ≤ V := by
  rw [h.push_le_iff hu, h.pull_push',
      sup_eq_left.mpr (le_inf hl s.lo_le_hi), le_inf_iff, and_iff_left hu]

theorem push_inj (lu : s.lo ≤ U) (hu : U ≤ s.hi) (lv : s.lo ≤ V) (hv : V ≤ s.hi) :
    s.push U = s.push V ↔ U = V := by
  rw [le_antisymm_iff, h.push_le_push_iff hu lv, h.push_le_push_iff hv lu, ← le_antisymm_iff]

theorem rel (z : C.El) : s.Rel (s.i z) (s.p z) :=
  ⟨s.mid.id z, Ob.id_mem _ _, Arr.apply_id h.i.src z, Arr.apply_id h.p.src z⟩

theorem host_mem (r : s.Rel x y) : x ∈ s.host.full := h.hi_le r.hi

theorem obj_mem (r : s.Rel x y) : y ∈ s.obj.full := by
  obtain ⟨_, _, _, rfl⟩ := r
  exact h.p.apply_mem _

theorem mem_hi : x ∈ s.hi ↔ ∃ y, s.Rel x y := by
  constructor
  · rintro ⟨z, _, rfl⟩
    exact ⟨_, h.rel z⟩
  · rintro ⟨_, r⟩
    exact r.hi

theorem exists_rel (hy : y ∈ s.obj.full) : ∃ x, s.Rel x y := by
  obtain ⟨z, _, rfl⟩ := h.epi.surj (by rw [h.p.tgt]; exact hy)
  exact ⟨_, h.rel z⟩

theorem unique {z : C.El} (r : s.Rel x y) (r' : s.Rel x z) : y = z := by
  unfold Rel at *
  rw [← h.i.src] at r r'
  obtain ⟨_, ha, rfl, rfl⟩ := r
  obtain ⟨_, hb, e, rfl⟩ := r'
  rw [h.mono.inj hb ha e]

theorem mem_pull : x ∈ s.pull U ↔ ∃ y ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hy, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.p.src]; exact hz, hy⟩, rfl⟩

theorem mem_push : y ∈ s.push U ↔ ∃ x ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hx, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.i.src]; exact hz, hx⟩, rfl⟩

theorem mem_lo : x ∈ s.lo ↔ s.Rel x 0 := by
  simp only [lo, h.mem_pull, Cut.mem_bot, exists_eq_left]

theorem mem_pull_iff (r : s.Rel x y) : x ∈ s.pull U ↔ y ∈ U := by
  rw [h.mem_pull]
  refine ⟨?_, fun hy => ⟨_, hy, r⟩⟩
  rintro ⟨z, hz, r'⟩
  rwa [h.unique r r']

theorem mem_push_iff (r : s.Rel x y) (hlo : s.lo ≤ U) : y ∈ s.push U ↔ x ∈ U := by
  rw [← h.mem_pull_iff r, h.pull_push', sup_eq_left.mpr (le_inf hlo s.lo_le_hi),
    Cut.mem_inf, and_iff_left r.hi]

theorem mem_lo_iff (r : s.Rel x y) : x ∈ s.lo ↔ y = 0 := h.mem_pull_iff r

theorem sub_mem_lo_iff {x' y' : C.El} (r : s.Rel x y) (r' : s.Rel x' y') :
    x - x' ∈ s.lo ↔ y = y' := by
  rw [h.mem_lo_iff (r.sub r'), sub_eq_zero]

end Valid
end Slice

namespace Ob
open Slice

@[simp] theorem host_whole (X : C.Ob) :
    (X.whole).host = X := rfl

@[simp] theorem mid_whole (X : C.Ob) :
    (X.whole).mid = X := rfl

@[simp] theorem obj_whole (X : C.Ob) :
    (X.whole).obj = X := rfl

@[simp] theorem i_whole (X : C.Ob) :
    (X.whole).i = X.id := rfl

@[simp] theorem p_whole (X : C.Ob) :
    (X.whole).p = X.id := rfl

@[simp] theorem valid_whole (X : C.Ob) : X.whole.Valid :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, X.mono_id, X.epi_id⟩

theorem rel_whole_iff : X.whole.Rel x y ↔ x = y ∧ x ∈ X.full := by
  constructor
  · rintro ⟨_, _, rfl, rfl⟩
    exact ⟨rfl, id_mem _ _⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, id_apply hx, id_apply hx⟩

theorem pull_whole (X : C.Ob) (U : C.Cut) : X.whole.pull U = U ⊓ X.full := by
  rw [pull, i_whole, p_whole, Arr.map_comap, im_id, inf_comm]

theorem push_whole (X : C.Ob) (U : C.Cut) : X.whole.push U = U ⊓ X.full :=
  pull_whole X U

@[simp] theorem lo_whole (X : C.Ob) : X.whole.lo = ⊥ := by rw [lo, pull_whole, bot_inf_eq]

@[simp] theorem hi_whole (X : C.Ob) : X.whole.hi = X.full := im_id X

section
variable [C.Reg]

@[simp] theorem host_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).host = X := rfl

@[simp] theorem mid_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).mid = X.sub U := rfl

@[simp] theorem obj_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).obj = X.sub U := rfl

@[simp] theorem i_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).i = X.incl U := rfl

@[simp] theorem p_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).p = (X.sub U).id := rfl

@[simp] theorem valid_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).Valid :=
  ⟨incl_on X U, ⟨rfl,rfl⟩, mono_incl X U, epi_id (X.sub U)⟩

theorem pull_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).pull V = (X.incl U).map V := by
  rw [pull, i_subSlice, p_subSlice, comap_id]
  exact Arr.map_inf_src _ _

theorem push_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).push V = (X.incl U).comap V := by
  rw [push, i_subSlice, p_subSlice, map_id]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

@[simp] theorem lo_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).lo = ⊥ := by
  rw [lo, pull_subSlice, Arr.map_bot]

theorem hi_subSlice (h : U ≤ X.full) : (X.subSlice U).hi = U := im_incl h
end

section
variable [C.Coker]

@[simp] theorem host_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).host = X := rfl

@[simp] theorem mid_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).mid = X := rfl

@[simp] theorem obj_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).obj = X.quot U := rfl

@[simp] theorem i_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).i = X.id := rfl

@[simp] theorem p_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).p = X.proj U := rfl

@[simp] theorem valid_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).Valid :=
  ⟨⟨rfl,rfl⟩, proj_on X U, mono_id X, epi_proj X U⟩

theorem pull_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).pull V = (X.proj U).comap V := by
  rw [pull, i_quotSlice, p_quotSlice, map_id, ← show (X.proj U).src.full = X.full by simp]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

theorem push_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).push V = (X.proj U).map V := by
  rw [push, i_quotSlice, p_quotSlice, comap_id]
  simpa only [src_proj] using Arr.map_inf_src (X.proj U) V

theorem lo_quotSlice (h : U ≤ X.full) : (X.quotSlice U).lo = U := by
  rw [lo, pull_quotSlice, Arr.comap_bot, ker_proj h]

@[simp] theorem hi_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).hi = X.full := im_id X
end

section
variable [C.Ab]

@[simp] theorem host_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).host = X := rfl

@[simp] theorem mid_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).mid = X.sub V := rfl

@[simp] theorem obj_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).obj = X.cell U V := rfl

@[simp] theorem i_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).i = X.incl V := rfl

@[simp] theorem p_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).p = X.cls U V := rfl

@[simp] theorem valid_slice (X : C.Ob) (U V : C.Cut) : (X.slice U V).Valid :=
  ⟨incl_on X V, ⟨src_cls X U V, tgt_cls X U V⟩, mono_incl X V, epi_cls X U V⟩

theorem lo_slice (h : U ≤ V) (hv : V ≤ X.full) : (X.slice U V).lo = U :=
  map_ker_cls h hv

theorem hi_slice (hv : V ≤ X.full) : (X.slice U V).hi = V := im_incl hv
end

end Ob
end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Abel.Class
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I : Tile C}
variable {j : C.Map D} [j.PP] {x y : D.El}

namespace Window

open Classical in

def cls (A : Window j I) (x : D.El) : D.El :=
  if h : x ∈ A.hi then (A.valid.mem_hi.mp h).choose else 0

variable (A : Window j I)

lemma rel_cls (hx : x ∈ j.cut I.hi) : A.Rel x (A.cls x) := by
  rw [← A.eq_hi] at hx
  unfold cls
  rw [dite_eq_left hx]
  exact Exists.choose_spec _

lemma of_rel (r : A.Rel x y) : x ∈ j.cut I.hi ∧ A.cls x = y := by
  have h := A.eq_hi ▸ r.hi
  exact ⟨h, A.valid.unique (A.rel_cls h) r⟩

lemma cls_i (x) : A.cls (A.i x) = A.p x :=
  (A.of_rel (A.valid.rel x)).2

lemma surj (hx : x ∈ A.obj.full) : ∃ y ∈ j.cut I.hi, A.cls y = x := by
  obtain ⟨y, r⟩ := A.valid.exists_rel hx
  exact ⟨y, A.of_rel r⟩

lemma mem (hx : x ∈ j.cut I.hi) : A.cls x ∈ A.obj.full :=
  A.valid.obj_mem (A.rel_cls hx)

lemma add (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    A.cls (x + y) = A.cls x + A.cls y :=
  (A.of_rel ((A.rel_cls hx).add (A.rel_cls hy))).2

lemma ker (hx : x ∈ j.cut I.hi) : A.cls x = 0 ↔ x ∈ j.cut I.lo := by
  rw [← A.eq_lo]
  exact (A.valid.mem_lo_iff (A.rel_cls hx)).symm

lemma sub_lo (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    x - y ∈ j.cut I.lo ↔ A.cls x = A.cls y := by
  rw [← A.eq_lo]
  exact A.valid.sub_mem_lo_iff (A.rel_cls hx) (A.rel_cls hy)

lemma mem_pull {U : D.Cut} (hx : x ∈ j.cut I.hi) :
    x ∈ A.pull U ↔ A.cls x ∈ U :=
  A.valid.mem_pull_iff (A.rel_cls hx)

lemma pull_hi (U : D.Cut) : A.pull U ≤ j.cut I.hi :=
  A.eq_hi ▸ A.pull_le_hi U

lemma pull_lo (U : D.Cut) : j.cut I.lo ≤ A.pull U :=
  A.eq_lo ▸ A.lo_le_pull U

lemma full_cls {X : C.Ob} (d : j.Dom X) (hx : x ∈ (j.ob X).full) :
    (full j X d).cls x = x :=
  ((full j X d).of_rel (rel_whole_iff.mpr ⟨rfl, hx⟩)).2

lemma full_pull {X : C.Ob} (d : j.Dom X) {U : D.Cut} (hu : U ≤ (j.ob X).full) :
    (full j X d).pull U = U :=
  (pull_whole (j.ob X) U).trans (inf_eq_left.mpr hu)

def canon [D.Ab] (d : j.Dom I.X) : Window j I where
  toSlice := (j.ob I.X).slice (j.cut I.lo) (j.cut I.hi)
  dom := d
  valid := valid_slice ..
  eq_host := rfl
  eq_hi := hi_slice (j.cut_le_full d I.bound)
  eq_lo := lo_slice (j.cut_mono I.led) (j.cut_le_full d I.bound)

end Window

lemma reflect_eq [j.Reflects] {X : C.Ob} (d : j.Dom X)
    {U V} (hu : U ≤ X.full) (hv : V ≤ X.full) (e : j.cut U = j.cut V) : U = V :=
  le_antisymm (Map.Reflects.le_of d hu hv (le_of_eq e))
    (Map.Reflects.le_of d hv hu (le_of_eq e.symm))

lemma has_window (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (X : D.Ob) :
    ∃ I, ∃ A : Window j I, A.obj = X := by
  obtain ⟨Y, d, P, i, p, hi, mi, hp, ep⟩ := j.presents X
  let s : Slice D := {host := j.ob Y, obj := X, mid := P, i := i, p := p}
  have h : s.Valid := ⟨hi, hp, mi, ep⟩
  obtain ⟨U, hu, eu⟩ := Map.CutSurj.cut_surj Y d _ h.hi_le
  obtain ⟨L, hl, el⟩ := Map.CutSurj.cut_surj Y d _ h.lo_le
  have le : L ≤ U :=
    Map.Reflects.le_of d hl hu (by rw [el,eu]; exact s.lo_le_hi)
  exact ⟨⟨Y, U, L, le, hu⟩, ⟨s, d, h, rfl, eu.symm, el.symm⟩, rfl⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Test
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

structure Test (A : Window j I) (B : Window j J) (f : D.Arr)
    (T : Tile C) (a b : C.Arr) : Prop where
  on : (Arr.On (f)  (A.obj)  (B.obj))
  dom : j.Dom T.X
  left : Leg T I a
  right : Leg T J b
  eval {x : D.El} : x ∈ j.cut T.hi →
    f (A.cls (j.arr a x)) = B.cls (j.arr b x)

omit [j.PP] in
lemma arr_comp_on {X Y Z} (ha : (Arr.On (a)  (X)  (Y))) (hb : (Arr.On (b)  (Y)  (Z)))
    (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    j.arr ((Arr.comp (b)  (a))) = (Arr.comp (j.arr b)  (j.arr a)) :=
  j.arr_comp (ha.tgt.trans hb.src.symm) (ha.src ▸ dx) (ha.tgt ▸ dy) (hb.tgt ▸ dz)

lemma cut_map_on {X Y} {U : C.Cut} (ha : (Arr.On (a)  (X)  (Y)))
    (dx : j.Dom X) (dy : j.Dom Y) (hu : U ≤ X.full) :
    j.cut (a.map U) = (j.arr a).map (j.cut U) :=
  j.cut_map (ha.src ▸ dx) (ha.tgt ▸ dy) (ha.src ▸ hu)

lemma Leg.mem (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (hx : x ∈ j.cut T.hi) : j.arr a x ∈ j.cut I.hi :=
  j.cut_mono ha.hi (by
    rw [cut_map_on ha.on dt di T.bound]
    exact mem_map_of_mem _ hx)

lemma Leg.cover (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ j.cut I.hi) :
    ∃ z ∈ j.cut T.hi, j.arr a z = x := by
  rw [← cov, cut_map_on ha.on dt di T.bound] at hx
  exact mem_map.mp hx

lemma Window.cover (A : Window j I) (ha : Leg T I a) (dt : j.Dom T.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ A.obj.full) :
    ∃ z ∈ j.cut T.hi, A.cls (j.arr a z) = x := by
  obtain ⟨y, hy, rfl⟩ := A.surj hx
  obtain ⟨z, hz, rfl⟩ := ha.cover dt A.dom cov hy
  exact ⟨z, hz, rfl⟩

lemma Tile.cover_id (I : Tile C) : I.X.id.map I.hi = I.hi :=
  (map_id _ _).trans (inf_eq_left.mpr I.bound)

namespace Test

lemma in_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr a z ∈ j.cut I.hi :=
  h.left.mem h.dom A.dom hz

lemma out_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr b z ∈ j.cut J.hi :=
  h.right.mem h.dom B.dom hz

lemma unique (h : Test A B f T a b) (k : Test A B g T a b)
    (cov : a.map T.hi = I.hi) : f = g := by
  apply h.on.ext k.on
  intro x hx
  obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
  rw [h.eval hz, k.eval hz]

lemma pre (h : Test A B f T a b) (ds : j.Dom S.X) (hs : Leg S T s) :
    Test A B f S ((Arr.comp (a)  (s))) ((Arr.comp (b)  (s))) where
  on := h.on
  dom := ds
  left := h.left.comp hs
  right := h.right.comp hs
  eval hz := by
    rw [arr_comp_on hs.on h.left.on ds h.dom A.dom,
        arr_comp_on hs.on h.right.on ds h.dom B.dom]
    exact h.eval (hs.mem ds h.dom hz)

lemma identity (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    Test A A A.obj.id T a a :=
  ⟨on_self _, dt, ha, ha, fun hz => id_apply (A.mem (ha.mem dt A.dom hz))⟩

lemma id (A : Window j I) : Test A A A.obj.id I I.X.id I.X.id :=
  identity A A.dom (.id _)

lemma comp (k : Test B L g T b c) (h : Test A B f T a b) :
    Test A L ((Arr.comp (g)  (f))) T a c :=
  ⟨k.on.comp h.on, h.dom, h.left, k.right, fun hz => by
    rw [comp_apply, h.eval hz, k.eval hz]⟩

lemma add (h : Test A B f T a b) (k : Test A B g T a c) :
    Test A B (f + g) T a (b + c) :=
  ⟨⟨h.on.src, h.on.tgt⟩, h.dom, h.left, h.right.add k.right, fun hz => by
    have hb := h.right.on
    have par := hb.par k.right.on
    rw [add_apply (h.on.par k.on), h.eval hz, k.eval hz,
      j.arr_add par (hb.src ▸ h.dom) (hb.tgt ▸ B.dom),
      (add_apply) (j.arr_par par), B.add (h.out_mem hz) (k.out_mem hz)]⟩

lemma full {X Y} (dx : j.Dom X) (dy : j.Dom Y) (ha : (Arr.On (a)  (X)  (Y))) :
    Test (.full j X dx) (.full j Y dy) (j.arr a) (.all X) X.id a :=
  ⟨j.arr_on ha, dx, Leg.id _, (Carries.all ha).toLeg, fun {z} hz => by
    rw [Tile.all_hi, j.cut_full dx] at hz
    rw [j.arr_id dx, id_apply hz, Window.full_cls dx hz,
      Window.full_cls dy ((j.arr_on ha).apply_mem z)]⟩

end Test

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Core
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

def nullCut (T I : Tile C) (a : C.Arr) : C.Cut :=
  T.hi ⊓ a.comap I.lo

lemma null_hi (T I : Tile C) (a : C.Arr) : nullCut T I a ≤ T.hi :=
  inf_le_left

lemma mem_null (ha : (Arr.On (a)  (T.X)  (I.X))) {u : C.El} :
    u ∈ nullCut T I a ↔ u ∈ T.hi ∧ a u ∈ I.lo := by
  unfold nullCut
  rw [Cut.mem_inf, mem_comap, ha.src]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, T.bound h.1, h.2⟩⟩

lemma Window.mem_null (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    z ∈ j.cut (nullCut T I a) ↔ z ∈ j.cut T.hi ∧ A.cls (j.arr a z) = 0 := by
  have le : a.comap I.lo ≤ T.X.full := ha.on.src ▸ comap_le_full ..
  rw [nullCut, j.cut_inf dt T.bound le,
    j.cut_comap (ha.on.src ▸ dt) (ha.on.tgt ▸ A.dom) (ha.on.tgt ▸ I.low),
    Cut.mem_inf, mem_comap, (j.arr_on ha.on).src]
  apply and_congr_right
  intro hz
  rw [A.ker (ha.mem dt A.dom hz), and_iff_right (j.cut_le_full dt T.bound hz)]

lemma Test.compat [j.Reflects] (h : Test A B f T a b) :
    nullCut T I a ≤ nullCut T J b := by
  apply Map.Reflects.le_of h.dom ((null_hi ..).trans T.bound) ((null_hi ..).trans T.bound)
  intro z hz
  obtain ⟨hz, zero⟩ := (A.mem_null h.dom h.left).mp hz
  exact (B.mem_null h.dom h.right).mpr ⟨hz, by rw [← h.eval hz, zero, map_zero]⟩

def kerCore (T J : Tile C) (a b : C.Arr) : C.Cut :=
  a.map (nullCut T J b)

def imCore (T J : Tile C) (b : C.Arr) : C.Cut :=
  b.map T.hi ⊔ J.lo

lemma Leg.ker_hi (ha : Leg T I a) (J : Tile C) (b : C.Arr) :
    kerCore T J a b ≤ I.hi :=
  (a.map_mono (null_hi ..)).trans ha.hi

lemma Leg.im_hi (hb : Leg T J b) :
    imCore T J b ≤ J.hi :=
  sup_le hb.hi J.led

namespace Test

lemma ker_bound (h : Test A B f T a b) :
    kerCore T J a b ≤ I.X.full :=
  (h.left.ker_hi J b).trans I.bound

lemma im_bound (h : Test A B f T a b) :
    imCore T J b ≤ J.X.full :=
  h.right.im_hi.trans J.bound

lemma pull_ker (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    A.pull f.ker = j.cut (kerCore T J a b) := by
  rw [kerCore, cut_map_on h.left.on h.dom A.dom ((null_hi ..).trans T.bound)]
  have iff (z) (hz : z ∈ j.cut T.hi) :
      j.arr a z ∈ A.pull f.ker ↔ z ∈ j.cut (nullCut T J b) := by
    have ha := h.in_mem hz
    rw [A.mem_pull ha, mem_ker, h.on.src, and_iff_right (A.mem ha),
      h.eval hz, B.mem_null h.dom h.right, and_iff_right hz]
  apply le_antisymm
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := h.left.cover h.dom A.dom cov (A.pull_hi _ hx)
    exact mem_map_of_mem _ ((iff z hz).mp hx)
  · apply map_le_iff.mpr
    intro z hz
    exact (iff z (j.cut_mono (null_hi ..) hz)).mpr hz

lemma pull_im (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    B.pull f.im = j.cut (imCore T J b) := by
  rw [imCore, j.cut_sup, cut_map_on h.right.on h.dom B.dom T.bound]
  apply le_antisymm
  · intro y hy
    have hy' := B.pull_hi _ hy
    rw [B.mem_pull hy', mem_im, h.on.src] at hy
    obtain ⟨x, hx, e⟩ := hy
    obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
    rw [h.eval hz] at e
    have hsub := (B.sub_lo hy' (h.out_mem hz)).mpr e.symm
    exact Cut.mem_sup.mpr ⟨_, mem_map_of_mem _ hz, _, hsub, add_sub_cancel _ _⟩
  · refine sup_le (map_le_iff.mpr ?_) (B.pull_lo _)
    intro z hz
    rw [B.mem_pull (h.out_mem hz), ← h.eval hz]
    exact apply_mem_im ..

lemma exact_core [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi) (ex : Exact f g) :
    imCore T J b = kerCore S K c d := by
  apply reflect_eq B.dom h.im_bound k.ker_bound
  rw [← h.pull_im cov, ← k.pull_ker cov', ex.eq]

lemma of_exact_core (h : Test A B f T a b) (cov : a.map T.hi = I.hi)
    {d} (k : Test B L g S c d) (cov' : c.map S.hi = J.hi)
    (e : imCore T J b = kerCore S K c d) : Exact f g := by
  refine ⟨h.on.tgt.trans k.on.src.symm, ?_⟩
  apply (B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) (k.on.src ▸ g.ker_le_full)).mp
  rw [h.pull_im cov, k.pull_ker cov', e]

lemma mono_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Mono ↔ kerCore T J a b = I.lo := by
  rw [Mono, ← A.valid.pull_inj (h.on.src ▸ f.ker_le_full) bot_le,
      h.pull_ker cov, Slice.pull_bot, A.eq_lo]
  exact ⟨reflect_eq A.dom h.ker_bound I.low, congrArg _⟩

lemma epi_iff [j.Reflects] (h : Test A B f T a b) (cov : a.map T.hi = I.hi) :
    f.Epi ↔ imCore T J b = J.hi := by
  rw [Epi, h.on.tgt, ← B.valid.pull_inj (h.on.tgt ▸ f.im_le_full) le_rfl,
      h.pull_im cov, B.valid.pull_full, B.eq_hi]
  exact ⟨reflect_eq B.dom h.im_bound J.bound, congrArg _⟩

end Test

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Descend
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma realize_leg (A : Window j I) (dt : j.Dom T.X)
    (ha : Leg T I a) (i : D.Arr) (hi : i.im = j.cut T.hi) :
    ∃ r, ((Arr.On (r)  (i.src)  (A.obj))) ∧ ∀ x, r x = A.cls (j.arr a (i x)) := by
  have tgt : ((Arr.comp (j.arr a)  (i))).tgt = A.i.tgt :=
    (j.arr_on ha.on).tgt.trans A.i_on.tgt.symm
  have le : ((Arr.comp (j.arr a)  (i))).im ≤ A.i.im := by
    rw [A.i_im]
    exact map_le_iff.mpr (fun x _ => ha.mem dt A.dom (hi ▸ i.apply_mem_im x))
  obtain ⟨g, hg, e⟩ := (exists_comp_eq_iff A.valid.mono tgt).mpr le
  exact ⟨(Arr.comp (A.p)  (g)), ⟨hg.src, A.valid.p.tgt⟩, fun x => by
    rw [← comp_apply (j.arr a), ← e, comp_apply, comp_apply, A.cls_i]⟩

variable [D.Reg]

lemma descend (A : Window j I) (B : Window j J) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) (cov : a.map T.hi = I.hi)
    (compat : nullCut T I a ≤ nullCut T J b) :
    ∃ f, Test A B f T a b := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have epi : r.Epi := by
    apply epi_iff.mpr
    intro x hx
    obtain ⟨z, hz, rfl⟩ := A.cover ha dt cov (hr.tgt ▸ hx)
    obtain ⟨y, hy, rfl⟩ := mem_im.mp (hi.symm ▸ hz)
    exact ⟨y, hr.src ▸ hy, er y⟩
  have src := hs.src.trans hr.src.symm
  have le : r.ker ≤ s.ker := by
    intro x hx
    rw [mem_ker, er] at hx
    have hh := (A.mem_null dt ha).mpr ⟨hi ▸ i.apply_mem_im x, hx.2⟩
    rw [mem_ker, src, es]
    exact ⟨hx.1, ((B.mem_null dt hb).mp (j.cut_mono compat hh)).2⟩
  obtain ⟨f, on, e⟩ := (exists_eq_comp_iff epi src).mpr le
  rw [hr.tgt, hs.tgt] at on
  refine ⟨f, on, dt, ha, hb, ?_⟩
  intro z hz
  rw [← hi] at hz
  obtain ⟨y, _, rfl⟩ := mem_im.mp hz
  rw [← er, ← comp_apply, e, es]

lemma solution (hf : (Arr.On (f)  (A.obj)  (B.obj))) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ V : D.Cut, ∀ z, z ∈ V ↔ z ∈ j.cut T.hi ∧
      f (A.cls (j.arr a z)) = B.cls (j.arr b z) := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have e (x) : x ∈ ((Arr.comp (f)  (r)) - s).ker ↔ x ∈ i.src.full ∧
      f (A.cls (j.arr a (i x))) = B.cls (j.arr b (i x)) := by
    rw [mem_ker, src_sub, src_comp, hr.src, sub_apply ((hf.comp hr).par hs),
      comp_apply, er, es, zeroDiff]
  refine ⟨i.map ((Arr.comp (f)  (r)) - s).ker, fun z => ?_⟩
  rw [← hi, mem_im, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [e] at hx
    exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, eq⟩
    exact ⟨x, (e x).mpr ⟨hx, eq⟩, rfl⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Universal
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma cut_pair (di : j.Dom I.X) (dj : j.Dom J.X)
    (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut J.hi) :
    ∃ z ∈ j.cut ((HasPlus.plus (I)  (J))).hi,
      j.arr (I.X.fst J.X) z = x ∧ j.arr (I.X.snd J.X) z = y := by
  have h := zip_mem_box_of_mem (j.ob I.X) (j.ob J.X) hx hy
  rw [← j.addator_box di dj I.bound J.bound] at h
  obtain ⟨z, hz, e⟩ := mem_map.mp h
  refine ⟨z, hz, ?_, ?_⟩
  · rw [← j.fst_addator, comp_apply, e, fst_zip]
    exact id_apply (j.cut_le_full di I.bound hx)
  · rw [← j.snd_addator, comp_apply, e, snd_zip]
    exact id_apply (j.cut_le_full dj J.bound hy)

lemma Leg.pair (ha : Leg S I a) (hb : Leg S J b) :
    Leg S ((HasPlus.plus (I)  (J))) (a.pair b) :=
  ⟨ha.on.pair hb.on, map_le_iff.mpr fun _ hx => by
    rw [ha.on.pair_apply hb.on]
    exact zip_mem_box_of_mem _ _ (ha.num hx) (hb.num hx)⟩

variable [j.Embeds] [D.Reg]

private lemma restrict_solution (hf : (Arr.On (f)  (A.obj)  (B.obj))) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ U, U ≤ T.hi ∧
      (∀ z, z ∈ j.cut U ↔ z ∈ j.cut T.hi ∧
        f (A.cls (j.arr a z)) = B.cls (j.arr b z)) ∧
      ∀ S s, Leg S T s → Test A B f S ((Arr.comp (a)  (s))) ((Arr.comp (b)  (s))) → s.map S.hi ≤ U := by
  obtain ⟨V, h⟩ := solution (A := A) (B := B) hf dt ha hb
  have le : V ≤ j.cut T.hi := fun z hz => ((h z).mp hz).1
  obtain ⟨U, hu, rfl⟩ := Map.CutSurj.cut_surj _ dt V (le.trans (j.cut_le_full dt T.bound))
  refine ⟨U, Map.Reflects.le_of dt hu T.bound le, h, ?_⟩
  intro S s hs t
  apply Map.Reflects.le_of dt (hs.hi.trans T.bound) hu
  rw [cut_map_on hs.on t.dom dt S.bound]
  apply map_le_iff.mpr
  intro z hz
  have e := t.eval hz
  rw [arr_comp_on hs.on ha.on t.dom dt A.dom, arr_comp_on hs.on hb.on t.dom dt B.dom] at e
  exact (h _).mpr ⟨hs.mem t.dom dt hz, e⟩

private lemma lift_test (A : Window j I) (B : Window j J)
    (hf : (Arr.On (f)  (A.obj)  (B.obj))) (ds : j.Dom S.X) (hc : Leg S I c) :
    ∃ T a b, Test A B f T ((Arr.comp (c)  (a))) b ∧ Leg T S a ∧ a.map T.hi = S.hi ∧
    ∀ R u v, Leg R S u → Test A B f R ((Arr.comp (c)  (u))) v →
        ∃ s, Leg R T s ∧ (Arr.comp (a)  (s)) = u ∧ (Arr.comp (b)  (s)) = v := by
  let a := S.X.fst J.X
  let b := S.X.snd J.X
  have ha : Leg ((HasPlus.plus (S)  (J))) S a := (Carries.fst S J).toLeg
  have hb : Leg ((HasPlus.plus (S)  (J))) J b := (Carries.snd S J).toLeg
  have d : j.Dom ((HasPlus.plus (S)  (J))).X := j.dom_plus ds B.dom
  obtain ⟨U, hu, sol, factor⟩ :=
    restrict_solution (A := A) (B := B) hf d (hc.comp ha) hb
  let T := Tile.sub _ _ (hu.trans ((HasPlus.plus (S)  (J))).bound)
  have ha' : Leg T S a := ⟨ha.on, (a.map_mono hu).trans ha.hi⟩
  have hb' : Leg T J b := ⟨hb.on, (b.map_mono hu).trans hb.hi⟩
  refine ⟨T, a, b, ⟨hf, d, hc.comp ha', hb', fun hz => ((sol _).mp hz).2⟩,
    ha', le_antisymm ha'.hi ?_, ?_⟩
  · apply Map.Reflects.le_of ds S.bound (ha'.hi.trans S.bound)
    rw [cut_map_on ha'.on d ds T.bound]
    intro x hx
    obtain ⟨y, hy, e⟩ := B.surj (hf.apply_mem (A.cls (j.arr c x)))
    obtain ⟨z, hz, e1, e2⟩ := cut_pair ds B.dom hx hy
    refine mem_map.mpr ⟨z, (sol z).mpr ⟨hz, ?_⟩, e1⟩
    change j.arr a z = x at e1
    change j.arr b z = y at e2
    rw [arr_comp_on ha.on hc.on d ds A.dom, comp_apply, e1, e2, e]
  · intro R u v hul t
    have hs := hul.pair t.right
    have hv := t.right.on
    have eu : (Arr.comp (a)  (u.pair v)) = u := fst_comp_pair hul.on.tgt hv.tgt
    have ev : (Arr.comp (b)  (u.pair v)) = v :=
      snd_comp_pair hul.on.tgt hv.tgt (hul.on.src.trans hv.src.symm)
    exact ⟨_, ⟨hs.on, factor _ _ hs (by rw [comp_assoc, eu, ev]; exact t)⟩, eu, ev⟩

lemma universal_test (A : Window j I) (B : Window j J) (hf : (Arr.On (f)  (A.obj)  (B.obj))) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi ∧
    ∀ S u v, Test A B f S u v → ∃ s, Leg S T s ∧ (Arr.comp (a)  (s)) = u ∧ (Arr.comp (b)  (s)) = v := by
  obtain ⟨T, a, b, h, ha, cov, factor⟩ := lift_test A B hf A.dom (.id I)
  rw [id_comp ha.on.tgt] at h
  exact ⟨T, a, b, h, cov, fun _ _ _ t =>
    factor _ _ _ t.left (by rw [id_comp t.left.on.tgt]; exact t)⟩

lemma has_test (A : Window j I) (B : Window j J) (hf : (Arr.On (f)  (A.obj)  (B.obj))) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi := by
  obtain ⟨T,a,b,h,cov,_⟩ := universal_test A B hf
  exact ⟨T,a,b,h,cov⟩

lemma joint_comp (A : Window j I) (B : Window j J) (L : Window j K)
    (hf : (Arr.On (f)  (A.obj)  (B.obj))) (hg : (Arr.On (g)  (B.obj)  (L.obj))) :
    ∃ T a b c, Test A B f T a b ∧ Test B L g T b c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test B L hg h.dom h.right
  exact ⟨T, (Arr.comp (u)  (s)), (Arr.comp (v)  (s)), c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

lemma joint_add (A : Window j I) (B : Window j J)
    (hf : (Arr.On (f)  (A.obj)  (B.obj))) (hg : (Arr.On (g)  (A.obj)  (B.obj))) :
    ∃ T a b c, Test A B f T a b ∧ Test A B g T a c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test A B hg h.dom h.left
  exact ⟨T, (Arr.comp (u)  (s)), (Arr.comp (v)  (s)), c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Follow
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} {j : C.Map D} [j.PP] {F : C.Map E} [F.PP]

structure PairWin (j : C.Map D) [j.PP] (F : C.Map E) [F.PP] where
  tile : Tile C
  src : Window j tile
  tgt : Window F tile

structure Follows (P Q : PairWin j F) (f : D.Arr) (g : E.Arr) : Prop where
  src : (Arr.On (f)  (P.src.obj)  (Q.src.obj))
  tgt : (Arr.On (g)  (P.tgt.obj)  (Q.tgt.obj))
  tests {T a b} : Test P.src Q.src f T a b → Test P.tgt Q.tgt g T a b

variable [D.Reg] [j.Embeds] {P Q R : PairWin j F} {f f' : D.Arr} {g g' : E.Arr}

lemma has_follower [E.Reg] (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) (P Q : PairWin j F)
    (hf : (Arr.On (f)  (P.src.obj)  (Q.src.obj))) : ∃ g, Follows P Q f g := by
  obtain ⟨T, a, b, h, cov, factor⟩ := universal_test P.src Q.src hf
  obtain ⟨g, hg⟩ :=
    descend P.tgt Q.tgt (dom h.dom) h.left h.right cov h.compat
  refine ⟨g, hf, hg.on, ?_⟩
  intro S u v t
  obtain ⟨s, hs, rfl, rfl⟩ := factor S u v t
  exact hg.pre (dom t.dom) hs

namespace Follows

omit [D.Reg] [j.Embeds] in
lemma id (h : Follows P P P.src.obj.id g) : g = P.tgt.obj.id :=
  (h.tests (.id P.src)).unique (.id P.tgt) P.tile.cover_id

lemma add (h : Follows P Q f g) (k : Follows P Q f' g')
    {r} (l : Follows P Q (f + f') r) : r = g + g' := by
  obtain ⟨_,_,_,_,u,v,cov⟩ := joint_add P.src Q.src h.src k.src
  exact (l.tests (u.add v)).unique ((h.tests u).add (k.tests v)) cov

lemma comp (h : Follows P Q f g) (k : Follows Q R f' g')
    {r} (l : Follows P R ((Arr.comp (f')  (f))) r) : r = (Arr.comp (g')  (g)) := by
  obtain ⟨_,_,_,_,u,v,cov⟩ := joint_comp P.src Q.src R.src h.src k.src
  exact (l.tests (v.comp u)).unique ((k.tests v).comp (h.tests u)) cov

lemma exactPair (h : Follows P Q f g) (k : Follows Q R f' g')
    (ex : Exact f f') : Exact g g' := by
  obtain ⟨_,_,_,u,cov⟩ := has_test P.src Q.src h.src
  obtain ⟨_,_,_,v,cov'⟩ := has_test Q.src R.src k.src
  exact (h.tests u).of_exact_core cov (k.tests v) cov' (u.exact_core cov v cov' ex)

end Follows

def PairWin.full {X} (d : j.Dom X) (d' : F.Dom X) : PairWin j F :=
  ⟨.all X, .full j X d, .full F X d'⟩

omit [D.Reg] [j.Embeds] in
lemma Follows.full {a : C.Arr} {dx dy dx' dy'}
    (h : Follows (j := j) (F := F)
      (.full (X := a.src) dx dx') (.full (X := a.tgt) dy dy') (j.arr a) g) :
    g = F.arr a :=
  (h.tests (.full dx dy a.on_self)).unique (.full dx' dy' a.on_self)
    (Tile.all a.src).cover_id

lemma Follows.full_im {X} {d : j.Dom X} {d' : F.Dom X}
    (h : Follows P (.full d d') f g) {U} (hu : U ≤ X.full) (im : f.im = j.cut U) :
    g.im = F.cut U := by
  have hf : (Arr.On (f)  (P.src.obj)  (j.ob X)) := h.src
  obtain ⟨T,a,b,t,cov⟩ := has_test P.src (.full j X d) hf
  have t' : Test P.tgt (.full F X d') g T a b := h.tests t
  have e : U = imCore T (.all X) b := by
    apply reflect_eq d hu t.im_bound
    rw [← im, ← t.pull_im cov, Window.full_pull d (hf.tgt ▸ f.im_le_full)]
  have hg : (Arr.On (g)  (P.tgt.obj)  (F.ob X)) := h.tgt
  rw [e, ← t'.pull_im cov, Window.full_pull d' (hg.tgt ▸ g.im_le_full)]

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Extend
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} [D.Ab] [E.Ab]
variable (j : C.Map D) [j.PP] [j.Embeds] [j.Spans]
variable (F : C.Map E) [F.PP]

omit [D.Ab] in
lemma choose_pair (inj : Set.InjOn j.ob {X | j.Dom X})
    (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) :
    ∃ P : D.Ob → PairWin j F, (∀ Z, (P Z).src.obj = Z) ∧
      ∀ X (d : j.Dom X), P (j.ob X) = .full d (dom d) := by
  have ij : Function.Injective (fun x : {X // j.Dom X} => j.ob x.val) :=
    fun x y h => Subtype.ext (inj x.property y.property h)
  have exists_pair (Z) : ∃ w : PairWin j F, w.src.obj = Z := by
    obtain ⟨I,A,h⟩ := has_window j Z
    exact ⟨⟨I,A,.canon (dom A.dom)⟩, h⟩
  obtain ⟨P, hP, h⟩ := choose_fixed (Data := fun _ => PairWin j F)
    (fun Z w => w.src.obj = Z) ij (fun x => .full x.property (dom x.property))
    (fun _ => rfl) exists_pair
  exact ⟨P, hP, fun X d => h ⟨X,d⟩⟩

omit [j.Spans] in
lemma make_map (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X)
    (P : D.Ob → PairWin j F) (hP : ∀ Z, (P Z).src.obj = Z) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.MidExact), (∀ Z, H.ob Z = (P Z).tgt.obj) ∧
      ∀ f, Follows (P f.src) (P f.tgt) f (H.arr f) := by
  choose r hr using fun f : D.Arr =>
    has_follower dom (P f.src) (P f.tgt) (f := f) ⟨(hP _).symm, (hP _).symm⟩
  let H : D.Map E := {
    Dom := fun _ => True
    dom_zero := trivial
    dom_plus := fun _ _ => trivial
    dom_iso := fun _ _ => trivial
    ob := fun Z => (P Z).tgt.obj
    arr := r
    src_arr := fun f => (hr f).tgt.src
    tgt_arr := fun f => (hr f).tgt.tgt
    arr_id' := fun Z _ => Follows.id (by rw [hP]; exact hr Z.id)
    arr_add' := fun f g par _ _ =>
      (hr f).add (by rw [par.src,par.tgt]; exact hr g) (hr (f + g))
    arr_comp' := fun g f mid _ _ _ =>
      (hr f).comp (R := P g.tgt) (by rw [mid]; exact hr g) (hr ((Arr.comp (g)  (f)))) }
  refine ⟨H, ⟨fun _ => trivial⟩, ⟨?_⟩, fun _ => rfl, hr⟩
  intro f g h _ _ _
  exact (hr f).exactPair (R := P g.tgt) (by rw [h.mid]; exact hr g) h

lemma extend_aux (inj : Set.InjOn j.ob {X | j.Dom X})
    (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X)
    (pp : ∀ H : D.Map E, H.Total → H.MidExact → Nonempty H.PP) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP), H.ExtendsAlong j F := by
  obtain ⟨P, hP, full⟩ := choose_pair j F inj dom
  obtain ⟨H, t, m, ob, follows⟩ := make_map j F dom P hP
  obtain ⟨inst⟩ := pp H t m
  refine ⟨H, t, inst, (fun d => dom d), ?_, ?_, ?_⟩
  · intro X d
    rw [ob, full X d]
    rfl
  · intro f d e
    have h := follows (j.arr f)
    rw [j.src_arr, j.tgt_arr, full _ d, full _ e] at h
    exact h.full
  · intro X d U hu
    let i := (j.ob X).incl (j.cut U)
    have im : i.im = j.cut U := im_incl (j.cut_le_full d hu)
    have eq : i.tgt = j.ob X := by unfold i; simp
    have h := follows i
    rw [eq, full _ d] at h
    rw [← im, H.cut_im (H.dom_all _) (H.dom_all _)]
    exact h.full_im hu im

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
