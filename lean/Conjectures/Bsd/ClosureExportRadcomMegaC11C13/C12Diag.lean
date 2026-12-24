import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.LimitDiag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C08Ext

/-!
C12 Diagram packs, Rig, Flavor, Lens, Bake, Flat, Pack.Family, and Pack.Theory.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C12/Diag/{Bare,Pack,Shape,Bake,Flat,Theory}.lean.
-/

noncomputable section
universe u v w

namespace Conjectures.Bsd.RadcomMegaC11C13.Diag

open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13

/-! ## 1. Pack (`C12/Diag/Pack.lean`, `Bare.lean`) -/

structure Pack {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Core] [V.Core] [D.Core] (F : W.Strong V) (L : Joint U V D) where
  b : L.ultra.BLink
  n : ι → W.C.Ob
  fit : ∀ᶠ i in (U : Filter ι), W.Bundle (n i) ∧ V.η.ob (b.src i) = F.g.ob (W.η.ob (n i))

namespace Pack

variable {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
variable [W.Core] [V.Core] [D.Core] {F : W.Strong V} {L : Joint U V D}

def base (P : Pack F L) : D.G.Ob := P.b.g.tgt
def tgt (P : Pack F L) : D.C.Ob := P.b.tgt
def src (P : Pack F L) (i : ι) : V.C.Ob := P.b.src i
def g (P : Pack F L) : UPLink L.up L.g := P.b.g

def NL (P : Pack F L) : Prop :=
  ∀ᶠ i in (U : Filter ι), W.Neutral (P.n i)

def Price (P : Pack F L) (x : D.G.Cut) (s : ℝ) : Prop :=
  ∃ xs : ι → W.G.Cut, (∀ᶠ i in (U : Filter ι), W.Clear (P.n i) (xs i)) ∧
    P.b.g.Cut (fun i => F.g.cut (xs i)) x ∧
    Tendsto (fun i => W.deg (P.n i) (xs i)) (U : Filter ι) (𝓝 s)

def Wit (P : Pack F L) (x : D.G.Cut) : Prop :=
  ∃ xs : ι → W.G.Cut, (∀ᶠ i in (U : Filter ι), W.Clear (P.n i) (xs i)) ∧
    P.b.Recover (fun i => F.g.cut (xs i)) x

def Graph (P Q : Pack F L) (f : D.G.Arr) : Prop :=
  Arr.On f P.base Q.base ∧
    ∃ fs : ι → W.G.Arr,
      P.g.Arr Q.g (fun i => F.g.arr (fs i)) f ∧
      (∀ᶠ i in (U : Filter ι), W.Integral (P.n i) (Q.n i) (fs i)) ∧
      (∀ᶠ i in (U : Filter ι), V.Integral (P.src i) (Q.src i) (F.g.arr (fs i)))

def Same (P Q : Pack F L) : Prop :=
  P.base = Q.base ∧ P.tgt = Q.tgt ∧ (∀ x, P.Wit x ↔ Q.Wit x)

def Tight (P Q : Pack F L) (f : D.G.Arr) : Prop :=
  P.Graph Q f ∧ f.Epi

def Isom (P Q : Pack F L) (f : D.G.Arr) : Prop :=
  P.Tight Q f ∧ f.Iso

def Arr (P Q : Pack F L) (f : D.C.Arr) : Prop :=
  Arr.On f P.tgt Q.tgt ∧ P.Graph Q (D.η.arr f)

def IsShift (t : ℝ) (P Q : Pack F L) : Prop :=
  P.base = Q.base ∧ ∀ᶠ i in (U : Filter ι), W.d (Q.n i) = W.d (P.n i) + t * W.r (P.n i)

def IsPlus (P Q R : Pack F L) : Prop :=
  (∀ᶠ i in (U : Filter ι), R.n i = HasPlus.plus (P.n i) (Q.n i)) ∧
  (∀ᶠ i in (U : Filter ι), R.src i = HasPlus.plus (P.src i) (Q.src i)) ∧
  R.tgt = HasPlus.plus P.tgt Q.tgt

def IsMul (P Q R : Pack F L) : Prop :=
  (∀ᶠ i in (U : Filter ι), R.n i = P.n i * Q.n i) ∧
  (∀ᶠ i in (U : Filter ι), R.src i = P.src i * Q.src i) ∧
  R.tgt = P.tgt * Q.tgt

end Pack

/-! ## 2. Rig (`C12/Diag/Bare.lean`) -/

structure Rig {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] {G : QGroup}
    (F : W.Strong V) (L : Joint U V D) (Φ : CoreAction W G) where
  code : W.C.Ob → W.G.Cut → Prop
  code_ok {A X} : code A X → Φ.Code A X

namespace Rig

variable {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
variable [W.Here] [V.Core] [D.Core] {G : QGroup}
variable {F : W.Strong V} {L : Joint U V D} {Φ : CoreAction W G}

def Ready (M : Rig F L Φ) (sh : ι → ℝ) (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop :=
  P.NL ∧ (∀ z : ZSeq G ι, D.Bundle (B z) ∧ D.η.ob (B z) = P.base) ∧
    (∃ (A : ι → W.C.Ob) (x : ZSeq G ι → ι → W.G.Cut),
      (∀ z, ∀ᶠ i in (U : Filter ι), Φ.Code (A i) (x z i)) ∧
      (∀ z, ∀ᶠ i in (U : Filter ι), Φ.tr (A i) (x 1 i) (z i) = x z i) ∧
      (∀ z, ∀ᶠ i in (U : Filter ι), M.code (A i) (x z i)))

def Flat
    {κ : Type v} {H : Ultrafilter κ}
    {D0 : Coh} [D0.Core]
    {L0 : Joint U V D0}
    {M : Joint H D0 D} {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D}
    (nu : Flatten Prod.mk (fun _ => V) (fun _ => L0.lim) M.lim N.lim)
    (R0 : κ → Rig F L0 Φ) (R1 : Rig F N Φ) : Prop :=
  ∀ {P : κ → Pack F L0} {m : UPLink M.up M.g} {Q : Pack F N}
    {c : κ → ι → ℝ} {d : κ × ι → ℝ}
    {B : κ → ZSeq G ι → D0.C.Ob} {C : ZSeq G (κ × ι) → D.C.Ob},
    M.lim.Pass (fun i => (P i).tgt) m Q.tgt →
    Q.NL →
    (∀ᶠ i in (H : Filter κ), (R0 i).Ready (c i) (P i) (B i)) →
    (∀ᶠ i in (H : Filter κ), ∀ᶠ j in (U : Filter ι), d (i, j) = c i j) →
    (∀ t : ZSeq G (κ × ι), M.lim.Pass (fun i => B i (t.comp (Prod.mk i))) m (C t)) →
    nu.Glue (fun i => (P i).g) m Q.g →
    R1.Ready d Q C

end Rig

/-! ## 3. Flavor, Lens, Bake (`C12/Diag/Bake.lean`) -/

structure Flavor {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] (F : W.Strong V) (L : Joint U V D) (Z : Type*) where
  valid : (ι → ℝ) → Pack F L → (Z → D.C.Ob) → Prop

structure Lens {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Core] [V.Core] [D.Core] (F : W.Strong V) (L : Joint U V D) (Z : Type*) where
  pack : Pack F L
  obj : Z → D.C.Ob
  i : Z → D.C.Arr

def horiz {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] (F : W.Strong V) (L : Joint U V D) :
    Flavor F L PUnit.{u + 1} where
  valid _ P B := ∀ z, B z = P.tgt

def Rig.vert {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] {G : QGroup} {F : W.Strong V} {L : Joint U V D}
    {Φ : CoreAction W G} (M : Rig F L Φ) : Flavor F L (ZSeq G ι) where
  valid := M.Ready

structure BakedOn {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] {F : W.Strong V} {L : Joint U V D} {T : Tower} {Z : Type*}
    (S : Flavor F L Z) (H : Z → Pen T D.C) (c : ι → ℝ)
    (d : Set (HMat ℕ)) (b : HMat ℕ → Lens F L Z) : Prop where
  fits {u} : u ∈ d →
    S.valid c (b u).pack (b u).obj ∧
    (∀ z, Arr.On ((b u).i z) ((b u).obj z) ((H z).obj u)) ∧
    (∀ z, ((b u).i z).Iso)
  witness {u v s} : u ∈ d → v ∈ d → s ∈ T.H (v - u) →
    ∃ g : D.G.Arr, (b u).pack.Graph (b v).pack g ∧
      ∀ z, D.η.arr (Arr.comp ((b v).i z).inv (Arr.comp ((H z).map u v s) ((b u).i z))) = g

structure Bake {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] {F : W.Strong V} {L : Joint U V D} {T : Tower} {Z : Type*} [One Z]
    (S : Flavor F L Z) (H : Z → Pen T D.C) : Prop where
  supp (z) : (H z).supp = (H 1).supp
  dom (z) : (H z).dom = (H 1).dom
  lenses : ∃ c b, BakedOn S H c (H 1).dom b

abbrev BakeH {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] {T : Tower} (F : W.Strong V) (L : Joint U V D) (h : Pen T D.C) :=
  Bake (horiz F L) (fun _ => h)

abbrev BakeV {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] {G : QGroup} {T : Tower} {F : W.Strong V} {L : Joint U V D}
    {Φ : CoreAction W G} (M : Rig F L Φ) (h : ZSeq G ι → Pen T D.C) :=
  Bake M.vert h

/-! ## 4. Pack.Family and Pack.Theory (`C12/Diag/Theory.lean`) -/

namespace Pack

class Family {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Here] [D.Here] (F : W.Strong V) (L : Joint U V D) : Prop where
  ae (P : Pack F L) : ∀ᶠ i in (U : Filter ι), W.Neutral (P.n i) ∧
    V.η.ob (P.src i) = F.g.ob (W.η.ob (P.n i))
  wit_bot (P : Pack F L) : P.Wit ⊥
  wit_full (P : Pack F L) : P.Wit P.base.full
  price_bot (P : Pack F L) : P.Price ⊥ 0
  price_full (P : Pack F L) : P.Price P.base.full (D.d P.tgt)
  closed_price (P : Pack F L) : IsClosed {p : D.G.Cut × ℝ | P.Price p.1 p.2}
  graph_price_iff {P Q : Pack F L} {f} :
    P.Graph Q f ↔ Arr.On f P.base Q.base ∧
      ∃ R : Pack F L, IsPlus P Q R ∧ R.Price f.graph (D.d P.tgt)
  graph_closed (P Q : Pack F L) : IsClosed {g : D.G.Cut | ∃ f : D.G.Arr, f.graph = g ∧ P.Graph Q f}
  arr_lift {P Q : Pack F L} {f} : P.Graph Q f → P.Arr Q (D.lift P.tgt Q.tgt f)
  arr_comp {P Q R : Pack F L} {g f} : Q.Arr R g → P.Arr Q f → P.Arr R (Arr.comp g f)
  arr_inv {P Q : Pack F L} {f} : P.Arr Q f → f.Iso → Q.Arr P f.inv

class Theory : Prop where
  family [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    (F : W.Strong V) (L : Joint U V D) : Family F L

end Pack

end Conjectures.Bsd.RadcomMegaC11C13.Diag
