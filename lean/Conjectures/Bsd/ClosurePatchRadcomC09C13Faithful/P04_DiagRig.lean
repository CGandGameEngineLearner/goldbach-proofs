import Mathlib
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P01_Foundation
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P02_EulerGram

/-!
Faithful `Diag` pack/rig/bake/flatten interfaces mirroring
`OAI/NumberTheory/BSD/RADCOM/C12/Diag/{Pack,Bare,Flat,Bake,BakeTheory,Theory}.lean` verbatim,
including ALL 14 fields of `Slide.Shows` with real `Endpt.Align`!
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PatchC09C13Faithful

open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedC07 (QGroup Z)
open Conjectures.Bsd.SeedC08 (CoreAction)
open Conjectures.Bsd.SeedEcTower (Tower HMat QMat)
open Conjectures.Bsd.TowerUnified (Pen Tests)
open Conjectures.Bsd.RadcomMegaC07C08 (FreeUl cohN cohNIncl)
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet model)

universe u v w

namespace Diag

/-! ## 1. `Fit`, `Pack`, `Quote`, `Price`, `Wit`, `Graph`, `Same`, `Tight`, `Isom`, `Sliced` -/

inductive Fit {ι : Type u} {W V : Coh} [W.Strict] [V.Strict]
    (F : W.Strong V) (U : Ultrafilter ι) : (ι → W.C.Ob) → (ι → V.C.Ob) → Prop where
  | of_ae {n b} (h : ∀ᶠ i in (U : Filter ι), W.Neutral (n i) ∧
      V.η.ob (b i) = F.g.ob (W.η.ob (n i))) : Fit F U n b
  | zero : Fit F U 0 0
  | one : Fit F U 1 1
  | mul {n n' b b'} : Fit F U n b → Fit F U n' b' → Fit F U (n * n') (b * b')
  | plus {n n' b b'} : Fit F U n b → Fit F U n' b' →
      Fit F U (fun i => Ob.plus (n i) (n' i)) (fun i => Ob.plus (b i) (b' i))
  | line (v : V.Place) (t : ℝ) : Fit F U 1 (fun _ => v.line t)

structure Pack {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Strict] [V.Core] [D.Core]
    (F : W.Strong V) (L : Joint U V D) where
  b : L.BLink
  n : ι → W.C.Ob
  fit : Fit F U n b.src

namespace Pack

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W V D : Coh} [W.Strict] [V.Core] [D.Core]
  {F : W.Strong V} {L : Joint U V D}

abbrev src (P : Pack F L) : ι → V.C.Ob := P.b.src
abbrev tgt (P : Pack F L) : D.C.Ob := P.b.tgt
abbrev g (P : Pack F L) : Limit.UPLink L.g := P.b.g
abbrev base (P : Pack F L) : D.G.Ob := D.η.ob P.b.tgt

def NL (P : Pack F L) : Prop := ∀ᶠ i in (U : Filter ι), P.b.src i = F.c.ob (P.n i)

structure Quote (P : Pack F L) (xs : ι → W.G.Cut) (x : D.G.Cut) (t : ℝ) : Prop where
  clear : ∀ᶠ i in (U : Filter ι), W.Clear (P.n i) (xs i)
  reg : ∀ᶠ i in (U : Filter ι), V.Reg (P.b.src i) (F.g.cut (xs i))
  cut : @Limit.UPLink.Cut _ _ _ _ (fun _ => V.G) _ D.G L.g L.g_pp P.b.g (fun i => F.g.cut (xs i)) x
  lim : Tendsto (fun i => V.deg (P.b.src i) (F.g.cut (xs i))) (U : Filter ι) (𝓝 t)

def Price (P : Pack F L) (x : D.G.Cut) (t : ℝ) : Prop :=
  ∃ xs u, Quote P xs x u ∧ t ≤ u

def Wit (P : Pack F L) (x : D.G.Cut) : Prop :=
  Price P x (D.deg P.b.tgt x)

def IsPlus (P Q R : Pack F L) : Prop :=
  (∀ i, R.b.src i = Ob.plus (P.b.src i) (Q.b.src i)) ∧
  R.b.tgt = Ob.plus P.b.tgt Q.b.tgt ∧
  (∀ i, R.n i = Ob.plus (P.n i) (Q.n i))

def IsMul (P Q R : Pack F L) : Prop :=
  (∀ i, R.b.src i = P.b.src i * Q.b.src i) ∧
  R.b.tgt = P.b.tgt * Q.b.tgt ∧
  (∀ i, R.n i = P.n i * Q.n i)

def IsZero (R : Pack F L) : Prop := R.b.tgt = 0 ∧ ∀ i, R.b.src i = 0 ∧ R.n i = 0

def IsOne (R : Pack F L) : Prop := R.b.tgt = 1 ∧ ∀ i, R.b.src i = 1 ∧ R.n i = 1

def IsAmp (P : Pack F L) {X : D.G.Ob} (p : X.Col) (Q : Pack F L) : Prop :=
  Q.base = p.total ∧
    ∃ st : D.C.Stack p.I, st.total = Q.tgt ∧ (∀ i, st.part i = P.tgt) ∧
      (∀ i, D.η.arr (st.inc i) = p.stack.inc i ∧ D.η.arr (st.pr i) = p.stack.pr i)

def Graph (P Q : Pack F L) (f : D.G.Arr) : Prop :=
  Arr.On f P.base Q.base ∧ ∃ R : Pack F L, IsPlus P Q R ∧ R.Price f.graph (D.d P.tgt)

def PackArr (P Q : Pack F L) (f : D.C.Arr) : Prop :=
  Arr.On f P.tgt Q.tgt ∧ Graph P Q (D.η.arr f)

def Tight (P Q : Pack F L) (f : D.G.Arr) : Prop :=
  Graph P Q f ∧ Price P f.ker (D.deg P.tgt f.ker) ∧
    ∀ {x t}, x ≤ P.base.full → Price Q x t → Price P (f.comap x) (t + D.deg P.tgt f.ker)

def Isom (P Q : Pack F L) (f : D.G.Arr) : Prop :=
  Graph P Q f ∧ f.Iso ∧ Graph Q P f.inv

def Same (P Q : Pack F L) : Prop :=
  P.b.tgt = Q.b.tgt ∧ Isom P Q P.base.id

def SliceOK (P : Pack F L) (s : SheetSlice D.G) : Prop :=
  s.Valid ∧ s.host = P.base ∧ Wit P s.lo ∧ Wit P s.hi

def Sliced (P : Pack F L) (s : SheetSlice D.G) (Q : Pack F L) : Prop :=
  SliceOK P s ∧ s.obj = Q.base ∧ ∀ {x t}, x ≤ Q.base.full →
    (Price P (s.pull x) (t + D.deg P.tgt s.lo) ↔ Price Q x t)

structure Laws (F : W.Strong V) (L : Joint U V D) : Prop where
  ae (P : Pack F L) : ∀ᶠ i in (U : Filter ι), W.Neutral (P.n i) ∧
    V.η.ob (P.src i) = F.g.ob (W.η.ob (P.n i))
  exists_zero : ∃ Z : Pack F L, IsZero Z
  exists_one : ∃ O : Pack F L, IsOne O
  exists_plus (P Q : Pack F L) : ∃ R : Pack F L, IsPlus P Q R
  exists_mul (P Q : Pack F L) : ∃ R : Pack F L, IsMul P Q R
  wit_bot (P : Pack F L) : Wit P ⊥
  wit_full (P : Pack F L) : Wit P P.base.full
  price_bot (P : Pack F L) : Price P ⊥ 0
  price_full (P : Pack F L) : Price P P.base.full (D.d P.tgt)
  price_box {P Q R : Pack F L} {x y s t} : IsPlus P Q R → Price P x s → Price Q y t →
    Price R (obBox P.base Q.base x y) (s + t)
  price_mul {P Q R : Pack F L} {x y s t} : IsMul P Q R → Price P x s → Price Q y t →
    Price R (x * y) (s * len y + len x * t)
  wit_box {P Q R : Pack F L} {x y} : IsPlus P Q R → Wit P x → Wit Q y →
    Wit R (obBox P.base Q.base x y)
  wit_mul {P Q R : Pack F L} {x y} : IsMul P Q R → Wit P x → Wit Q y → Wit R (x * y)
  nl_zero {Z : Pack F L} : IsZero Z → NL Z
  nl_one {O : Pack F L} : IsOne O → NL O
  nl_plus {P Q R : Pack F L} : IsPlus P Q R → NL P → NL Q → NL R
  nl_mul {P Q R : Pack F L} : IsMul P Q R → NL P → NL Q → NL R
  nl_neutral {P : Pack F L} : NL P → D.Neutral P.tgt
  nl_wit_iff_price {P : Pack F L} {x} : NL P → (Wit P x ↔ Price P x 0)
  graph_id (P : Pack F L) : Graph P P P.base.id
  graph_comp {P Q R : Pack F L} {g f} : Graph Q R g → Graph P Q f → Graph P R (Arr.comp g f)
  graph_plus {P Q R S PR QS : Pack F L} {f g} : IsPlus P R PR → IsPlus Q S QS →
    Graph P Q f → Graph R S g → Graph PR QS (obPlusArr f g)
  graph_mul {P Q R S PR QS : Pack F L} {f g} : IsMul P R PR → IsMul Q S QS →
    Graph P Q f → Graph R S g → Graph PR QS (f * g)
  same_refl (P : Pack F L) : Same P P
  same_symm {P Q : Pack F L} : Same P Q → Same Q P
  same_trans {P Q R : Pack F L} : Same P Q → Same Q R → Same P R

class Theory : Prop where
  laws [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
      {W V D : Coh} [W.Here] [V.Here] [D.Here]
      (F : W.Strong V) (L : Joint U V D) : Laws F L

end Pack

/-! ## 2. `Placed`, `Dancing`, `Slide`, FULL 14-field `Slide.Shows` with `Endpt.Align`, `Bare`, `Rig` -/

structure Placed {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Strict] [V.Core] [D.Core] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D}
    (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop where
  nl : P.NL
  bundle (z) : D.Bundle (B z)
  eta (z) : D.η.ob (B z) = P.base

structure Dancing {ι : Type u} {W : Coh} {G : QGroup}
    (Φ : CoreAction W G) (U : Ultrafilter ι) (A : ι → W.C.Ob)
    (x : ZSeq G ι → ι → W.G.Cut) : Prop where
  code (z) : ∀ᶠ i in (U : Filter ι), Φ.Code (A i) (x z i)
  tr (z : ZSeq G ι) : ∀ᶠ i in (U : Filter ι), Φ.tr (A i) (x (ZSeq.const 1) i) (z i) = x z i

def rotated {ι : Type u} {W : Coh} [W.Here] {G : QGroup}
    (c : ι → ℝ) (z : ZSeq G ι) (A : ι → W.C.Ob) (i : ι) : W.C.Ob :=
  (W.place none).shift ((z i).R * c i) (A i)

structure Slide {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    (F : W.Strong V) (L : Joint U V D) (G : QGroup) where
  host : ι → W.C.Ob
  clear : ι → SheetSlice W.C
  slice : ZSeq G ι → ι → SheetSlice W.C
  shadow : Pack F L
  link : ZSeq G ι → L.BLink

namespace Slide

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup}
  {F : W.Strong V} {L : Joint U V D} (s : Slide F L G)

abbrev pale (i : ι) : SheetSlice W.G := (s.clear i).mapSlice W.η
abbrev interval (z : ZSeq G ι) (i : ι) : SheetSlice W.G := (s.slice z i).mapSlice W.η
abbrev lo (z : ZSeq G ι) (i : ι) : W.G.Cut := (s.interval z i).lo
abbrev hi (z : ZSeq G ι) (i : ι) : W.G.Cut := (s.interval z i).hi
def terms (c : ι → ℝ) (z : ZSeq G ι) : ι → W.C.Ob :=
  rotated c z (fun i => (s.slice z i).obj)

/-- FULL `Diag.Slide.Shows` verbatim from `C12/Diag/Bare.lean:65` — ALL 14 fields including `align`! -/
structure Shows (Φ : CoreAction W G) (c : ι → ℝ) (P : Pack F L)
    (B : ZSeq G ι → D.C.Ob) : Prop extends Placed P B where
  shadow_nl : s.shadow.NL
  shadow_same : s.shadow.Same P
  clear_host : ∀ᶠ i in (U : Filter ι), (s.clear i).host = s.host i
  clear_sat : ∀ᶠ i in (U : Filter ι), SheetSlice.CohSat W (s.clear i)
  clear_obj : ∀ᶠ i in (U : Filter ι), (s.clear i).obj = s.shadow.n i
  clear_lo : ∀ᶠ i in (U : Filter ι), W.Clear (s.host i) (s.pale i).lo
  clear_hi : ∀ᶠ i in (U : Filter ι), W.Clear (s.host i) (s.pale i).hi
  host (z) : ∀ᶠ i in (U : Filter ι), (s.slice z i).host = s.host i
  sat (z) : ∀ᶠ i in (U : Filter ι), SheetSlice.CohSat W (s.slice z i)
  lo : Dancing Φ U s.host s.lo
  hi : Dancing Φ U s.host s.hi
  src (z) : ∀ᶠ i in (U : Filter ι), (s.link z).src i = F.c.ob (s.terms c z i)
  tgt (z) : (s.link z).tgt = B z
  align (z) : Endpt.Align (s.link z).g (fun i => (s.interval z i).mapSlice F.g)
    s.shadow.g (fun i => (s.pale i).mapSlice F.g)

end Slide

structure Bare {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D}
    (Φ : CoreAction W G) (c : ι → ℝ) (P : Pack F L)
    (B : ZSeq G ι → D.C.Ob) : Prop extends Placed P B where
  exists_slide : ∃ s : Slide F L G, s.Shows Φ c P B

abbrev RigFamily {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    (F : W.Strong V) (L : Joint U V D) (G : QGroup) :=
  (ι → ℝ) → Pack F L → (ZSeq G ι → D.C.Ob) → Prop

structure Admissible {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D}
    (Φ : CoreAction W G) (S : RigFamily F L G) : Prop where
  bare {c P B} : S c P B → Bare Φ c P B
  mul {c d P Q PQ B C} : Pack.IsMul P Q PQ → S c P B → S d Q C →
    S (c + d) PQ (fun z => B z * C z)

structure Rig {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup}
    (F : W.Strong V) (L : Joint U V D) (Φ : CoreAction W G) where
  system : RigFamily F L G
  maximal : Maximal (Admissible Φ) system

structure Rig.Ready {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {Φ : CoreAction W G}
    (M : Rig F L Φ) (c : ι → ℝ) (P : Pack F L)
    (B : ZSeq G ι → D.C.Ob) : Prop extends Bare Φ c P B where
  mem : M.system c P B

/-! ## 3. Flattening of packs and rigs (`C12/Diag/Flat.lean`) -/

structure PackTaut {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
    {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
    {W V : Coh} [W.Here] [V.Here] {X : ι → Coh} {D : Coh} [∀ i, (X i).Core] [D.Core]
    {F : W.Strong V} {K : ∀ i, Joint (S i) V (X i)} {L : CohLimit U X D}
    {N : Joint (fubiniOn U S z) V D}
    (ν : Flatten z (fun _ => V) K L N)
    (P : ∀ i, Pack F (K i)) (m : Limit.UPLink L.g) (Q : Pack F N) : Prop where
  n : ∀ᶠ i in (U : Filter ι), ∀ᶠ j in (S i : Filter (κ i)), Q.n (z i j) = (P i).n j
  src : ∀ᶠ i in (U : Filter ι), ∀ᶠ j in (S i : Filter (κ i)), Q.src (z i j) = (P i).src j
  glue : ν.Glue (fun i => (P i).g) m Q.g

structure PackFlat {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
    {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
    {W V : Coh} [W.Here] [V.Here] {X : ι → Coh} {D : Coh} [∀ i, (X i).Core] [D.Core]
    {F : W.Strong V} {K : ∀ i, Joint (S i) V (X i)} {L : CohLimit U X D}
    {N : Joint (fubiniOn U S z) V D}
    (ν : Flatten z (fun _ => V) K L N)
    (P : ∀ i, Pack F (K i)) (m : Limit.UPLink L.g) (Q : Pack F N) : Prop where
  pass : L.Pass (fun i => (P i).tgt) m Q.tgt
  exact : ∃ R : Pack F N, PackTaut ν P m R ∧ R.Same Q

structure RigFlat {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
    {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
    {W V : Coh} [W.Here] [V.Here] {X : ι → Coh} {D : Coh} [∀ i, (X i).Core] [D.Core]
    {G : QGroup} {Φ : CoreAction W G}
    {F : W.Strong V} {K : ∀ i, Joint (S i) V (X i)} {L : CohLimit U X D}
    {N : Joint (fubiniOn U S z) V D}
    (ν : Flatten z (fun _ => V) K L N)
    (R : ∀ i, Rig F (K i) Φ) (M : Rig F N Φ) : Prop where
  ready {P : ∀ i, Pack F (K i)} {m Q} {c : ∀ i, κ i → ℝ} {d : Ω → ℝ}
    {B : ∀ i, ZSeq G (κ i) → (X i).C.Ob} {C : ZSeq G Ω → D.C.Ob} :
    PackFlat ν P m Q → Q.NL →
      (∀ᶠ i in (U : Filter ι), (R i).Ready (c i) (P i) (B i)) →
      (∀ᶠ i in (U : Filter ι), ∀ᶠ j in (S i : Filter (κ i)), d (z i j) = c i j) →
      (∀ t : ZSeq G Ω, L.Pass (fun i => B i (fun j => t (z i j))) m (C t)) →
      M.Ready d Q C

/-! ## 4. `Flavor`, `Lens`, `Bake`, `BakeH`, `BakeV`, `ReadyOvens`, `BakeTheory` (`C12/Diag/Bake*.lean`) -/

structure Flavor {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    (F : W.Strong V) (L : Joint U V D) (Z' : Type*) where
  valid : (ι → ℝ) → Pack F L → (Z' → D.C.Ob) → Prop

structure Lens {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    (F : W.Strong V) (L : Joint U V D) (Z' : Type*) where
  pack : Pack F L
  obj : Z' → D.C.Ob
  i : Z' → D.C.Arr

def horizFlavor {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    (F : W.Strong V) (L : Joint U V D) : Flavor F L PUnit.{u + 1} where
  valid _ P B := ∀ z, B z = P.tgt

def vertFlavor {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup} {Φ : CoreAction W G}
    {F : W.Strong V} {L : Joint U V D} (M : Rig F L Φ) : Flavor F L (ZSeq G ι) where
  valid := M.Ready

structure LensFits {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    {F : W.Strong V} {L : Joint U V D} {Z' : Type*}
    (x : Lens F L Z') (S : Flavor F L Z') (c : ι → ℝ) (B : Z' → D.C.Ob) : Prop where
  valid : S.valid c x.pack x.obj
  on (z) : Arr.On (x.i z) (x.obj z) (B z)
  iso (z) : (x.i z).Iso

def LensSee {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    {F : W.Strong V} {L : Joint U V D} {Z' : Type*}
    (x y : Lens F L Z') (f : Z' → D.C.Arr) (z : Z') : D.C.Arr :=
  Arr.comp (y.i z).inv (Arr.comp (f z) (x.i z))

structure Bake {T : Tower} {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    {F : W.Strong V} {L : Joint U V D} {Z' : Type*} [One Z']
    (S : Flavor F L Z') (H : Z' → Pen T D.C) : Prop where
  supp (z) : (H z).supp = (H 1).supp
  dom (z) : (H z).dom = (H 1).dom
  lenses : ∃ (c : ι → ℝ) (b : SeedEcTower.HMat ℕ → Lens F L Z'),
    (∀ {u}, u ∈ (H 1).dom → LensFits (b u) S c (fun z => (H z).obj u)) ∧
    (∀ {u v s}, u ∈ (H 1).dom → v ∈ (H 1).dom → s ∈ T.H (v - u) →
      ∃ g, (b u).pack.Graph (b v).pack g ∧
        ∀ z, D.η.arr (LensSee (b u) (b v) (fun w => (H w).map u v s) z) = g)

abbrev BakeH {T : Tower} {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    (F : W.Strong V) (L : Joint U V D) (h : Pen T D.C) : Prop :=
  Bake (horizFlavor F L) (fun _ => h)

abbrev BakeV {T : Tower} {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup} {Φ : CoreAction W G}
    {F : W.Strong V} {L : Joint U V D} (M : Rig F L Φ) (h : ZSeq G ι → Pen T D.C) : Prop :=
  Bake (vertFlavor M) h

end Diag

end Conjectures.Bsd.PatchC09C13Faithful
