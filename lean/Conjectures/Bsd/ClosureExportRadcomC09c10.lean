import Mathlib
import Conjectures.Bsd.ClosureExportRadcomProviders2
/-!
Signature-only reserve export for `Coh.Limit.Theory` over `ClosureExportRadcomProviders2`
(`C03/Limit/{Defs,TLink,Ultra}.lean`, `C09/Relax/Basic.lean`, `Cat/UP/LinkDefs.lean`, `Cat/FreeUl.lean`).
`C09.Spine`, `C10.Spine`, and `Coh.CoordTheory` are excluded (see `GATES.json`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/
noncomputable section
universe u
namespace Conjectures.Bsd.RadcomC09C10
open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet.UP (Fits FitsArr FitsCut Data)
class FreeUl {ι : Type u} (U : Ultrafilter ι) : Prop where
  exists_tendsto : ∃ n : ι → ℕ, Tendsto n U atTop
structure DegRecover {ι : Type*} {L : ι → Type*} {X : Type*} (l : Filter ι) (rep : (∀ i, L i) → X → Prop) (d : ∀ i, Deg (L i) ℝ) (D : Deg X ℝ) (xs : ∀ i, L i) (x : X) : Prop where
  rep : rep xs x
  reg : D.Reg x
  ev : ∀ᶠ i in l, (d i).Reg (xs i)
  lim : Tendsto (fun i => (d i).deg (xs i)) l (𝓝 (D.deg x))
structure DegRelax {ι : Type*} {L : ι → Type*} {X : Type*} (l : Filter ι) (rep : (∀ i, L i) → X → Prop) (d : ∀ i, Deg (L i) ℝ) (D : Deg X ℝ) : Prop where
  bdd : ∃ C : ℝ, ∀ᶠ i in l, ∀ ⦃x⦄, (d i).Reg x → (d i).deg x ≤ C
  lower {xs x s} : rep xs x → (∀ᶠ i in l, (d i).Reg (xs i)) → Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s) → D.Reg x ∧ s ≤ D.deg x
  upper {x} : D.Reg x → ∃ xs, DegRecover l rep d D xs x
structure UPBundle {ι : Type u} (U : Ultrafilter ι) (C : ι → Sheet) [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] where
  D : Sheet
  ab : D.Ab
  tensor : D.Tensor
  rect : D.Rectangle
  length : D.Length
  ranked : D.Ranked
  honestMeets : D.HonestMeets
  data : letI := length; Data U C D
  fits_zero : Fits U (C := C) (fun _ => 0)
  fits_one : Fits U (C := C) (fun _ => 1)
  fits_mul {X Y : ∀ i, (C i).Ob} : Fits U X → Fits U Y → Fits U (fun i => X i * Y i)
  fits_plus {X Y : ∀ i, (C i).Ob} : Fits U X → Fits U Y → Fits U (fun i => Ob.plus (X i) (Y i))
  ob_one : letI := tensor; data.ob (fun _ => 1) = 1
  ob_mul {X Y : ∀ i, (C i).Ob} : Fits U X → Fits U Y → letI := tensor; data.ob (fun i => X i * Y i) = data.ob X * data.ob Y
  ob_plus {X Y : ∀ i, (C i).Ob} : Fits U X → Fits U Y → data.ob (fun i => Ob.plus (X i) (Y i)) = Ob.plus (data.ob X) (data.ob Y)
  arr_mul {f g : ∀ i, (C i).Arr} : FitsArr U f → FitsArr U g → letI := tensor; data.arr (fun i => f i * g i) = data.arr f * data.arr g
  cut_mul {A B : ∀ i, (C i).Cut} : FitsCut U A → FitsCut U B → letI := tensor; letI := rect; data.cut (fun i => A i * B i) = data.cut A * data.cut B
section UPInst
variable {ι : Type u} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength]
instance (up : UPBundle U C) : up.D.Ab := up.ab
instance (up : UPBundle U C) : up.D.Tensor := up.tensor
instance (up : UPBundle U C) : up.D.Rectangle := up.rect
instance (up : UPBundle U C) : up.D.Length := up.length
instance (up : UPBundle U C) : up.D.Ranked := up.ranked
instance (up : UPBundle U C) : up.D.HonestMeets := up.honestMeets
structure UPLink (up : UPBundle U C) {E : Sheet} (F : up.D.Map E) where
  src : ∀ i, (C i).Ob
  tgt : E.Ob
  fits : Fits U src
  dom : F.Dom (up.data.ob src)
  iso : E.Arr
  iso_on : Arr.On iso (F.ob (up.data.ob src)) tgt
  isIso : iso.Iso
namespace UPLink
variable {up : UPBundle U C} {E : Sheet} {F : up.D.Map E}
def toLink (l : UPLink up F) : F.Link := ⟨up.data.ob l.src, l.tgt, l.dom, l.iso, l.iso_on, l.isIso⟩
def arr (l m : UPLink up F) (f : ∀ i, (C i).Arr) : E.Arr := Arr.comp m.iso (Arr.comp (F.arr (up.data.arr f)) l.iso.inv)
structure Arr (l m : UPLink up F) (f : ∀ i, (C i).Arr) (g : E.Arr) : Prop where
  host : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (l.src i) (m.src i)
  eq : l.arr m f = g
def cut [F.PP] (l : UPLink up F) (A : ∀ i, (C i).Cut) : E.Cut := l.toLink.cut (up.data.cut (fun i => A i ⊓ (l.src i).full))
structure Cut [F.PP] (l : UPLink up F) (A : ∀ i, (C i).Cut) (B : E.Cut) : Prop where
  host : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full
  eq : l.cut A = B
def IsZero (l : UPLink up F) : Prop := l.src = (fun _ => 0) ∧ l.tgt = 0
def IsOne [E.Tensor] [F.Sym] (l : UPLink up F) : Prop := l.src = (fun _ => 1) ∧ l.tgt = 1 ∧ l.iso = F.unit
def IsMul [E.Tensor] [F.Sym] (l m n : UPLink up F) : Prop := n.src = (fun i => l.src i * m.src i) ∧ n.tgt = l.tgt * m.tgt ∧ n.iso = Arr.comp (l.iso * m.iso) (F.split (up.data.ob l.src) (up.data.ob m.src))
def IsPlus (l m n : UPLink up F) : Prop := n.src = (fun i => Ob.plus (l.src i) (m.src i)) ∧ n.tgt = Ob.plus l.tgt m.tgt ∧ n.iso = Arr.comp (HasPlus.plus l.iso m.iso) (Arr.pair (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))) (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))))
end UPLink
end UPInst
structure Adm {ι : Type u} (U : Ultrafilter ι) (W : ι → Coh) (A : ∀ i, (W i).C.Ob) : Prop where
  bundle : ∀ᶠ i in U, (W i).Bundle (A i)
  ui : SLaw.UI (fun i => (W i).slope (A i)) U
structure PassLaw {ι : Type u} (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Core] (V : Coh) [V.Core] (up : UPBundle U (fun i => (W i).G)) (g : up.D.Map V.G) [g.Total] [g.PP] [g.Sym] (Pass : ((i : ι) → (W i).C.Ob) → UPLink up g → V.C.Ob → Prop) : Prop where
  typed {A l B} : Pass A l B → Adm U W A ∧ (∀ᶠ i in U, (W i).η.ob (A i) = l.src i) ∧ V.Bundle B ∧ V.η.ob B = l.tgt
  exists_pass {A} : Adm U W A → (l : UPLink up g) → (∀ᶠ i in U, (W i).η.ob (A i) = l.src i) → ∃ B, Pass A l B
  exists_src {B} : V.Bundle B → ∃ A l, Pass A l B
  relax {A l B} : Pass A l B → DegRelax U l.Cut (fun i => (W i).D (A i)) (V.D B)
  pass_zero (l : UPLink up g) : l.IsZero → Pass (fun _ => 0) l 0
  pass_one (l : UPLink up g) : l.IsOne → Pass (fun _ => 1) l 1
  pass_mul {A l B C m D} (n : UPLink up g) : Pass A l B → Pass C m D → l.IsMul m n → Pass (fun i => A i * C i) n (B * D)
  pass_plus {A l B C m D} (n : UPLink up g) : Pass A l B → Pass C m D → l.IsPlus m n → Pass (fun i => Ob.plus (A i) (C i)) n (Ob.plus B D)
structure Ultra {ι : Type u} (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Core] (V : Coh) [V.Core] (up : UPBundle U (fun i => (W i).G)) where
  g : up.D.Map V.G
  total : g.Total
  pp : g.PP
  sym : g.Sym
  isEquiv : g.IsEquiv
  lp : g.LengthPreserving
  Pass : ((i : ι) → (W i).C.Ob) → UPLink up g → V.C.Ob → Prop
  passLaw : PassLaw U W V up g Pass
namespace Ultra
variable {ι : Type u} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)}
instance (L : Ultra U W V up) : L.g.Total := L.total
instance (L : Ultra U W V up) : L.g.PP := L.pp
instance (L : Ultra U W V up) : L.g.Sym := L.sym
instance (L : Ultra U W V up) : L.g.IsEquiv := L.isEquiv
instance (L : Ultra U W V up) : L.g.LengthPreserving := L.lp
variable (L : Ultra U W V up)
structure BLink where
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  g : UPLink up L.g
  pass : L.Pass src g tgt
structure Fraction (a : L.BLink) (X : ∀ i, (W i).C.Ob) (Y : V.C.Ob) (p : ∀ i, (W i).C.Arr) (q : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, (W i).Tor (X i) ∧ Arr.On (p i) (a.src i) (X i) ∧ (p i).Epi
  tor : V.Tor Y
  on : Arr.On q a.tgt Y
  epi : q.Epi
  ker : L.Pass (fun i => (a.src i).sub ((p i).ker)) a.g (a.tgt.sub q.ker) ∧ (∀ᶠ i in U, (p i).ker ≤ (a.src i).full) ∧ q.ker ≤ a.tgt.full
structure TLink where
  num : L.BLink
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  p : ∀ i, (W i).C.Arr
  q : V.C.Arr
  frac : L.Fraction num src tgt p q
structure Lines (v : ∀ i, (W i).Place) (w : V.Place) : Prop where
  weight : ∀ᶠ i in U, (v i).weight = w.weight
  pass : ∃ one : UPLink up L.g, one.IsOne ∧ ∀ t : ℝ, L.Pass (fun i => (v i).line t) one (w.line t)
section Links
variable {L}
def BLink.IsZero (a : L.BLink) : Prop := a.src = (fun _ => 0) ∧ a.tgt = 0 ∧ a.g.IsZero
def BLink.IsMul (a b c : L.BLink) : Prop := c.src = (fun i => a.src i * b.src i) ∧ c.tgt = a.tgt * b.tgt ∧ a.g.IsMul b.g c.g
def BLink.IsPlus (a b c : L.BLink) : Prop := c.src = (fun i => Ob.plus (a.src i) (b.src i)) ∧ c.tgt = Ob.plus a.tgt b.tgt ∧ a.g.IsPlus b.g c.g
def BLink.Recover (a : L.BLink) (X : ∀ i, (W i).G.Cut) (Y : V.G.Cut) : Prop := a.g.Cut X Y ∧ V.Reg a.tgt Y ∧ (∀ᶠ i in U, (W i).Reg (a.src i) (X i)) ∧ Tendsto (fun i => (W i).deg (a.src i) (X i)) U (𝓝 (V.deg a.tgt Y))
structure BLink.Arr (a b : L.BLink) (f : ∀ i, (W i).C.Arr) (g : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, Arr.On (f i) (a.src i) (b.src i)
  on : Arr.On g a.tgt b.tgt
  eta : a.g.Arr b.g (fun i => (W i).η.arr (f i)) (V.η.arr g)
def BLink.arr (a b : L.BLink) (f : ∀ i, (W i).C.Arr) : V.C.Arr := V.lift a.tgt b.tgt (a.g.arr b.g (fun i => (W i).η.arr (f i)))
structure BLink.FullCut (a : L.BLink) (F : ∀ i, (W i).C.Cut) (G : V.C.Cut) : Prop where
  host : ∀ᶠ i in U, F i ≤ (a.src i).full
  le : G ≤ a.tgt.full
  pass : L.Pass (fun i => (a.src i).sub (F i)) a.g (a.tgt.sub G)
structure TLink.Cut (x : L.TLink) (F : ∀ i, (W i).C.Cut) (G : V.C.Cut) : Prop where
  host : ∀ᶠ i in U, F i ≤ (x.src i).full
  le : G ≤ x.tgt.full
  lift : x.num.FullCut (fun i => (x.p i).comap (F i)) (x.q.comap G)
def TLink.Cut.numerator {x : L.TLink} {F G} (h : x.Cut F G) : L.BLink := ⟨fun i => (x.num.src i).sub ((x.p i).comap (F i)), x.num.tgt.sub (x.q.comap G), x.num.g, h.lift.pass⟩
def TLink.IsPlus (x y z : L.TLink) : Prop := x.num.IsPlus y.num z.num ∧ z.src = (fun i => Ob.plus (x.src i) (y.src i)) ∧ z.tgt = Ob.plus x.tgt y.tgt ∧ z.p = (fun i => HasPlus.plus (x.p i) (y.p i)) ∧ z.q = HasPlus.plus x.q y.q
def TLink.IsMul (x y z : L.TLink) : Prop := x.num.IsMul y.num z.num ∧ z.src = (fun i => x.src i * y.src i) ∧ z.tgt = x.tgt * y.tgt ∧ z.p = (fun i => x.p i * y.p i) ∧ z.q = x.q * y.q
def TLink.IsMulL (a : L.BLink) (x z : L.TLink) : Prop := a.IsMul x.num z.num ∧ z.src = (fun i => a.src i * x.src i) ∧ z.tgt = a.tgt * x.tgt ∧ z.p = (fun i => (a.src i).id * x.p i) ∧ z.q = a.tgt.id * x.q
def TLink.IsMulR (x : L.TLink) (a : L.BLink) (z : L.TLink) : Prop := x.num.IsMul a z.num ∧ z.src = (fun i => x.src i * a.src i) ∧ z.tgt = x.tgt * a.tgt ∧ z.p = (fun i => x.p i * (a.src i).id) ∧ z.q = x.q * a.tgt.id
def TLink.IsRed {v : ∀ i, (W i).Place} {w : V.Place} (h : ℝ) (a : L.BLink) (x : L.TLink) : Prop := x.num = a ∧ x.src = (fun i => (v i).red h (a.src i)) ∧ x.tgt = w.red h a.tgt ∧ x.p = (fun i => (v i).reduce h (a.src i)) ∧ x.q = w.reduce h a.tgt
structure TLink.Arr (x y : L.TLink) (f : ∀ i, (W i).C.Arr) (g : V.C.Arr) : Prop where
  host : ∀ᶠ i in U, Arr.On (f i) (x.src i) (y.src i)
  on : Arr.On g x.tgt y.tgt
  graph : ∀ c : L.TLink, x.IsPlus y c → c.Cut (fun i => (f i).graph) g.graph
end Links
structure Specializes (v : ∀ i, (W i).Place) (w : V.Place) : Prop extends L.Lines v w where
  left : ∀ᶠ i in U, (v i).Extended
  right : w.Extended
  spec {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {X Y} (hX : a.g.Cut X Y) (x : L.TLink) (hx : x.IsRed (v := v) (w := w) h a) : x.Cut (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y)
class FractionLaws : Prop where
  zero {a : L.BLink} : a.IsZero → L.Fraction a (fun _ => 0) 0 (fun i => (0 : (W i).C.Ob).id) (0 : V.C.Ob).id
  plus {x y : L.TLink} {a : L.BLink} : x.num.IsPlus y.num a → L.Fraction a (fun i => Ob.plus (x.src i) (y.src i)) (Ob.plus x.tgt y.tgt) (fun i => HasPlus.plus (x.p i) (y.p i)) (HasPlus.plus x.q y.q)
  mul {x y : L.TLink} {a : L.BLink} : x.num.IsMul y.num a → L.Fraction a (fun i => x.src i * y.src i) (x.tgt * y.tgt) (fun i => x.p i * y.p i) (x.q * y.q)
  mul_left {a : L.BLink} {x : L.TLink} {b : L.BLink} : a.IsMul x.num b → L.Fraction b (fun i => a.src i * x.src i) (a.tgt * x.tgt) (fun i => (a.src i).id * x.p i) (a.tgt.id * x.q)
  mul_right {x : L.TLink} {a : L.BLink} {b : L.BLink} : x.num.IsMul a b → L.Fraction b (fun i => x.src i * a.src i) (x.tgt * a.tgt) (fun i => x.p i * (a.src i).id) (x.q * a.tgt.id)
  sub {x : L.TLink} {F G} (h : x.Cut F G) : L.Fraction h.numerator (fun i => (x.src i).sub (F i)) (x.tgt.sub G) (fun i => (x.p i).subMap ((x.p i).comap (F i)) (F i)) (x.q.subMap (x.q.comap G) G)
  quot {x : L.TLink} {F G} (h : x.Cut F G) : L.Fraction x.num (fun i => (x.src i).quot (F i)) (x.tgt.quot G) (fun i => Arr.comp ((x.src i).proj (F i)) (x.p i)) (Arr.comp (x.tgt.proj G) x.q)
  red {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) : L.Fraction a (fun i => (v i).red h (a.src i)) (w.red h a.tgt) (fun i => (v i).reduce h (a.src i)) (w.reduce h a.tgt)
class BundleLaws : Prop where
  d (a : L.BLink) : Tendsto (fun i => (W i).d (a.src i)) U (𝓝 (V.d a.tgt))
  slope (a : L.BLink) : Tendsto (fun i => (W i).slope (a.src i)) U (𝓝 (V.slope a.tgt))
  recover_iff {a : L.BLink} {X Y} : a.Recover X Y ↔ a.g.Cut X Y ∧ (∀ᶠ i in U, (W i).Reg (a.src i) (X i)) ∧ Adm U W (fun i => (W i).pre (a.src i) (X i)) ∧ Adm U W (fun i => (W i).post (a.src i) (X i))
  arr (a b : L.BLink) {f : ∀ i, (W i).C.Arr} : (∀ᶠ i in U, Arr.On (f i) (a.src i) (b.src i)) → a.Arr b f (a.arr b f)
  short {a b c : L.BLink} {f g f' g'} : a.Arr b f f' → b.Arr c g g' → (∀ᶠ i in U, ShortExact (f i) (g i)) → ShortExact f' g'
  unique {A A' l B B'} : L.Pass A l B → L.Pass A' l B' → (∀ᶠ i in U, A i = A' i) → B = B'
class CutLaws : Prop where
  total (x : L.TLink) {F : ∀ i, (W i).C.Cut} : (∀ᶠ i in U, F i ≤ (x.src i).full) → ∃ G, x.Cut F G
  mono {x : L.TLink} {F F' G G'} : x.Cut F G → x.Cut F' G' → (∀ᶠ i in U, F i ≤ F' i) → G ≤ G'
  charge {x : L.TLink} {F G} : x.Cut F G → Tendsto (fun i => (W i).charge (F i)) U (𝓝 (V.charge G))
  bot (x : L.TLink) : x.Cut ⊥ ⊥
  full (x : L.TLink) : x.Cut (fun i => (x.src i).full) x.tgt.full
  sup {x : L.TLink} {F F' G G'} : x.Cut F G → x.Cut F' G' → x.Cut (F ⊔ F') (G ⊔ G')
  inf {x : L.TLink} {F F' G G'} : x.Cut F G → x.Cut F' G' → x.Cut (F ⊓ F') (G ⊓ G')
  box {x y z : L.TLink} {F F' G G'} : x.IsPlus y z → x.Cut F G → y.Cut F' G' → z.Cut (fun i => (x.src i).box (y.src i) (F i) (F' i)) (x.tgt.box y.tgt G G')
  mul {x y z : L.TLink} {F F' G G'} : x.IsMul y z → x.Cut F G → y.Cut F' G' → z.Cut (fun i => F i * F' i) (G * G')
  mul_left (a : L.BLink) {x z : L.TLink} {F G} : TLink.IsMulL a x z → x.Cut F G → z.Cut (fun i => (a.src i).full * F i) (a.tgt.full * G)
  mul_right (a : L.BLink) {x z : L.TLink} {F G} : x.IsMulR a z → x.Cut F G → z.Cut (fun i => F i * (a.src i).full) (G * a.tgt.full)
  square {x y : L.TLink} {f f' g g'} : x.num.Arr y.num f f' → (∀ᶠ i in U, Arr.On (g i) (x.src i) (y.src i) ∧ Arr.comp (g i) (x.p i) = Arr.comp (y.p i) (f i)) → Arr.On g' x.tgt y.tgt → Arr.comp g' x.q = Arr.comp y.q f' → x.Arr y g g'
class ArrowLaws : Prop where
  total (x y : L.TLink) {f : ∀ i, (W i).C.Arr} : (∀ᶠ i in U, Arr.On (f i) (x.src i) (y.src i)) → ∃ g, x.Arr y f g
  map {x y : L.TLink} {f g F G} : x.Arr y f g → x.Cut F G → y.Cut (fun i => (f i).map (F i)) (g.map G)
  comap {x y : L.TLink} {f g F G} : x.Arr y f g → y.Cut F G → x.Cut (fun i => (f i).comap (F i)) (g.comap G)
  plus {x y x' y' z w : L.TLink} {f g f' g'} : x.IsPlus x' z → y.IsPlus y' w → x.Arr y f g → x'.Arr y' f' g' → z.Arr w (fun i => HasPlus.plus (f i) (f' i)) (HasPlus.plus g g')
  comp {x y z : L.TLink} {f g f' g'} : y.Arr z g g' → x.Arr y f f' → x.Arr z (fun i => Arr.comp (g i) (f i)) (Arr.comp g' f')
  mul {x y x' y' z w : L.TLink} {f g f' g'} : x.IsMul x' z → y.IsMul y' w → x.Arr y f g → x'.Arr y' f' g' → z.Arr w (fun i => f i * f' i) (g * g')
  incl {x s : L.TLink} {F G} : x.Cut F G → s.src = (fun i => (x.src i).sub (F i)) → s.tgt = x.tgt.sub G → s.Arr x (fun i => (x.src i).incl (F i)) (x.tgt.incl G)
  proj {x q : L.TLink} {F G} : x.Cut F G → q.src = (fun i => (x.src i).quot (F i)) → q.tgt = x.tgt.quot G → x.Arr q (fun i => (x.src i).proj (F i)) (x.tgt.proj G)
class PlaceLaws : Prop where
  exists_lines (v : ∀ i, (W i).Place) (r : ℝ) : (∀ᶠ i in U, (v i).weight = r) → ∃ w, L.Lines v w
  coprime {v v' w w'} : L.Lines v w → L.Lines v' w' → (∀ᶠ i in U, (v i).Coprime (v' i)) → w.Coprime w'
  red_surj {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) (x : L.TLink) (hx : x.IsRed (v := v) (w := w) h a) {G} : G ≤ (w.red h a.tgt).full → ∃ F, x.Cut F G
  spec_reg {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) (x : L.TLink) (hx : x.IsRed (v := v) (w := w) h a) {X Y} : a.g.Cut X Y → (∀ᶠ i in U, (v i).Dom (a.src i) (X i)) → V.Reg a.tgt Y → x.Cut (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y)
  exists_specializes (v : ∀ i, (W i).Place) (r : ℝ) : (∀ᶠ i in U, (v i).weight = r) → (∀ᶠ i in U, (v i).Extended) → ∃ w, L.Specializes v w
end Ultra
structure LimitComplete {ι : Type u} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} (L : Ultra U W V up) : Prop where
  bundleLaws : L.BundleLaws
  fractionLaws : L.FractionLaws
  cutLaws : L.CutLaws
  arrowLaws : L.ArrowLaws
  placeLaws : L.PlaceLaws
  formComplete : V.FormComplete
  torComplete : V.TorComplete
structure Limit {ι : Type u} (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Core] (V : Coh) [V.Core] (up : UPBundle U (fun i => (W i).G)) extends Ultra U W V up where
  completeLaws : LimitComplete toUltra
class LimitTheory : Prop where
  complete {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U] {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} (L : Ultra U W V up) : LimitComplete L
  exists_over {ι : Type u} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι) [FreeUl U] (W : ι → Coh) [∀ i, (W i).Core] (up : UPBundle U (fun i => (W i).G)) {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag] [G.Length] [G.Ranked] [G.ProductLength] [G.FreeShape] (g : up.D.Map G) [g.Total] [g.PP] [g.Sym] [g.IsEquiv] [g.LengthPreserving] : ∃ O : Coh.Over G, ∃ _ : O.coh.Core, ∃ P, PassLaw U W O.coh up g P
  exists_limit {ι : Type u} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι) [FreeUl U] (W : ι → Coh) [∀ i, (W i).Core] (up : UPBundle U (fun i => (W i).G)) : ∃ V : Coh, ∃ _ : V.Core, Nonempty (Limit U W V up)
end Conjectures.Bsd.RadcomC09C10
/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomC09C10`. -/
theorem Conjectures.Bsd.ClosureExportRadcomC09c10 (n : ℕ) : 67 ∣ n ^ 67 - n := by
  have : Fact (Nat.Prime 67) := ⟨by decide⟩
  have hle : n ≤ n ^ 67 := by
    cases n with
    | zero => simp
    | succ k => exact (pow_one (k + 1)).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
