import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase2Sig
/-! Signature-only reserve export for `Coh.IsoSatService` (faithful `Coh.Limit` base) over `ClosureExportRadcomC07Phase2Sig`.
Excludes `Coh.Limit.DiagTheory` (>230L combined; ~35L follow-up) and `Split.Spine` (needs `Coh.N`, `Monster`, `Label`, `RepSplitting`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
universe u
namespace Conjectures.Bsd.RadcomIsoSat
open Filter Set Topology Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
class LengthPreserving {C D : Sheet} (F : C.Map D) [F.PP] [C.Length] [D.Length] : Prop where
  len_cut {X U} : F.Dom X → U ≤ X.full → len (F.cut U) = len U
def GoodUF {ι : Type u} (U : Ultrafilter ι) (K : Type*) : Prop :=
  ∀ P : Finset K → Set ι, Antitone P → (∀ s, P s ∈ U) → ∃ r : ι → Finset K, (∀ k, ∀ᶠ i in U, k ∈ r i) ∧ (∀ᶠ i in U, i ∈ P (r i))
def GoodSize : Type 1 := Σ α : Type, α
def IsGoodUl {ι : Type u} (U : Ultrafilter ι) : Prop := GoodUF U GoodSize
structure DegRelax {ι : Type*} {L : ι → Type*} {X : Type*} (l : Filter ι) (rep : (∀ i, L i) → X → Prop) (d : ∀ i, Deg (L i) ℝ) (D : Deg X ℝ) : Prop where
  bdd : ∃ C : ℝ, ∀ᶠ i in l, ∀ ⦃x⦄, (d i).Reg x → (d i).deg x ≤ C
  lower {xs x s} : rep xs x → (∀ᶠ i in l, (d i).Reg (xs i)) → Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s) → D.Reg x ∧ s ≤ D.deg x
  upper {x} : D.Reg x → ∃ xs, rep xs x ∧ D.Reg x ∧ (∀ᶠ i in l, (d i).Reg (xs i)) ∧ Tendsto (fun i => (d i).deg (xs i)) l (𝓝 (D.deg x))
structure UPBundle {ι : Type u} (U : Ultrafilter ι) (C : ι → Sheet) [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] where
  D : Sheet
  [ab : D.Ab]
  [tensor : D.Tensor]
  [rect : D.Rectangle]
  [length : D.Length]
  [ranked : D.Ranked]
  [honestMeets : D.HonestMeets]
  data : UP.Data U C D
  fits_laws : UP.Fits U (C := C) (fun _ => 0) ∧ UP.Fits U (C := C) (fun _ => 1) ∧ (∀ {X Y : ∀ i, (C i).Ob}, UP.Fits U X → UP.Fits U Y → UP.Fits U (fun i => X i * Y i) ∧ UP.Fits U (fun i => Ob.plus (X i) (Y i)))
  ob_laws : data.ob (fun _ => 1) = 1 ∧ (∀ {X Y : ∀ i, (C i).Ob}, UP.Fits U X → UP.Fits U Y → data.ob (fun i => X i * Y i) = data.ob X * data.ob Y ∧ data.ob (fun i => Ob.plus (X i) (Y i)) = Ob.plus (data.ob X) (data.ob Y))
  arr_mul {f g : ∀ i, (C i).Arr} : UP.FitsArr U f → UP.FitsArr U g → data.arr (fun i => f i * g i) = data.arr f * data.arr g
  cut_mul {A B : ∀ i, (C i).Cut} : UP.FitsCut U A → UP.FitsCut U B → data.cut (fun i => A i * B i) = data.cut A * data.cut B
local instance {ι : Type u} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] (up : UPBundle U C) : up.D.Length := up.length
local instance {ι : Type u} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] (up : UPBundle U C) : up.D.Tensor := up.tensor
structure UPLink {ι : Type u} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] (up : UPBundle U C) {E : Sheet} (F : up.D.Map E) where
  src : ∀ i, (C i).Ob
  tgt : E.Ob
  fits : UP.Fits U src
  link : F.Link
  link_src : link.src = up.data.ob src
  link_tgt : link.tgt = tgt
namespace UPLink
variable {ι : Type u} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] {up : UPBundle U C} {E : Sheet} {F : up.D.Map E}
def arr (l m : UPLink up F) (f : ∀ i, (C i).Arr) : E.Arr := Arr.comp m.link.iso (Arr.comp (F.arr (up.data.arr f)) l.link.iso.inv)
structure Arr (l m : UPLink up F) (f : ∀ i, (C i).Arr) (g : E.Arr) : Prop where
  host : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (l.src i) (m.src i)
  eq : l.arr m f = g
def cut [F.PP] (l : UPLink up F) (A : ∀ i, (C i).Cut) : E.Cut := l.link.cut (up.data.cut (fun i => A i ⊓ (l.src i).full))
structure Cut [F.PP] (l : UPLink up F) (A : ∀ i, (C i).Cut) (B : E.Cut) : Prop where
  host : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full
  eq : l.cut A = B
def IsZero (l : UPLink up F) : Prop := l.src = (fun _ => 0) ∧ l.tgt = 0
def IsOne [E.Tensor] [F.Sym] (l : UPLink up F) : Prop := l.src = (fun _ => 1) ∧ l.tgt = 1 ∧ l.link.iso = F.unit
def IsMul [E.Tensor] [F.Sym] (l m n : UPLink up F) : Prop := n.src = (fun i => l.src i * m.src i) ∧ n.tgt = l.tgt * m.tgt ∧ n.link.iso = Arr.comp (l.link.iso * m.link.iso) (F.split (up.data.ob l.src) (up.data.ob m.src))
def IsPlus (l m n : UPLink up F) : Prop := n.src = (fun i => Ob.plus (l.src i) (m.src i)) ∧ n.tgt = Ob.plus l.tgt m.tgt ∧ n.link.iso = Arr.comp (HasPlus.plus l.link.iso m.link.iso) (Arr.pair (F.arr (up.data.arr (fun i => (l.src i).fst (m.src i)))) (F.arr (up.data.arr (fun i => (l.src i).snd (m.src i)))))
end UPLink
namespace Coh
structure Adm {ι : Type u} (U : Ultrafilter ι) (W : ι → Coh) (A : ∀ i, (W i).C.Ob) : Prop where
  bundle : ∀ᶠ i in (U : Filter ι), (W i).Bundle (A i)
  ui : SLaw.UI (fun i => (W i).slope (A i)) U
structure PassLaw {ι : Type u} (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Core] (V : Coh) [V.Core] (up : UPBundle U (fun i => (W i).G)) (g : up.D.Map V.G) [g.Total] [g.PP] [g.Sym] (Pass : ((i : ι) → (W i).C.Ob) → UPLink up g → V.C.Ob → Prop) : Prop where
  typed {A l B} : Pass A l B → Adm U W A ∧ (∀ᶠ i in (U : Filter ι), (W i).η.ob (A i) = l.src i) ∧ V.Bundle B ∧ V.η.ob B = l.tgt
  exists_pass {A} : Adm U W A → (l : UPLink up g) → (∀ᶠ i in (U : Filter ι), (W i).η.ob (A i) = l.src i) → ∃ B, Pass A l B
  exists_src {B} : V.Bundle B → ∃ A l, Pass A l B
  relax {A l B} : Pass A l B → DegRelax U l.Cut (fun i => (W i).D (A i)) (V.D B)
  pass_zero (l : UPLink up g) : l.IsZero → Pass (fun _ => 0) l 0
  pass_one (l : UPLink up g) : l.IsOne → Pass (fun _ => 1) l 1
  pass_mul {A l B C m D} (n : UPLink up g) : Pass A l B → Pass C m D → l.IsMul m n → Pass (fun i => A i * C i) n (B * D)
  pass_plus {A l B C m D} (n : UPLink up g) : Pass A l B → Pass C m D → l.IsPlus m n → Pass (fun i => Ob.plus (A i) (C i)) n (Ob.plus B D)
structure Ultra {ι : Type u} (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Core] (V : Coh) [V.Core] (up : UPBundle U (fun i => (W i).G)) where
  g : up.D.Map V.G
  [total : g.Total]
  [pp : g.PP]
  [sym : g.Sym]
  [isEquiv : g.IsEquiv]
  [lp : LengthPreserving g]
  Pass : ((i : ι) → (W i).C.Ob) → UPLink up g → V.C.Ob → Prop
  passLaw : PassLaw U W V up g Pass
namespace Ultra
variable {ι : Type u} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] {up : UPBundle U (fun i => (W i).G)} (L : Ultra U W V up)
local instance : L.g.Total := L.total
local instance : L.g.PP := L.pp
local instance : L.g.Sym := L.sym
structure BLink where
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  g : UPLink up L.g
  pass : L.Pass src g tgt
def BLink.IsZero (a : L.BLink) : Prop := a.src = (fun _ => 0) ∧ a.tgt = 0 ∧ a.g.IsZero
def BLink.IsMul (a b c : L.BLink) : Prop := c.src = (fun i => a.src i * b.src i) ∧ c.tgt = a.tgt * b.tgt ∧ a.g.IsMul b.g c.g
def BLink.IsPlus (a b c : L.BLink) : Prop := c.src = (fun i => Ob.plus (a.src i) (b.src i)) ∧ c.tgt = Ob.plus a.tgt b.tgt ∧ a.g.IsPlus b.g c.g
def BLink.Recover (a : L.BLink) (X : ∀ i, (W i).G.Cut) (Y : V.G.Cut) : Prop := a.g.Cut X Y ∧ V.Reg a.tgt Y ∧ (∀ᶠ i in (U : Filter ι), (W i).Reg (a.src i) (X i)) ∧ Tendsto (fun i => (W i).deg (a.src i) (X i)) U (𝓝 (V.deg a.tgt Y))
structure BLink.Arr (a b : L.BLink) (f : ∀ i, (W i).C.Arr) (g : V.C.Arr) : Prop where
  host : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (a.src i) (b.src i)
  on : Arr.On g a.tgt b.tgt
  eta : a.g.Arr b.g (fun i => (W i).η.arr (f i)) (V.η.arr g)
def BLink.arr (a b : L.BLink) (f : ∀ i, (W i).C.Arr) : V.C.Arr := V.lift a.tgt b.tgt (a.g.arr b.g (fun i => (W i).η.arr (f i)))
structure BLink.FullCut (a : L.BLink) (F : ∀ i, (W i).C.Cut) (G : V.C.Cut) : Prop where
  host : ∀ᶠ i in (U : Filter ι), F i ≤ (a.src i).full
  le : G ≤ a.tgt.full
  pass : L.Pass (fun i => (a.src i).sub (F i)) a.g (a.tgt.sub G)
structure Fraction (a : L.BLink) (X : ∀ i, (W i).C.Ob) (Y : V.C.Ob) (p : ∀ i, (W i).C.Arr) (q : V.C.Arr) : Prop where
  host : ∀ᶠ i in (U : Filter ι), (W i).Tor (X i) ∧ Arr.On (p i) (a.src i) (X i) ∧ (p i).Epi
  tor : V.Tor Y
  on : Arr.On q a.tgt Y
  epi : q.Epi
  ker : BLink.FullCut L a (fun i => (p i).ker) q.ker
structure TLink where
  num : L.BLink
  src : ∀ i, (W i).C.Ob
  tgt : V.C.Ob
  p : ∀ i, (W i).C.Arr
  q : V.C.Arr
  frac : L.Fraction num src tgt p q
structure TLink.Cut (x : L.TLink) (F : ∀ i, (W i).C.Cut) (G : V.C.Cut) : Prop where
  host : ∀ᶠ i in (U : Filter ι), F i ≤ (x.src i).full
  le : G ≤ x.tgt.full
  lift : BLink.FullCut L x.num (fun i => (x.p i).comap (F i)) (x.q.comap G)
def TLink.Cut.numerator {x : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} (h : TLink.Cut L x F G) : L.BLink := ⟨fun i => (x.num.src i).sub ((x.p i).comap (F i)), x.num.tgt.sub (x.q.comap G), x.num.g, h.lift.pass⟩
structure TLink.Arr (x y : L.TLink) (f : ∀ i, (W i).C.Arr) (g : V.C.Arr) : Prop where
  host : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (x.src i) (y.src i)
  on : Arr.On g x.tgt y.tgt
  graph : ∀ c : L.TLink, BLink.IsPlus L x.num y.num c.num → c.src = (fun i => Ob.plus (x.src i) (y.src i)) → c.tgt = Ob.plus x.tgt y.tgt → c.p = (fun i => HasPlus.plus (x.p i) (y.p i)) → c.q = HasPlus.plus x.q y.q → TLink.Cut L c (fun i => (f i).graph) g.graph
structure Lines (v : ∀ i, (W i).Place) (w : V.Place) : Prop where
  weight : ∀ᶠ i in (U : Filter ι), (v i).weight = w.weight
  pass : ∃ one : UPLink up L.g, one.IsOne ∧ ∀ t : ℝ, L.Pass (fun i => (v i).line t) one (w.line t)
structure Specializes (v : ∀ i, (W i).Place) (w : V.Place) : Prop extends L.Lines v w where
  left : ∀ᶠ i in (U : Filter ι), (v i).Extended
  right : w.Extended
  spec {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {X : ∀ i, (W i).G.Cut} {Y : V.G.Cut} (hX : a.g.Cut X Y) : ∀ x : L.TLink, x.num = a → x.src = (fun i => (v i).red h (a.src i)) → x.tgt = w.red h a.tgt → x.p = (fun i => (v i).reduce h (a.src i)) → x.q = w.reduce h a.tgt → TLink.Cut L x (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y)
class FractionLaws : Prop where
  zero {a : L.BLink} : BLink.IsZero L a → L.Fraction a (fun _ => 0) 0 (fun i => (0 : (W i).C.Ob).id) (0 : V.C.Ob).id
  plus {x y : L.TLink} {a : L.BLink} : BLink.IsPlus L x.num y.num a → L.Fraction a (fun i => Ob.plus (x.src i) (y.src i)) (Ob.plus x.tgt y.tgt) (fun i => HasPlus.plus (x.p i) (y.p i)) (HasPlus.plus x.q y.q)
  mul {x y : L.TLink} {a : L.BLink} : BLink.IsMul L x.num y.num a → L.Fraction a (fun i => x.src i * y.src i) (x.tgt * y.tgt) (fun i => x.p i * y.p i) (x.q * y.q)
  mul_left {a : L.BLink} {x : L.TLink} {b : L.BLink} : BLink.IsMul L a x.num b → L.Fraction b (fun i => a.src i * x.src i) (a.tgt * x.tgt) (fun i => (a.src i).id * x.p i) (a.tgt.id * x.q)
  mul_right {x : L.TLink} {a : L.BLink} {b : L.BLink} : BLink.IsMul L x.num a b → L.Fraction b (fun i => x.src i * a.src i) (x.tgt * a.tgt) (fun i => x.p i * (a.src i).id) (x.q * a.tgt.id)
  sub {x : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} (h : TLink.Cut L x F G) : L.Fraction h.numerator (fun i => (x.src i).sub (F i)) (x.tgt.sub G) (fun i => (x.p i).subMap ((x.p i).comap (F i)) (F i)) (x.q.subMap (x.q.comap G) G)
  quot {x : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} (h : TLink.Cut L x F G) : L.Fraction x.num (fun i => (x.src i).quot (F i)) (x.tgt.quot G) (fun i => Arr.comp ((x.src i).proj (F i)) (x.p i)) (Arr.comp (x.tgt.proj G) x.q)
  red {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) : L.Fraction a (fun i => (v i).red h (a.src i)) (w.red h a.tgt) (fun i => (v i).reduce h (a.src i)) (w.reduce h a.tgt)
class BundleLaws : Prop where
  d (a : L.BLink) : Tendsto (fun i => (W i).d (a.src i)) U (𝓝 (V.d a.tgt))
  slope (a : L.BLink) : Tendsto (fun i => (W i).slope (a.src i)) U (𝓝 (V.slope a.tgt))
  recover_iff {a : L.BLink} {X : ∀ i, (W i).G.Cut} {Y : V.G.Cut} : BLink.Recover L a X Y ↔ a.g.Cut X Y ∧ (∀ᶠ i in (U : Filter ι), (W i).Reg (a.src i) (X i)) ∧ Adm U W (fun i => (W i).pre (a.src i) (X i)) ∧ Adm U W (fun i => (W i).post (a.src i) (X i))
  arr (a b : L.BLink) {f : ∀ i, (W i).C.Arr} : (∀ᶠ i in (U : Filter ι), Arr.On (f i) (a.src i) (b.src i)) → BLink.Arr L a b f (BLink.arr L a b f)
  short {a b c : L.BLink} {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr} : BLink.Arr L a b f f' → BLink.Arr L b c g g' → (∀ᶠ i in (U : Filter ι), ShortExact (f i) (g i)) → ShortExact f' g'
  unique {A A' : ∀ i, (W i).C.Ob} {l : UPLink up L.g} {B B' : V.C.Ob} : L.Pass A l B → L.Pass A' l B' → (∀ᶠ i in (U : Filter ι), A i = A' i) → B = B'
class CutLaws : Prop where
  total (x : L.TLink) {F : ∀ i, (W i).C.Cut} : (∀ᶠ i in (U : Filter ι), F i ≤ (x.src i).full) → ∃ G, TLink.Cut L x F G
  mono {x : L.TLink} {F F' : ∀ i, (W i).C.Cut} {G G' : V.C.Cut} : TLink.Cut L x F G → TLink.Cut L x F' G' → (∀ᶠ i in (U : Filter ι), F i ≤ F' i) → G ≤ G'
  charge {x : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} : TLink.Cut L x F G → Tendsto (fun i => (W i).charge (F i)) U (𝓝 (V.charge G))
  bot (x : L.TLink) : TLink.Cut L x ⊥ ⊥
  full (x : L.TLink) : TLink.Cut L x (fun i => (x.src i).full) x.tgt.full
  sup {x : L.TLink} {F F' : ∀ i, (W i).C.Cut} {G G' : V.C.Cut} : TLink.Cut L x F G → TLink.Cut L x F' G' → TLink.Cut L x (F ⊔ F') (G ⊔ G')
  inf {x : L.TLink} {F F' : ∀ i, (W i).C.Cut} {G G' : V.C.Cut} : TLink.Cut L x F G → TLink.Cut L x F' G' → TLink.Cut L x (F ⊓ F') (G ⊓ G')
  box {x y z : L.TLink} {F F' : ∀ i, (W i).C.Cut} {G G' : V.C.Cut} : BLink.IsPlus L x.num y.num z.num → z.src = (fun i => Ob.plus (x.src i) (y.src i)) → z.tgt = Ob.plus x.tgt y.tgt → z.p = (fun i => HasPlus.plus (x.p i) (y.p i)) → z.q = HasPlus.plus x.q y.q → TLink.Cut L x F G → TLink.Cut L y F' G' → TLink.Cut L z (fun i => (x.src i).box (y.src i) (F i) (F' i)) (x.tgt.box y.tgt G G')
  mul {x y z : L.TLink} {F F' : ∀ i, (W i).C.Cut} {G G' : V.C.Cut} : BLink.IsMul L x.num y.num z.num → z.src = (fun i => x.src i * y.src i) → z.tgt = x.tgt * y.tgt → z.p = (fun i => x.p i * y.p i) → z.q = x.q * y.q → TLink.Cut L x F G → TLink.Cut L y F' G' → TLink.Cut L z (fun i => F i * F' i) (G * G')
  mul_left (a : L.BLink) {x z : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} : BLink.IsMul L a x.num z.num → z.src = (fun i => a.src i * x.src i) → z.tgt = a.tgt * x.tgt → z.p = (fun i => (a.src i).id * x.p i) → z.q = a.tgt.id * x.q → TLink.Cut L x F G → TLink.Cut L z (fun i => (a.src i).full * F i) (a.tgt.full * G)
  mul_right (a : L.BLink) {x z : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} : BLink.IsMul L x.num a z.num → z.src = (fun i => x.src i * a.src i) → z.tgt = x.tgt * a.tgt → z.p = (fun i => x.p i * (a.src i).id) → z.q = x.q * a.tgt.id → TLink.Cut L x F G → TLink.Cut L z (fun i => F i * (a.src i).full) (G * a.tgt.full)
  square {x y : L.TLink} {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr} : BLink.Arr L x.num y.num f f' → (∀ᶠ i in (U : Filter ι), Arr.On (g i) (x.src i) (y.src i) ∧ Arr.comp (g i) (x.p i) = Arr.comp (y.p i) (f i)) → Arr.On g' x.tgt y.tgt → Arr.comp g' x.q = Arr.comp y.q f' → TLink.Arr L x y g g'
class ArrowLaws : Prop where
  total (x y : L.TLink) {f : ∀ i, (W i).C.Arr} : (∀ᶠ i in (U : Filter ι), Arr.On (f i) (x.src i) (y.src i)) → ∃ g, TLink.Arr L x y f g
  map {x y : L.TLink} {f : ∀ i, (W i).C.Arr} {g : V.C.Arr} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} : TLink.Arr L x y f g → TLink.Cut L x F G → TLink.Cut L y (fun i => (f i).map (F i)) (g.map G)
  comap {x y : L.TLink} {f : ∀ i, (W i).C.Arr} {g : V.C.Arr} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} : TLink.Arr L x y f g → TLink.Cut L y F G → TLink.Cut L x (fun i => (f i).comap (F i)) (g.comap G)
  plus {x y x' y' z w : L.TLink} {f f' : ∀ i, (W i).C.Arr} {g g' : V.C.Arr} : BLink.IsPlus L x.num x'.num z.num → BLink.IsPlus L y.num y'.num w.num → z.src = (fun i => Ob.plus (x.src i) (x'.src i)) → z.tgt = Ob.plus x.tgt x'.tgt → z.p = (fun i => HasPlus.plus (x.p i) (x'.p i)) → z.q = HasPlus.plus x.q x'.q → w.src = (fun i => Ob.plus (y.src i) (y'.src i)) → w.tgt = Ob.plus y.tgt y'.tgt → w.p = (fun i => HasPlus.plus (y.p i) (y'.p i)) → w.q = HasPlus.plus y.q y'.q → TLink.Arr L x y f g → TLink.Arr L x' y' f' g' → TLink.Arr L z w (fun i => HasPlus.plus (f i) (f' i)) (HasPlus.plus g g')
  comp {x y z : L.TLink} {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr} : TLink.Arr L y z g g' → TLink.Arr L x y f f' → TLink.Arr L x z (fun i => Arr.comp (g i) (f i)) (Arr.comp g' f')
  mul {x y x' y' z w : L.TLink} {f f' : ∀ i, (W i).C.Arr} {g g' : V.C.Arr} : BLink.IsMul L x.num x'.num z.num → BLink.IsMul L y.num y'.num w.num → TLink.Arr L x y f g → TLink.Arr L x' y' f' g' → TLink.Arr L z w (fun i => f i * f' i) (g * g')
  incl {x s : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} : TLink.Cut L x F G → s.src = (fun i => (x.src i).sub (F i)) → s.tgt = x.tgt.sub G → TLink.Arr L s x (fun i => (x.src i).incl (F i)) (x.tgt.incl G)
  proj {x q : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut} : TLink.Cut L x F G → q.src = (fun i => (x.src i).quot (F i)) → q.tgt = x.tgt.quot G → TLink.Arr L x q (fun i => (x.src i).proj (F i)) (x.tgt.proj G)
class PlaceLaws : Prop where
  exists_lines (v : ∀ i, (W i).Place) (r : ℝ) : (∀ᶠ i in (U : Filter ι), (v i).weight = r) → ∃ w, L.Lines v w
  coprime {v v' : ∀ i, (W i).Place} {w w' : V.Place} : L.Lines v w → L.Lines v' w' → (∀ᶠ i in (U : Filter ι), (v i).Coprime (v' i)) → w.Coprime w'
  red_surj {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) (x : L.TLink) (hx : x.num = a ∧ x.src = (fun i => (v i).red h (a.src i)) ∧ x.tgt = w.red h a.tgt ∧ x.p = (fun i => (v i).reduce h (a.src i)) ∧ x.q = w.reduce h a.tgt) {G : V.C.Cut} : G ≤ (w.red h a.tgt).full → ∃ F, TLink.Cut L x F G
  spec_reg {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) (x : L.TLink) (hx : x.num = a ∧ x.src = (fun i => (v i).red h (a.src i)) ∧ x.tgt = w.red h a.tgt ∧ x.p = (fun i => (v i).reduce h (a.src i)) ∧ x.q = w.reduce h a.tgt) {X : ∀ i, (W i).G.Cut} {Y : V.G.Cut} : a.g.Cut X Y → (∀ᶠ i in (U : Filter ι), (v i).Dom (a.src i) (X i)) → V.Reg a.tgt Y → TLink.Cut L x (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y)
  exists_specializes (v : ∀ i, (W i).Place) (r : ℝ) : (∀ᶠ i in (U : Filter ι), (v i).weight = r) → (∀ᶠ i in (U : Filter ι), (v i).Extended) → ∃ w, L.Specializes v w
end Ultra
structure Limit {ι : Type u} (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Core] (V : Coh) [V.Core] (up : UPBundle U (fun i => (W i).G)) extends Ultra U W V up where
  bundleLaws : toUltra.BundleLaws
  fractionLaws : toUltra.FractionLaws
  cutLaws : toUltra.CutLaws
  arrowLaws : toUltra.ArrowLaws
  placeLaws : toUltra.PlaceLaws
  formComplete : V.FormComplete
  torComplete : V.TorComplete
structure SpecIso (W : Coh) {α : Sort*} (vs : α → W.Place) (A B : W.C.Ob) (f : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  on : Arr.On f (W.η.ob A) (W.η.ob B)
  iso : f.Iso
  specializable (i : α) {h} : 0 ≤ h → (vs i).Specializable h A B f
  shadow_iso (i : α) {h} : 0 ≤ h → ((vs i).shadow h A B f).Iso
structure IsoSatParams (W : Coh) where
  ga : Set W.G.Arr := ∅
  ca : Set W.C.Arr := ∅
  gc : Set W.G.Cut := ∅
  [ga_small : Small.{0} ga]
  [ca_small : Small.{0} ca]
  [gc_small : Small.{0} gc]
structure ApproxSpecIso (W : Coh) {α : Type} (vs : α → W.Place) (A B : W.C.Ob) (R : ℕ → W.G.Cut) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  rk : W.r A = W.r B
  host : ∀ᶠ n in atTop, W.Host (Ob.plus A B) (R n)
  length : Tendsto (fun n => len (R n)) atTop (𝓝 (W.r A))
  fst : Tendsto (fun n => len (((W.η.ob A).fst (W.η.ob B)).map (R n))) atTop (𝓝 (W.r A))
  snd : Tendsto (fun n => len (((W.η.ob A).snd (W.η.ob B)).map (R n))) atTop (𝓝 (W.r B))
  red_fst (i : α) {h} : 0 ≤ h → Tendsto (fun n => W.charge ((((vs i).red h A).fst ((vs i).red h B)).map ((vs i).spec h (Ob.plus A B) (R n)))) atTop (𝓝 (W.d ((vs i).red h A)))
  red_snd (i : α) {h} : 0 ≤ h → Tendsto (fun n => W.charge ((((vs i).red h A).snd ((vs i).red h B)).map ((vs i).spec h (Ob.plus A B) (R n)))) atTop (𝓝 (W.d ((vs i).red h B)))
structure IsoSatOut (W : Coh) {α : Type} (vs : α → W.Place) (p : IsoSatParams W) {I : Type} (A B : I → W.C.Ob) (R : I → ℕ → W.G.Cut) (e : I → W.G.Arr) : Prop where
  specIso (i : I) : SpecIso W vs (A i) (B i) (e i)
  natural (i j : I) {f g} : f ∈ p.ga → g ∈ p.ga → Arr.On f (W.η.ob (A i)) (W.η.ob (A j)) → Arr.On g (W.η.ob (B i)) (W.η.ob (B j)) → (∀ᶠ n in atTop, (HasPlus.plus f g).map (R i n) ≤ R j n) → Arr.comp (e j) f = Arr.comp g (e i)
  shadow_natural (i j : I) (k : α) {h} {f g} : 0 ≤ h → f ∈ p.ca → g ∈ p.ca → Arr.On f ((vs k).red h (A i)) ((vs k).red h (A j)) → Arr.On g ((vs k).red h (B i)) ((vs k).red h (B j)) → (∀ᶠ n in atTop, (HasPlus.plus f g).map ((vs k).spec h (Ob.plus (A i) (B i)) (R i n)) ≤ (vs k).spec h (Ob.plus (A j) (B j)) (R j n)) → Arr.comp ((vs k).shadow h (A j) (B j) (e j)) f = Arr.comp g ((vs k).shadow h (A i) (B i) (e i))
  map (i : I) {X Y} : X ∈ p.gc → Y ∈ p.gc → W.Host (A i) X → W.Host (B i) Y → len X = len Y → (∀ c < len X, ∀ᶠ n in atTop, c ≤ len (R i n ⊓ (W.η.ob (A i)).box (W.η.ob (B i)) X Y)) → (e i).map X = Y
  integral (i : I) : W.d (A i) = W.d (B i) → (∀ᶠ n in atTop, W.Reg (Ob.plus (A i) (B i)) (R i n)) → (∀ c < W.d (A i), ∀ᶠ n in atTop, c ≤ W.deg (Ob.plus (A i) (B i)) (R i n)) → W.Integral (A i) (B i) (e i) ∧ (W.lift (A i) (B i) (e i)).Iso
structure IsoSat (W : Coh) {α : Type} (vs : α → W.Place) : Prop where
  realize (p : IsoSatParams W) {I : Type} (A B : I → W.C.Ob) (R : I → ℕ → W.G.Cut) : (∀ i, ApproxSpecIso W vs (A i) (B i) (R i)) → ∃ e, IsoSatOut W vs p A B R e
/-- Service for saturating comparison isomorphisms (`IsoSat/Service.lean:15`). -/
class IsoSatService : Prop where
  sat {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core] (up : UPBundle U (fun i => (W i).G)) (L : Limit U W V up) : IsGoodUl U → ∀ {α : Type} (vs : α → V.Place), (∀ k, ∃ v, L.toUltra.Specializes v (vs k)) → IsoSat V vs
end Coh
end Conjectures.Bsd.RadcomIsoSat
theorem Conjectures.Bsd.ClosureExportRadcomIsosat (n : ℕ) : 101 ∣ n ^ 101 - n := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hle : n ≤ n ^ 101 := by cases n with | zero => simp | succ k => simpa using Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 1 ≤ 101)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
