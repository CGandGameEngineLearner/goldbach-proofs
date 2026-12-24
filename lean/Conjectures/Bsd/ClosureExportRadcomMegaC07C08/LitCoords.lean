import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.LitBillMold

/-!
Sector projections (`ZoneKit`, `Zonal`), literal readings (`Reading`),
line twists (`Twist`), literal coordinates (`Lit`, `Coords`), and
functor compatibility (`Map.Zonal`, `Map.Coords`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Lit/{Zonal,Reading,Lit,Coords}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower

/-! ## 1. Sector projections (`C03/Lit/Zonal.lean`) -/

structure ZoneKit (W : Coh) [W.Here] where
  pr {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr
  on {r : RP} (S : Zone r) (A : W.C.Ob) : Arr.On (pr S A) A A
  natural {r : RP} {A B : W.C.Ob} {f : W.C.Arr} (S : Zone r) :
    (W.place r).Local A → (W.place r).Local B →
    Arr.On f A B → Arr.comp (pr S B) f = Arr.comp f (pr S A)
  left {r : RP} {A : W.C.Ob} (S : Zone r) :
    (W.place r).Local A → ∀ B : W.C.Ob, pr S (A * B) = pr S A * B.id
  right {r : RP} {B : W.C.Ob} (S : Zone r) :
    (W.place r).Local B → ∀ A : W.C.Ob, pr S (A * B) = A.id * pr S B
  top {r : RP} {A : W.C.Ob} : (W.place r).Local A → pr (⊤ : Zone r) A = A.id
  bot {r : RP} {A : W.C.Ob} : (W.place r).Local A → pr (⊥ : Zone r) A = A.zero A
  inf {r : RP} {A : W.C.Ob} (S T : Zone r) :
    (W.place r).Local A → pr (S ⊓ T) A = Arr.comp (pr S A) (pr T A)
  sup {r : RP} {A : W.C.Ob} {S T : Zone r} :
    (W.place r).Local A → Disjoint S T → pr (S ⊔ T) A = pr S A + pr T A
  charge_tape {r : RP} (S : Zone r) {h : ℝ} : 0 ≤ h →
    W.charge (pr S ((W.place r).tape h)).im = S.weight * h

class Zonal (W : Coh) extends W.Here where
  kit : @ZoneKit W toHere

def project (W : Coh) [Zonal W] {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr :=
  Zonal.kit.pr S A

def part (W : Coh) [Zonal W] {r : RP} (S : Zone r) (A : W.C.Ob) (U : W.C.Cut) : W.C.Cut :=
  (project W S A).map U

class MapZonal {W V : Coh} [Zonal W] [Zonal V] (F : W.Map V) : Prop extends F.Here where
  pr {r : RP} (S : Zone r) {A : W.C.Ob} : (W.place r).Local A →
    F.c.arr (project W S A) = project V S (F.c.ob A)

/-! ## 2. Readings, twists, and literal coordinates (`C03/Lit/{Reading,Lit,Coords}`) -/

structure Reading (W : Coh) (ob : Mold → Prop)
    (adm : {X Y : Mold} → X.Mat Y → Prop) where
  obj : Mold → W.C.Ob
  obj_one : obj 1 = 1
  obj_add (X Y : Mold) : obj (X + Y) = HasPlus.plus (obj X) (obj Y)
  obj_mul (X Y : Mold) : obj (X * Y) = obj X * obj Y
  neutral {X : Mold} : ob X → W.Neutral (obj X)
  map {X Y : Mold} : X.Mat Y → W.G.Arr
  map_on {X Y : Mold} (A : X.Mat Y) :
    Arr.On (map A) (W.η.ob (obj X)) (W.η.ob (obj Y))
  map_id {X : Mold} : ob X → map X.id = (W.η.ob (obj X)).id
  map_add {X Y : Mold} {A B : X.Mat Y} :
    adm A → adm B → map (A + B) = map A + map B
  map_comp {X Y Z : Mold} {B : Y.Mat Z} {A : X.Mat Y} :
    adm B → adm A → map (B.comp A) = Arr.comp (map B) (map A)
  map_ten {X Y Z T : Mold} {A : X.Mat Y} {B : Z.Mat T} :
    adm A → adm B → map (A.ten B) = map A * map B
  map_fst {X Y : Mold} : ob X → ob Y → X.grade = Y.grade →
    map (X.fst Y) = (W.η.ob (obj X)).fst (W.η.ob (obj Y))
  map_snd {X Y : Mold} : ob X → ob Y → X.grade = Y.grade →
    map (X.snd Y) = (W.η.ob (obj X)).snd (W.η.ob (obj Y))
  map_swap {X Y : Mold} : ob X → ob Y →
    map (X.swap Y) = (W.η.ob (obj X)).swap (W.η.ob (obj Y))
  map_lunit {X : Mold} : ob X → map X.lunit = (W.η.ob (obj X)).id
  map_runit {X : Mold} : ob X → map X.runit = (W.η.ob (obj X)).id
  map_assoc {X Y Z : Mold} : ob X → ob Y → ob Z →
    map (X.assoc Y Z) = (W.η.ob (obj X) * W.η.ob (obj Y) * W.η.ob (obj Z)).id
  ultra : Ultrafilter ℕ
  ultra_le : (ultra : Filter ℕ) ≤ divFilter
  rank {X Y : Mold} {A : X.Mat Y} :
    adm A → Tendsto A.rate ultra (𝓝 (len (map A)))

structure Twist (W : Coh) (g : Ground) where
  line : Bill → W.C.Ob
  isLine {d : Bill} : d.Over g → W.Line (line d)
  line_zero : line 0 = 1
  line_add {d e : Bill} : d.Over g → e.Over g → line (d + e) = line d * line e
  monotone {d e : Bill} : d.Over g → e.Over g → d ≤ e → W.Below (line d) (line e)
  d_line {d : Bill} : d.Over g → W.d (line d) = d.deg
  cover {d e : Bill} : d.Over g → e.Over g → d ⊔ e = 0 →
    (W.incl (line d) 1).im ⊔ (W.incl (line e) 1).im = (1 : W.C.Ob).full

structure Lit (W : Coh) (g : Ground) extends
    Reading W (Mold.Good g) (fun A => A.Global g), Twist W g where
  integral {X Y : Mold} {A : X.Mat Y} {d : Bill} :
    A.Good g → d.Over g → Budget.Pays d (Budget.entries A) →
    W.Integral (obj X) (line d * obj Y) (map A)

structure PreservesLit {W V : Coh} [W.Strict] [V.Strict] {g : Ground}
    (F : W.Map V) (L : Lit W g) (M : Lit V g) : Prop where
  ultra : L.ultra = M.ultra
  obj {X : Mold} : X.Good g → F.c.ob (L.obj X) = M.obj X
  map {X Y : Mold} {A : X.Mat Y} :
    A.Global g → F.g.arr (L.map A) = M.map A
  line {d : Bill} : d.Over g → F.c.ob (L.line d) = M.line d

structure LitAgrees {W : Coh} [Zonal W] [W.C.Linear SeedC03.KB] [W.G.Linear SeedC03.KB]
    (L : Lit W ⊤) : Prop where
  line (r : RP) (t : ℝ) : L.line (t • Bill.atRP r) = (W.place r).line t
  project {r : RP} (S : Zone r) {h : ℝ} : 0 ≤ h →
    (project W S ((W.place r).tape h)).im =
      W.bandCut ((W.place r).line (-h)) 1 (L.line ((-h) • Sᶜ.bill))
  scalar (x : SeedC03.KB) : L.map (Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x

class CohLinear (W : Coh) (K : Type*) [Field K] where
  [c : W.C.Linear K]
  [g : W.G.Linear K]
  [c_compatible : W.C.Compatible K]
  [g_compatible : W.G.Compatible K]
  [η_linear : W.η.Linear K]

instance instCohLinearC (W : Coh) (K : Type*) [Field K] [h : CohLinear W K] : W.C.Linear K := h.c
instance instCohLinearG (W : Coh) (K : Type*) [Field K] [h : CohLinear W K] : W.G.Linear K := h.g
instance instCohLinearCC (W : Coh) (K : Type*) [Field K] [h : CohLinear W K] : W.C.Compatible K :=
  h.c_compatible
instance instCohLinearGC (W : Coh) (K : Type*) [Field K] [h : CohLinear W K] : W.G.Compatible K :=
  h.g_compatible
instance instCohLinearEta (W : Coh) (K : Type*) [Field K] [h : CohLinear W K] : W.η.Linear K :=
  h.η_linear

class Coords (W : Coh) extends Zonal W, CohLinear W SeedC03.KB where
  coords : Lit W ⊤
  agrees : @LitAgrees W toZonal toCohLinear.c toCohLinear.g coords

def lit (W : Coh) [Coords W] : Lit W ⊤ := Coords.coords

class MapLinear {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) (K : Type*) [Field K]
    [CohLinear W K] [CohLinear V K] : Prop where
  c : F.c.Linear K
  g : F.g.Linear K

class MapCoords {W V : Coh} [Coords W] [Coords V] (F : W.Map V) : Prop
    extends MapZonal F, MapLinear F SeedC03.KB where
  lit : PreservesLit F (lit W) (lit V)

end Conjectures.Bsd.RadcomMegaC07C08
