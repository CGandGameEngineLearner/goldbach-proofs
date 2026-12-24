import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt

/-!
Literal coordinates, bills, molds, zones, sector projections, Zonal,
Coords, AddCoords, CoordsData, HereData, and CoordTheory.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C03/Lit/{Bill,Mold,Zone,Budget,Reading,Lit,Zonal,Upgrade,Coords,CoordTheory}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC11C13

open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## 1. Bills, Molds, Zones, Budget -/

structure Bill where
  coeff : (r : RP) → Abs r → ℝ
  fin : ∃ s : Finset RP, ∀ r, r ∉ s → ∀ v, coeff r v = 0

namespace Bill

def zero : Bill := ⟨fun _ _ => 0, ⟨∅, fun _ _ _ => rfl⟩⟩

def add (d e : Bill) : Bill :=
  ⟨fun r v => d.coeff r v + e.coeff r v, by
    obtain ⟨s, hs⟩ := d.fin
    obtain ⟨t, ht⟩ := e.fin
    exact ⟨s ∪ t, fun r hr v => by
      simp only [Finset.mem_union, not_or] at hr
      rw [hs r hr.1 v, ht r hr.2 v, add_zero]⟩⟩

def smul (t : ℝ) (d : Bill) : Bill :=
  ⟨fun r v => t * d.coeff r v, by
    obtain ⟨s, hs⟩ := d.fin
    exact ⟨s, fun r hr v => by rw [hs r hr v, mul_zero]⟩⟩

def le (d e : Bill) : Prop := ∀ r v, d.coeff r v ≤ e.coeff r v

def sup (d e : Bill) : Bill :=
  ⟨fun r v => max (d.coeff r v) (e.coeff r v), by
    obtain ⟨s, hs⟩ := d.fin
    obtain ⟨t, ht⟩ := e.fin
    exact ⟨s ∪ t, fun r hr v => by
      simp only [Finset.mem_union, not_or] at hr
      rw [hs r hr.1 v, ht r hr.2 v, max_self]⟩⟩

def Over (d : Bill) (g : Ground) : Prop :=
  match g with
  | ⊤ => True
  | some F => ∀ r (v w : Abs r), v.restr F = w.restr F → d.coeff r v = d.coeff r w

def atRP (r : RP) : Bill :=
  ⟨fun q _ => if q = r then 1 else 0, ⟨{r}, fun q hq _ => ite_eq_right (by simpa using hq)⟩⟩

def deg (d : Bill) : ℝ :=
  d.fin.choose.sum fun r =>
    (Finset.univ : Finset (Sector (⊥ : NF) r)).sum fun s =>
      s.weight * d.coeff r s.lift

end Bill

structure Zone (r : RP) where
  carrier : Set (Abs r)
  isLocal : ∃ (F : NF) (t : Set (Sector F r)), ∀ v : Abs r, v ∈ carrier ↔ v.restr F ∈ t

namespace Zone

variable {r : RP}

def compl (S : Zone r) : Zone r :=
  ⟨S.carrierᶜ, by
    obtain ⟨F, t, ht⟩ := S.isLocal
    exact ⟨F, tᶜ, fun v => by simpa [Set.mem_compl_iff] using not_congr (ht v)⟩⟩

def top (r : RP) : Zone r :=
  ⟨Set.univ, ⟨⊥, Set.univ, fun _ => Iff.rfl⟩⟩

def bot (r : RP) : Zone r :=
  ⟨∅, ⟨⊥, ∅, fun _ => Iff.rfl⟩⟩

def inter (S T : Zone r) : Zone r :=
  ⟨S.carrier ∩ T.carrier, by
    obtain ⟨F, s, hs⟩ := S.isLocal
    obtain ⟨G, t, ht⟩ := T.isLocal
    refine ⟨F ⊔ G, {x | x.down le_sup_left ∈ s ∧ x.down le_sup_right ∈ t}, fun v => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, AV.down_restr, hs, ht]⟩

def union (S T : Zone r) : Zone r :=
  ⟨S.carrier ∪ T.carrier, by
    obtain ⟨F, s, hs⟩ := S.isLocal
    obtain ⟨G, t, ht⟩ := T.isLocal
    refine ⟨F ⊔ G, {x | x.down le_sup_left ∈ s ∨ x.down le_sup_right ∈ t}, fun v => ?_⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, AV.down_restr, hs, ht]⟩

def disj (S T : Zone r) : Prop := Disjoint S.carrier T.carrier

def weight (S : Zone r) : ℝ :=
  have : Nonempty ℝ := ⟨0⟩
  Classical.epsilon fun w => 0 ≤ w ∧ w ≤ 1 ∧ (S.carrier = Set.univ → w = 1) ∧ (S.carrier = ∅ → w = 0)

open Classical in
def bill (S : Zone r) : Bill :=
  ⟨fun q v => if h : q = r then (if (h ▸ v) ∈ S.carrier then 1 else 0) else 0,
   ⟨{r}, fun q hq _ => dif_neg (by simpa using hq)⟩⟩

end Zone

structure Mold where
  grade : ℕ
  dim : ℕ
  entries : Fin dim → Fin dim → KB

namespace Mold

def Good (X : Mold) (g : Ground) : Prop :=
  match g with
  | ⊤ => True
  | some F => ∀ i j, X.entries i j ∈ F

def one : Mold := ⟨0, 1, fun _ _ => 1⟩
def add (X Y : Mold) : Mold :=
  ⟨max X.grade Y.grade, X.dim + Y.dim, fun _ _ => 0⟩
def mul (X Y : Mold) : Mold :=
  ⟨X.grade + Y.grade, X.dim * Y.dim, fun _ _ => 0⟩
def num (f : Unit → KB) : Mold := ⟨0, 1, fun _ _ => f ()⟩

structure Mat (X Y : Mold) where
  data : Fin Y.dim → Fin X.dim → KB

namespace Mat

def Global {X Y : Mold} (A : X.Mat Y) (g : Ground) : Prop :=
  match g with
  | ⊤ => True
  | some F => ∀ i j, A.data i j ∈ F

def Good {X Y : Mold} (A : X.Mat Y) (g : Ground) : Prop := A.Global g

def id (X : Mold) : X.Mat X := ⟨fun i j => if i = j then 1 else 0⟩
def add {X Y : Mold} (A B : X.Mat Y) : X.Mat Y := ⟨fun i j => A.data i j + B.data i j⟩
def comp {X Y Z : Mold} (B : Y.Mat Z) (A : X.Mat Y) : X.Mat Z :=
  ⟨fun k i => ∑ j : Fin Y.dim, B.data k j * A.data j i⟩
def ten {X Y Z T : Mold} (A : X.Mat Y) (B : Z.Mat T) : (X.mul Z).Mat (Y.mul T) :=
  ⟨fun _ _ => 0⟩
def entries {X Y : Mold} (A : X.Mat Y) : Set KB :=
  Set.range (Function.uncurry A.data)
def rate {X Y : Mold} (_A : X.Mat Y) (_D : ℕ) : ℝ := 0

end Mat

end Mold

def Pays (d : Bill) (S : Set KB) : Prop :=
  ∀ r (v : Abs r), ∀ x ∈ S, v.abs x ≤ Real.exp (d.coeff r v)

/-! ## 2. Reading, Twist, Lit, ZoneKit, Zonal, Coords -/

structure Reading (W : Coh) (ob : Mold → Prop)
    (adm : {X Y : Mold} → X.Mat Y → Prop) where
  obj : Mold → W.C.Ob
  obj_one : obj Mold.one = 1
  obj_add (X Y) : obj (X.add Y) = HasPlus.plus (obj X) (obj Y)
  obj_mul (X Y) : obj (X.mul Y) = obj X * obj Y
  neutral {X} : ob X → W.Neutral (obj X)
  map {X Y : Mold} : X.Mat Y → W.G.Arr
  map_on {X Y : Mold} (A : X.Mat Y) : Arr.On (map A) (W.η.ob (obj X)) (W.η.ob (obj Y))
  map_id {X} : ob X → map (Mold.Mat.id X) = (W.η.ob (obj X)).id
  map_add {X Y : Mold} {A B : X.Mat Y} :
    adm A → adm B → map (A.add B) = map A + map B
  map_comp {X Y Z : Mold} {B : Y.Mat Z} {A : X.Mat Y} :
    adm B → adm A → map (B.comp A) = Arr.comp (map B) (map A)
  map_ten {X Y Z T : Mold} {A : X.Mat Y} {B : Z.Mat T} :
    adm A → adm B → map (A.ten B) = map A * map B
  ultra : Ultrafilter ℕ
  ultra_le : (ultra : Filter ℕ) ≤ divFilter
  rank {X Y : Mold} {A : X.Mat Y} :
    adm A → Tendsto A.rate ultra (𝓝 (len (map A)))

structure Twist (W : Coh) (g : Ground) where
  line : Bill → W.C.Ob
  isLine {d} : d.Over g → W.Line (line d)
  line_zero : line Bill.zero = 1
  line_add {d e} : d.Over g → e.Over g → line (d.add e) = line d * line e
  monotone {d e} : d.Over g → e.Over g → d.le e → W.Below (line d) (line e)
  d_line {d} : d.Over g → W.d (line d) = d.deg
  cover {d e} : d.Over g → e.Over g → d.sup e = Bill.zero →
    (W.incl (line d) 1).im ⊔ (W.incl (line e) 1).im = (1 : W.C.Ob).full

structure Lit (W : Coh) (g : Ground) extends
    Reading W (fun X => X.Good g) (fun A => A.Global g), Twist W g where
  integral {X Y : Mold} {A : X.Mat Y} {d : Bill} :
    A.Good g → d.Over g → Pays d A.entries →
    W.Integral (obj X) (line d * obj Y) (map A)

structure PreservesLit {W V : Coh} [W.Strict] [V.Strict] {g : Ground}
    (F : W.Map V) (L : Lit W g) (M : Lit V g) : Prop where
  ultra : L.ultra = M.ultra
  obj {X} : X.Good g → F.c.ob (L.obj X) = M.obj X
  map {X Y : Mold} {A : X.Mat Y} :
    A.Global g → F.g.arr (L.map A) = M.map A
  line {d : Bill} : d.Over g → F.c.ob (L.line d) = M.line d

structure ZoneKit (W : Coh) [W.Here] where
  pr {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr
  on {r} (S : Zone r) (A) : Arr.On (pr S A) A A
  natural {r A B f} (S : Zone r) :
    (W.place r).Local A → (W.place r).Local B →
    Arr.On f A B → Arr.comp (pr S B) f = Arr.comp f (pr S A)
  left {r A} (S : Zone r) :
    (W.place r).Local A → ∀ B, pr S (A * B) = pr S A * B.id
  right {r B} (S : Zone r) :
    (W.place r).Local B → ∀ A, pr S (A * B) = A.id * pr S B
  top {r A} : (W.place r).Local A → pr (Zone.top r) A = A.id
  bot {r A} : (W.place r).Local A → pr (Zone.bot r) A = A.zero A
  inf {r A} (S T : Zone r) :
    (W.place r).Local A → pr (S.inter T) A = Arr.comp (pr S A) (pr T A)
  sup {r A} {S T : Zone r} :
    (W.place r).Local A → S.disj T → pr (S.union T) A = pr S A + pr T A
  charge_tape {r} (S : Zone r) {h : ℝ} : 0 ≤ h →
    W.charge (pr S ((W.place r).tape h)).im = S.weight * h

class Zonal (W : Coh) extends W.Here where
  kit : ZoneKit W

def Coh.project (W : Coh) [Zonal W] {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr :=
  Zonal.kit.pr S A

def Coh.part (W : Coh) [Zonal W] {r : RP} (S : Zone r) (A : W.C.Ob) (U : W.C.Cut) : W.C.Cut :=
  (Coh.project W S A).map U

structure LitAgrees {W : Coh} [Zonal W] [W.Linear KB] (L : Lit W ⊤) : Prop where
  line (r : RP) (t : ℝ) : L.line (Bill.smul t (Bill.atRP r)) = (W.place r).line t
  scalar (x : KB) :
    letI : W.G.Linear KB := W.linearGen
    L.map (Mold.Mat.id (Mold.num (fun _ => x))) = (1 : W.G.Ob).sca x

class CohCoords (W : Coh) extends Zonal W, W.Linear KB where
  coords : Lit W ⊤
  agrees : LitAgrees coords

abbrev CohCoords.lit (W : Coh) [CohCoords W] : Lit W ⊤ := CohCoords.coords

class MapCoords {W V : Coh} [CohCoords W] [CohCoords V] (F : W.Map V) : Prop
    extends F.Linear KB where
  here : F.Here
  lit : PreservesLit F (CohCoords.lit W) (CohCoords.lit V)

structure HereData (W : Coh) where
  places : RP → W.Place
  weight (r) : (places r).weight = 1
  extended (r) : (places r).Extended
  coprime {r q} : r ≠ q → (places r).Coprime (places q)

def HereData.toHere {W : Coh} [W.Core] (d : HereData W) : W.Here where
  places := d.places
  weight := d.weight
  extended := d.extended
  coprime := d.coprime

structure AddCoords (W : Coh) [W.Here] where
  kit : ZoneKit W
  linear : W.Linear KB
  lit : Lit W ⊤
  agrees : letI : Zonal W := ⟨kit⟩; letI : W.Linear KB := linear; LitAgrees lit

def AddCoords.toCoords {W : Coh} [W.Here] (d : AddCoords W) : CohCoords W where
  kit := d.kit
  c := d.linear.c
  g := d.linear.g
  c_compatible := d.linear.c_compatible
  g_compatible := d.linear.g_compatible
  η_linear := d.linear.η_linear
  coords := d.lit
  agrees := d.agrees

structure CoordsData (W : Coh) [W.Core] where
  hereData : HereData W
  addCoords : letI : W.Here := hereData.toHere; AddCoords W

def CoordsData.toCoords {W : Coh} [W.Core] (d : CoordsData W) : CohCoords W :=
  letI : W.Here := d.hereData.toHere
  d.addCoords.toCoords

class CoordTheory : Prop where
  install {W : Coh} [W.Here] (L : Lit W ⊤) :
    (∀ r (t : ℝ), L.line (Bill.smul t (Bill.atRP r)) = (W.place r).line t) →
    ∃ d : AddCoords W, letI : CohCoords W := d.toCoords; CohCoords.lit W = L
  install_dense {W : Coh} [W.Core] [W.Dense] [W.TorComplete] (L : Lit W ⊤) :
    ∃ d : CoordsData W, letI : CohCoords W := d.toCoords; CohCoords.lit W = L
  map_here {W V : Coh} [W.Here] [V.Here] [W.Dense] (F : W.Map V) :
    (∀ r t, F.c.ob ((W.place r).line t) = (V.place r).line t) → F.Here
  map_coords {W V : Coh} [CohCoords W] [CohCoords V] (F : W.Map V) [F.Here] :
    PreservesLit F (CohCoords.lit W) (CohCoords.lit V) → MapCoords F
  push_here {W V : Coh} [W.Here] [V.Core] [W.Dense] [V.Dense] [V.TorComplete]
    (F : W.Strong V) : ∃ d : HereData V, letI : V.Here := d.toHere; F.toMap.Here
  push_lit {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    {g : Ground} (L : Lit W g) : ∃ M : Lit V g, PreservesLit F.toMap L M
  trim_lit {W V : Coh} [W.Core] [V.Core] [W.Dense] [CohTrimmed W]
    (F : W.Strong V) [CohMapTrim F.toMap] {g : Ground} (M : Lit V g) :
    ∃ L : Lit W g, PreservesLit F.toMap L M

end Conjectures.Bsd.RadcomMegaC11C13
