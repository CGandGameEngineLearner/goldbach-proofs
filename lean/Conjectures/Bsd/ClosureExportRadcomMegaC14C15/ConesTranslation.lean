import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.MixCore

/-!
Faithful signature-only mirror of C04/Fan/Defs.lean, C04/Packet/RF.lean,
C07/A/{Cell,Grid,Price,Syntax,Single/Defs,Net,Loom/Defs}.lean,
C07/B/{Const,Test}.lean, C03/Quotient/Defs.lean, and
C13/{Coordinates,Translation}.lean
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15

open Filter Topology
open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet (Arr Ob)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Band Box)
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.SeedEcTower

/-- Quotient bundle degree for rational cuts (C03/Quotient/Defs.lean). -/
def qdeg (W : Coh) (A : W.C.Ob) (U : W.G.Cut) : ℝ := W.d A - W.deg A U

section Fans

variable {L : Type*} [Lattice L] {Λ Λ' ι : Type*}

/-- Complementarity on a lattice interval. -/
structure IsComplOn (lo hi x y : L) : Prop where
  inf : x ⊓ y = lo
  sup : x ⊔ y = hi

/-- Cut splitting across x and y. -/
structure SplitsAt (x y u : L) : Prop where
  lower : x ⊓ y ≤ u
  upper : u ≤ x ⊔ y
  sup : (u ⊓ x) ⊔ (u ⊓ y) = u

end Fans

namespace Fan

variable {L : Type*} [Lattice L] [InfSet L] [SupSet L] {Λ Λ' ι : Type*}

def fmeetOf (hi : L) (s : Finset ι) (f : ι → L) : L :=
  sInf (insert hi (f '' (s : Set ι)))

def fjoinOf (lo : L) (s : Finset ι) (f : ι → L) : L :=
  sSup (insert lo (f '' (s : Set ι)))

def packetMeet (hi : L) (P : Λ → ℝ → L) (s : Finset Λ) (d : Λ → ℝ) : L :=
  fmeetOf hi s (fun g => P g (d g))

def FanPair (hi : L) (a : ℝ) (P : Λ → ℝ → L) (x y : L) : Prop :=
  ∃ s t : Finset Λ, ∃ d e : Λ → ℝ, Disjoint s t ∧
    (∀ i ∈ s, 0 ≤ d i) ∧ (∀ i ∈ t, 0 ≤ e i) ∧
    (∑ i ∈ s, d i) + (∑ i ∈ t, e i) = a ∧
    packetMeet hi P s d = x ∧ packetMeet hi P t e = y

structure IsFan (lo hi : L) (a : ℝ) (P : Λ → ℝ → L) : Prop where
  le : lo ≤ hi
  pos : 0 < a
  mem (g t) : P g t ∈ Set.Icc lo hi
  anti (g) : Antitone (P g)
  zero (g) : P g 0 = hi
  full (g) : P g a = lo
  compl {x y} : FanPair hi a P x y → IsComplOn lo hi x y

structure FanStable (lo hi : L) (a : ℝ) (P : Λ → ℝ → L) (u : L) : Prop where
  mem : u ∈ Set.Icc lo hi
  splits {x y} : FanPair hi a P x y → SplitsAt x y u

structure IsFanFam (lo hi : L) (s : Set ι) (a : ι → ℝ) (P : ι → Λ → ℝ → L) : Prop where
  le : lo ≤ hi
  fan {i} : i ∈ s → IsFan lo hi (a i) (P i)
  stable {i j} : i ∈ s → j ∈ s → i ≠ j → ∀ g t, FanStable lo hi (a i) (P i) (P j g t)

structure FamStable (lo hi : L) (s : Set ι) (a : ι → ℝ) (P : ι → Λ → ℝ → L) (u : L) : Prop where
  mem : u ∈ Set.Icc lo hi
  stable {i} : i ∈ s → FanStable lo hi (a i) (P i) u

end Fan

/-- Generic kernel packet on each RF slot. -/
abbrev RFPacket (W : Coh) (E : Curve) := Box → ℝ → Ec.dyadic E → ℝ → W.G.Cut

def RFPacketReg {W : Coh} {E : Curve} (F : W.C.RF) (σ : RFPacket W E) : Prop :=
  ∀ B w g b, W.Reg (F.S B w) (σ B w g b)

def IsFrob {p : Nat.Primes} (v : Conjectures.Bsd.SeedC03.Abs (some p)) (g : Gal(KB/ℚ)) : Prop :=
  ∀ x, v.abs x ≤ 1 → v.abs (g x - x ^ p.val) < 1

def avFrob {p : Nat.Primes} (v : Conjectures.Bsd.SeedC03.Abs (some p)) : Gal(KB/ℚ) :=
  Classical.epsilon (IsFrob v)

def ZoneSends {p : Nat.Primes} {E : Curve} (S : Zone (some p))
    (n : ℤ) (g g' : Ec.dyadic E) : Prop :=
  ∀ v ∈ S, Ec.gal E (avFrob v ^ n) g.val = g'.val

/-- Single RF packet laws at span a. -/
structure IsRFPacket {W : Coh} [Coh.Zonal W] {E : Curve}
    (F : W.C.RF) (P : GoodSet) (a : ℝ) (σ : RFPacket W E) : Prop where
  fan (B w) : Fan.IsFan ⊥ (W.η.ob (F.S B w)).full a (σ B w)
  spec_fan {p : Nat.Primes} : p ∈ P → ∀ {d : ℝ}, 0 ≤ d → ∀ B w,
    Fan.IsFan ⊥ ((W.place (some p)).red d (F.S B w)).full a
      (fun g b => (W.place (some p)).spec d (F.S B w) (σ B w g b))
  map_rad (B : Box) (p : Nat.Primes) (u v g b) :
    (W.η.arr ((F.slot B).rad p u v)).map (σ B u g b) ≤ σ B v g b
  map_res (B C : Box) (w g b) :
    (W.η.arr (F.res B C w)).map (σ B w g b) ≤ σ C w g b

/-- Family of pairwise compatible RF packets. -/
structure IsRFPacketFam {W : Coh} [Coh.Zonal W] {E : Curve}
    (F : W.C.RF) (P : GoodSet) {ι : Type*} (s : Set ι)
    (a : ι → ℝ) (σ : ι → RFPacket W E) : Prop where
  packet {i} : i ∈ s → IsRFPacket F P (a i) (σ i)
  fam (B w) : Fan.IsFanFam ⊥ (W.η.ob (F.S B w)).full s a (fun i => σ i B w)

namespace Cones

def harm (A c : ℝ) : ℝ := A * c / (A + c)
def cap (a c t : ℝ) : ℝ := harm (Real.exp t * a) c

structure Cell extends box : Box where
  u : ℝ
  u_nonneg : 0 ≤ u
  u_le : u ≤ h

namespace Cell

def closed (c : Cell) : Set (ℝ × ℝ) := Set.Icc c.lo c.hi ×ˢ Set.Icc c.u c.h
def half (c : Cell) : Set (ℝ × ℝ) := Set.Ioc c.lo c.hi ×ˢ Set.Ioc c.u c.h
def area (c : Cell) : ℝ := c.ell * (c.h - c.u)
def floor (c : Cell) : Box := ⟨c.band, c.u, c.u_nonneg⟩

end Cell

def boxCell (B : Box) : Cell := ⟨B, 0, le_rfl, B.h_nonneg⟩

structure BandBin (I L R : Band) : Prop where
  lo : L.lo = I.lo
  hi : R.hi = I.hi
  mid : L.hi = R.lo

structure BoxBin (B L R : Box) : Prop where
  band : BandBin B.band L.band R.band
  h_left : L.h = B.h
  h_right : R.h = B.h

structure Price where
  level : ℝ → ℝ
  slope : ℝ → ℝ

namespace Price

def surplus (P : Price) (x : ℝ × ℝ) : ℝ := P.level x.1 - P.slope x.1 * x.2
def q (P : Price) (x : ℝ × ℝ) : ℝ := max (P.surplus x) 0
def frac (P : Price) (a c : ℝ) (x : ℝ × ℝ) : ℝ := min 1 (P.q x / cap a c x.1)
def const (e l : ℝ) : Price := ⟨fun _ => e, fun _ => l⟩

structure Valid (P : Price) (I : Band) : Prop where
  level : Continuous P.level
  slope : Continuous P.slope
  le : ∀ t ∈ Set.Icc I.lo I.hi, Real.exp t ≤ P.slope t

end Price

structure Test where
  s : Finset ℕ
  price : Price

def Test.const (s : Finset ℕ) (e l : ℝ) : Test := ⟨s, Price.const e l⟩

structure Shape where
  Y : Finset ℕ
  Z : Finset ℕ
  a : ℕ → ℝ
  c : ℕ → ℝ

def Shape.axes (s : Shape) : Finset (ℕ ⊕ ℕ) := s.Y.disjSum s.Z
def Shape.width (s : Shape) : ℕ ⊕ ℕ → ℝ := Sum.elim s.a s.c

structure Pairing (Λ : Type*) where
  s : Finset ℕ
  j : ℕ → ℕ
  tag : ℕ → Λ → Λ

namespace Pairing

def same {Λ : Type*} (s : Finset ℕ) (j : ℕ → ℕ) : Pairing Λ := ⟨s, j, fun _ g => g⟩
def offset {Λ : Type*} [Add Λ] (s : Finset ℕ) (j : ℕ → ℕ) (τ : ℕ → Λ) : Pairing Λ :=
  ⟨s, j, fun i g => g + τ (j i)⟩

structure Valid {Λ : Type*} (p : Pairing Λ) (Y Z : Finset ℕ) : Prop where
  left : p.s ⊆ Y
  right : ∀ i ∈ p.s, p.j i ∈ Z
  inj : Set.InjOn p.j p.s

end Pairing

structure Grant (Λ : Type*) where
  b : Box
  g : ℕ → Λ
  y : ℕ → ℝ
  z : ℕ → ℝ

def Grant.Valid {Λ : Type*} (r : Grant Λ) (B : Box) (s : Finset ℕ) : Prop :=
  r.b ≤ B ∧ (∀ i ∈ s, 0 ≤ r.y i) ∧ (∀ i ∈ s, 0 ≤ r.z i)

def Grant.cost {Λ : Type*} (r : Grant Λ) (s : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, (Real.exp t * r.y i + r.z i)

def Test.Allows {Λ : Type*} (t : Test) (r : Grant Λ) : Prop :=
  ∀ x ∈ (boxCell r.b).closed, r.cost t.s x.1 ≤ t.price.surplus x

structure Grid (L : Type*) where
  lo : L
  hi : L
  box : Box → L

namespace Grid

variable {L : Type*} [Lattice L]

structure Basic (g : Grid L) (B : Box) : Prop where
  bound ⦃A : Box⦄ : A ≤ B → g.box A ∈ Set.Icc g.lo g.hi
  root : g.box B = g.lo
  zero ⦃A : Box⦄ : A ≤ B → A.h = 0 → g.box A = g.hi
  anti ⦃A A' : Box⦄ : A ≤ A' → A' ≤ B → g.box A' ≤ g.box A
  split_inf ⦃A l r : Box⦄ : A ≤ B → BoxBin A l r → g.box l ⊓ g.box r = g.box A
  split_sup ⦃A l r : Box⦄ : A ≤ B → BoxBin A l r → g.box l ⊔ g.box r = g.hi

structure Uniform (g : Grid L) (B : Box) (r : L → ℝ) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  mass ⦃A : Box⦄ : A ≤ B → r g.hi - r (g.box A) = m * A.mass

def onCell (g : Grid L) (x : Box → L) (c : Cell) : L :=
  g.box c.floor ⊓ x c.box

def amount (g : Grid L) (r : L → ℝ) (x : Box → L) (c : Cell) : ℝ :=
  r (g.box c.floor) - r (g.onCell x c)

end Grid

structure Net (Λ L : Type*) extends Grid L where
  y : ℕ → Λ → ℝ → L
  z : ℕ → Λ → ℝ → L

namespace Net

variable {Λ L : Type*} [Lattice L] [InfSet L] [SupSet L] (n : Net Λ L)

def packet : ℕ ⊕ ℕ → Λ → ℝ → L := Sum.elim n.y n.z

def rect (p : Pairing Λ) (s : Finset ℕ) (r : Grant Λ) : L :=
  Fan.fjoinOf (n.box r.b) s fun i =>
    n.y i (r.g i) (r.y i) ⊔ n.z (p.j i) (p.tag i (r.g i)) (r.z i)

def span (p : Pairing Λ) (s : Finset ℕ) (ok : Grant Λ → Prop) : L :=
  sInf (insert n.hi (n.rect p s '' {r | ok r}))

def cone (B : Box) (p : Pairing Λ) (t : Test) : L :=
  n.span p t.s fun r =>
    r.Valid B t.s ∧ ∀ x ∈ (boxCell r.b).closed, r.cost t.s x.1 ≤ t.price.surplus x

structure Basic (B : Box) (sh : Shape) : Prop where
  grid : n.toGrid.Basic B
  fans : Fan.IsFanFam n.lo n.hi sh.axes sh.width n.packet
  stable ⦃b : Box⦄ : b ≤ B → Fan.FamStable n.lo n.hi sh.axes sh.width n.packet (n.box b)

structure Uniform (B : Box) (sh : Shape) (rank : L → ℝ) (m : ℝ) : Prop
    extends n.Basic B sh where
  mass : n.toGrid.Uniform B rank m

structure Law (B : Box) (sh : Shape) (rank : L → ℝ) (m : ℝ) (p : Pairing Λ) : Prop
    extends n.Uniform B sh rank m where
  pairing : p.Valid sh.Y sh.Z
  bij : ∀ i ∈ p.s, Function.Bijective (p.tag i)

end Net

structure Loom (W : Coh) (Λ : Type*) where
  R : W.C.RF
  packY : ℕ → Box → ℝ → Λ → ℝ → W.G.Cut
  Z : W.C.Ob
  packZ : ℕ → Λ → ℝ → W.G.Cut

namespace Loom

variable {W : Coh} {Λ : Type*} (l : Loom W Λ)

def obj (B : Box) (w : ℝ) : W.C.Ob := l.R.S B w * l.Z

def net (B : Box) (w : ℝ) : Net Λ W.G.Cut where
  lo := ⊥
  hi := (W.η.ob (l.obj B w)).full
  box A := (W.η.arr (l.R.res B A w)).ker * (W.η.ob l.Z).full
  y i g d := l.packY i B w g d * (W.η.ob l.Z).full
  z i g d := (W.η.ob (l.R.S B w)).full * l.packZ i g d

def mult : ℝ := l.R.ρ * W.r l.Z

def locNet [W.Here] (B : Box) (w : ℝ) (p : Nat.Primes) (d : ℝ) : Net Λ W.C.Cut :=
  let n := l.net B w
  let sp := (W.place (some p)).spec d (l.obj B w)
  { lo := ⊥
    hi := ((W.place (some p)).red d (l.obj B w)).full
    box A := sp (n.box A)
    y i g x := sp (n.y i g x)
    z i g x := sp (n.z i g x) }

structure Law [W.Here] (Ps : GoodSet) (sh : Shape) (m : Pairing Λ) : Prop where
  generic (B : Box) (w : ℝ) : (l.net B w).Law B sh len l.mult m
  loc (B : Box) (w : ℝ) {p : Nat.Primes} {d : ℝ} : p ∈ Ps → 0 ≤ d →
    (l.locNet B w p d).Law B sh W.charge (d * l.mult) m

end Loom

end Cones

/-- Horizontal simplex kernel for a tuple of labels at total depth e. -/
def horizontalCut {C : Sheet} [InfSet C.Cut] [SupSet C.Cut] {Λ : Type*}
    (X : C.Ob) (p : ℕ → Λ → ℝ → C.Cut) (Z : Finset ℕ) (g : ℕ → Λ) (e : ℝ) : C.Cut :=
  sInf (insert X.full <|
    (fun d : ℕ → ℝ => Fan.fjoinOf ⊥ Z fun i => p i (g i) (d i)) ''
    {d | (∀ i ∈ Z, 0 ≤ d i) ∧ ∑ i ∈ Z, d i ≤ e})

def horizontalTestCut {C : Sheet} [C.Tensor] [C.Rectangle] [InfSet C.Cut] [SupSet C.Cut]
    {Λ ι : Type*} (X : C.Ob) (p : ℕ → Λ → ℝ → C.Cut) (Z : Finset ℕ) (M : C.Ob)
    (s : Finset ι) (τ : ι → ℕ → Λ) (K : ι → C.Cut) (e : ℝ) : C.Cut :=
  Fan.fmeetOf (X * M).full s fun i =>
    horizontalCut X p Z (τ i) e * M.full ⊔ X.full * K i

def pairedTestCut {W : Coh} {Λ ι : Type*} [Add Λ] (l : Cones.Loom W Λ)
    (B : Box) (w : ℝ) (Y : Finset ℕ) (j : ℕ → ℕ) (M : W.G.Ob)
    (s : Finset ι) (τ : ι → ℕ → Λ) (K : ι → W.G.Cut) (e a : ℝ) : W.G.Cut :=
  let X := W.η.ob (l.obj B w)
  Fan.fmeetOf (X * M).full s fun i =>
    (l.net B w).cone B (Cones.Pairing.offset Y j (τ i)) (Cones.Test.const Y e a) * M.full ⊔
      X.full * K i

namespace Translation

open Mix Cones

def y {d : ℕ} (j : Fin d) : ℕ := 8 * j.val + 4
def Y (d : ℕ) : Finset ℕ := Finset.univ.image (@y d)
def va : ℕ := 6

structure PostsOK {a d : ℕ} (p : Fin d → Post a) (i : Fin a) : Prop where
  spread : Spread p
  dir (j : Fin d) : (p j).lane.1 = i

def mate {a d : ℕ} (p : Fin d → Post a) : ℕ → ℕ :=
  Function.extend y (fun j => (p j).z) fun _ => if h : 0 < d then (p ⟨0, h⟩).z else 0

structure Bank (W : Coh) (E : Curve) where
  R : W.C.RF
  σ : ℕ → RFPacket W E

structure Bank.Vertical {W : Coh} [Coh.Zonal W] {E : Curve}
    (b : Bank W E) (Ps : GoodSet) (d : ℕ) (w : ℚ) : Prop where
  rf : b.R.IsRF Ps
  mult : b.R.ρ = (w : ℝ) ^ d
  packets : IsRFPacketFam b.R Ps (Y d : Set ℕ) (fun _ => (w : ℝ)) b.σ
  reg {j : ℕ} : j ∈ Y d → RFPacketReg b.R (b.σ j)
  cheap {j : ℕ} : j ∈ Y d → ∀ (B : Box) (g : Ec.dyadic E) (u : ℝ),
    Tendsto (fun t =>
      let D : Box := ⟨B.band.translate t, B.h, B.h_nonneg⟩
      qdeg W (b.R.S D D.mass) (b.σ j D D.mass g u)) atBot (𝓝 0)

def shape {a d : ℕ} (p : Fin d → Post a) (w A : ℚ) : Shape where
  Y := Y d
  Z := (frames p).mark
  a _ := (w : ℝ)
  c _ := (A : ℝ)

def Bank.loom {T : Tower} {W : Coh} {a d : ℕ} (gs : GaugeSpec T.E)
    (b : Bank W T.E) (M : Mix T W a) (p : Fin d → Post a) (t : Fin d → ℚ) (A : ℚ) :
    Loom W (Ec.dyadic T.E) where
  R := b.R
  packY := b.σ
  Z := M.obj (frames p) (rays p t A)
  packZ := M.hpacket gs (frames p) (rays p t A)

structure CostLE {W : Coh} (X : W.C.Ob) (U : W.G.Cut) (F : ℝ) : Prop where
  reg : W.Reg X U
  le : qdeg W X U ≤ F * W.r X

def Budget {T : Tower} {W : Coh} {a : ℕ} (gs : GaugeSpec T.E) (M : Mix T W a)
    (Z : Finset ℕ) (A : ℚ) (S : W.C.Ob) {ι : Type*} (s : Finset ι)
    (τ : ι → ℕ → Ec.dyadic T.E) (K : ι → W.G.Cut) (r F : ℝ) : Prop :=
  ∀ A' ∈ Set.Icc A (2 * A), ∀ e ∈ Set.Icc 0 r,
    let Q := A' • HMat.diagId Z
    let X := M.obj ⟨Z, ∅⟩ Q
    CostLE (X * S)
      (horizontalTestCut (W.η.ob X) (M.hpacket gs ⟨Z, ∅⟩ Q) Z (W.η.ob S) s τ K e) F

structure Joint {T : Tower} {W : Coh} [Coh.Zonal W] {a d : ℕ}
    (gs : GaugeSpec T.E) (M : Mix T W a) (Ps : GoodSet) (C : ℝ)
    (l : Loom W (Ec.dyadic T.E)) (p : Fin d → Post a) (w A : ℚ) : Prop where
  law (τ) : l.Law Ps (shape p w A) (Pairing.offset (Y d) (mate p) τ)
  unary : d = 1 → w = 1 → ∀ {B : Box}, 0 < B.h → B.h ≤ B.ell → B.nuLo = (A : ℝ) →
    ∃ e ∈ Set.Ioo (0.001 * (A : ℝ)) (0.001000001 * (A : ℝ)),
      CostLE (l.obj B B.mass)
        ((l.net B B.mass).cone B (Pairing.same (Y d) (mate p)) (Test.const (Y d) e (2 * (A : ℝ))))
        (C * (A : ℝ))
  amplified {B : Box} {S : W.C.Ob} {ι : Type}
      {s : Finset ι} {τ : ι → ℕ → Ec.dyadic T.E} {K : ι → W.G.Cut} {r F L : ℝ} {N : ℕ} :
    0 < B.h → B.nuHi ≤ L → W.Neutral S → 0 < W.r S → (∀ i ∈ s, W.Reg S (K i)) →
    0 < r → r ≤ (A : ℝ) / 100 → 0 ≤ F →
    Budget gs M (frames p).mark A S s τ K r F →
    (10 : ℝ) ^ 10 * (d : ℝ) ^ 3 * (A : ℝ) ≤ (2 : ℝ) ^ N * r →
    (10 : ℝ) ^ 8 * (d : ℝ) ^ 2 * (A : ℝ) / B.nuLo ≤ (w : ℝ) →
    ∃ e ∈ Set.Ioo (r / 2) r,
      CostLE (l.obj B B.mass * S)
        (pairedTestCut l B B.mass (Y d) (mate p) (W.η.ob S) s τ K e L)
        (C * (F + (B.nuLo * B.h / B.ell + r) * ((N : ℝ) + 1) ^ 2))

structure Bank.Output {T : Tower} {W : Coh} [Coh.Zonal W] {a d : ℕ}
    (gs : GaugeSpec T.E) (b : Bank W T.E) (M : Mix T W a)
    (Ps : GoodSet) (C : ℝ) (i : Fin a) (w : ℚ) (t : Fin d → ℚ) : Prop
    extends b.Vertical Ps d w where
  joint {p : Fin d → Post a} : PostsOK p i → ∀ {A : ℚ}, 0 < A →
    Joint gs M Ps C (b.loom gs M p t A) p w A

def At {T : Tower} {W : Coh} [Coh.Zonal W] {a : ℕ}
    (gs : GaugeSpec T.E) (M : Mix T W a) (Ps : GoodSet) (C : ℝ) : Prop :=
  ∀ (i : Fin a) {d : ℕ}, 0 < d → ∀ {w : ℚ}, 0 < w → ∀ (t : Fin d → ℚ),
    ∃ b : Bank W T.E, b.Output gs M Ps C i w t

end Translation

namespace Mix

/-- Translation provider class required by C15.Stage. -/
class Translates {T : Tower} {W : Coh} {a : ℕ} [Coh.Zonal W]
    (gs : GaugeSpec T.E) (M : Mix T W a) (Ps : GoodSet) : Prop where
  exists_at : ∃ C, 1 ≤ C ∧ Translation.At gs M Ps C

end Mix

end Conjectures.Bsd.MegaC14C15
