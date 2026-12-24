import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.TestsExt
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.LitCoords
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.CohNeutralInst

/-!
Fans, kernel partitions, packet grids, diagonal bounds, `PacketRow`, `GridTest`,
`DBTest`, `PRTest`, `RFPacket`, `IsRFPacket`, `PacketRF.{Core,Laws,Basic,MarkedOn,
Marked,Full}`, `Coh.{qdeg,rVertex,rGv,rAct}` over `RadcomC06Faithful` and `TowerUnified`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C04/Fan/{Defs,KernelPart}.lean, C04/Diagonal/Bound.lean,
C04/Packet/{Defs,RF,Grid,Tests,Full}.lean, C04/Wall/Standard.lean,
C04/Exact/Action.lean, C03/Quotient/Defs.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set MeasureTheory
open scoped BigOperators Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC06Faithful

/-! ## 1. Finite meets & joins, fans, kernel partitions (`C04/Fan/*`) -/

def fmeet {L : Type*} [Lattice L] {ι : Type*} (hi : L) (s : Finset ι) (f : ι → L) : L :=
  s.fold (· ⊓ ·) hi f

def fjoin {L : Type*} [Lattice L] {ι : Type*} (lo : L) (s : Finset ι) (f : ι → L) : L :=
  s.fold (· ⊔ ·) lo f

structure IsComplOn {L : Type*} [Lattice L] (lo hi x y : L) : Prop where
  inf : x ⊓ y = lo
  sup : x ⊔ y = hi

structure SplitsAt {L : Type*} [Lattice L] (x y u : L) : Prop where
  lower : x ⊓ y ≤ u
  upper : u ≤ x ⊔ y
  sup : (u ⊓ x) ⊔ (u ⊓ y) = u

def packetMeet {L : Type*} [Lattice L] {Λ : Type*} (hi : L) (P : Λ → ℝ → L)
    (s : Finset Λ) (d : Λ → ℝ) : L :=
  fmeet hi s (fun g => P g (d g))

def FanPair {L : Type*} [Lattice L] {Λ : Type*} (hi : L) (a : ℝ) (P : Λ → ℝ → L)
    (x y : L) : Prop :=
  ∃ s t : Finset Λ, ∃ d e : Λ → ℝ, Disjoint s t ∧
    (∀ i ∈ s, 0 ≤ d i) ∧ (∀ i ∈ t, 0 ≤ e i) ∧
    (∑ i ∈ s, d i) + (∑ i ∈ t, e i) = a ∧
    packetMeet hi P s d = x ∧ packetMeet hi P t e = y

structure IsFan {L : Type*} [Lattice L] {Λ : Type*} (lo hi : L) (a : ℝ)
    (P : Λ → ℝ → L) : Prop where
  le : lo ≤ hi
  pos : 0 < a
  mem (g t) : P g t ∈ Set.Icc lo hi
  anti (g) : Antitone (P g)
  zero (g) : P g 0 = hi
  full (g) : P g a = lo
  compl {x y} : FanPair hi a P x y → IsComplOn lo hi x y

structure FanStable {L : Type*} [Lattice L] {Λ : Type*} (lo hi : L) (a : ℝ)
    (P : Λ → ℝ → L) (u : L) : Prop where
  mem : u ∈ Set.Icc lo hi
  splits {x y} : FanPair hi a P x y → SplitsAt x y u

structure IsFanFam {L : Type*} [Lattice L] {Λ ι : Type*} (lo hi : L) (s : Set ι)
    (a : ι → ℝ) (P : ι → Λ → ℝ → L) : Prop where
  le : lo ≤ hi
  fan {i} : i ∈ s → IsFan lo hi (a i) (P i)
  stable {i j} : i ∈ s → j ∈ s → i ≠ j →
    ∀ g t, FanStable lo hi (a i) (P i) (P j g t)

structure FamStable {L : Type*} [Lattice L] {Λ ι : Type*} (lo hi : L) (s : Set ι)
    (a : ι → ℝ) (P : ι → Λ → ℝ → L) (u : L) : Prop where
  mem : u ∈ Set.Icc lo hi
  stable {i} : i ∈ s → FanStable lo hi (a i) (P i) u

def packetRect {L : Type*} [Lattice L] {Λ ι : Type*} (lo : L) (P : ι → Λ → ℝ → L)
    (s : Finset ι) (g : ι → Λ) (d : ι → ℝ) : L :=
  fjoin lo s (fun i => P i (g i) (d i))

def kerSet {L G : Type*} [Lattice L] [Finite G] (hi : L) (x : G → L) (s : Set G) : L :=
  fmeet hi (Set.toFinite s).toFinset x

structure KernelPart {L G : Type*} [Lattice L] [Finite G] (lo hi : L) (x : G → L) : Prop where
  le : lo ≤ hi
  mem (g) : x g ∈ Set.Icc lo hi
  univ : kerSet hi x Set.univ = lo
  sup (g) : x g ⊔ kerSet hi x {g}ᶜ = hi

def cellKer {L ι G : Type*} [Lattice L] (lo : L) (x : ι → G → L) (s : Finset ι)
    (g : s → G) : L :=
  fjoin lo s.attach (fun i => x i (g i))

/-! ## 2. Packet grids & diagonal bounds (`C04/Packet/Grid`, `C04/Diagonal/Bound`) -/

namespace PacketGrid

def label {E : SeedEcTower.Curve} {n : ℕ} :
    @AddMonoidHom (curveGrid E (2 ^ n)) (curveDyadic E)
      (by letI := curvePointAdd E; exact inferInstance)
      (by letI := curvePointAdd E; exact inferInstance) := by
  letI := curvePointAdd E
  exact AddSubgroup.inclusion (le_iSup (fun k : ℕ => curveGrid E (2 ^ k)) n)

def depth (a : ℝ) (n : ℕ) : ℝ := a / (2 ^ n) ^ 2

def single {L : Type*} {E : SeedEcTower.Curve} (a : ℝ) (P : curveDyadic E → ℝ → L)
    (n : ℕ) (g : curveGrid E (2 ^ n)) : L :=
  P (label g) (depth a n)

def cell {L ι : Type*} [Lattice L] {E : SeedEcTower.Curve}
    (lo : L) (a : ι → ℝ) (P : ι → curveDyadic E → ℝ → L) (I : Finset ι) (n : ℕ) :
    (I → curveGrid E (2 ^ n)) → L :=
  cellKer lo (fun i => single (a i) (P i) n) I

def ker {L ι : Type*} [Lattice L] [InfSet L] {E : SeedEcTower.Curve}
    (lo hi : L) (a : ι → ℝ) (P : ι → curveDyadic E → ℝ → L)
    (I : Finset ι) (n : ℕ) (s : Set (I → curveGrid E (2 ^ n))) : L := by
  classical
  exact if s = ∅ then hi else hi ⊓ sInf (cell lo a P I n '' s)

def bound {ι : Type*} (B : Box) (K : ℝ) (a : ι → ℝ) (I : Finset ι) (n : ℕ) : ℝ :=
  K * B.band.nuLo * n * (B.h / B.band.ell + ∑ i ∈ I, depth (a i) n)

end PacketGrid

namespace DiagBound

structure Test (α : Type*) where
  h : ℝ
  g : α
  y : ℝ
  z : ℝ

structure Valid {α : Type*} (B : Box) (a c u t : ℝ) (s : Finset α) (d : α → ℝ) : Prop where
  h_pos : 0 < B.h
  u_nonneg : 0 ≤ u
  u_le : u ≤ B.h
  t_nonneg : 0 ≤ t
  d_nonneg : ∀ i ∈ s, 0 ≤ d i
  sum_le : ∑ i ∈ s, d i ≤ B.band.nuHi * a + c

structure Allowed {α : Type*} (B : Box) (depth : ℝ → Prop) (u t : ℝ)
    (s : Finset α) (d : α → ℝ) (r : Test α) : Prop where
  h_nonneg : 0 ≤ r.h
  h_le : r.h ≤ B.h
  y_nonneg : 0 ≤ r.y
  z_nonneg : 0 ≤ r.z
  depth_ok : depth r.y
  small : B.band.nuLo * (r.h - u + r.y) + r.z ≤ t ∨
    (r.g ∈ s ∧ B.band.nuLo * r.y ≤ t + d r.g ∧ r.z ≤ d r.g)

def area (B : Box) (u t : ℝ) : ℝ :=
  (t ^ 2 - (max (t - B.band.nuLo * (B.h - u)) 0) ^ 2) / (2 * B.band.nuLo)

def frac {α : Type*} (B : Box) (a c u t : ℝ) (s : Finset α) (d : α → ℝ) : ℝ :=
  (u + ((B.h - u) * (∑ i ∈ s, (t + d i) * d i) +
    area B u t * (B.band.nuHi * a + c - ∑ i ∈ s, d i)) / (B.band.nuLo * a * c)) / B.h

end DiagBound

def DiagBoundProp {L α : Type*} [LE L] (B : Box) (a c : ℝ) (depth : ℝ → Prop)
    (rank : L → ℝ) (top : L) (pref : ℝ → L) (rect : ℝ → α → ℝ → ℝ → L) : Prop :=
  ∀ ⦃u t : ℝ⦄ ⦃s : Finset α⦄ ⦃d : α → ℝ⦄, DiagBound.Valid B a c u t s d →
  ∀ ⦃tests : Finset (DiagBound.Test α)⦄,
    (∀ r ∈ tests, DiagBound.Allowed B depth u t s d r) →
  ∃ x ≤ top, x ≤ pref u ∧ (∀ r ∈ tests, x ≤ rect r.h r.g r.y r.z) ∧
    rank top - rank x ≤ rank top * DiagBound.frac B a c u t s d

/-! ## 3. Quotient degree, `R` vertices, and right action `rAct` (`C04/Exact/Action`) -/

namespace CohExt

def qdeg (W : Coh) (A : W.C.Ob) (U : W.G.Cut) : ℝ := W.d A - W.deg A U

def rVertexStrict (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] (i : SlotV) :
    (R W P).Map W.C :=
  (rack W P).pt i

instance instRVertexTotal (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] (i : SlotV) :
    (rVertexStrict W P i).Total :=
  (rack W P).total i

instance instRVertexPP (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] (i : SlotV) :
    (rVertexStrict W P i).PP :=
  (rack W P).pp i

def rGv (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] (i : SlotV) :
    (R W P).Map W.G :=
  mapComp W.η (rVertexStrict W P i)

instance instRVertexAb (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] : (R W P).Ab :=
  (rack W P).ab

def rActOb (W : Coh) [W.Here] (P : GoodSet) [RRegular W P]
    (X : (R W P).Ob) (Y : (cohN W).Ob) : (R W P).Ob :=
  Classical.epsilon fun Z : (R W P).Ob =>
    ∀ i : SlotV, (rf W Z).obj i = (rf W X).obj i * Y.1

/-! ## 4. `RFPacket`, `GridTest`, `DBTest`, `PRTest`, `PacketRF.*` (`C04/Packet/*`) -/

abbrev RFPacket (W : Coh) (E : SeedEcTower.Curve) :=
  Box → ℝ → curveDyadic E → ℝ → W.G.Cut

end CohExt

def RatReal (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

def hmatSpan (A : SeedC03.HMat ℕ) (_s : Finset ℕ) (v : SeedC03.QRow ℕ) : ℝ :=
  (SeedEcTower.HMat.quad
    (TowerUnified.HMatEquiv ℕ A)
    (TowerUnified.QMatEquiv Unit ℕ v).adj)

def hmatDetP (A : SeedC03.HMat ℕ) (s : Finset ℕ) : ℝ :=
  ((TowerUnified.HMatEquiv ℕ A).restr s).tr

def hmatPosDefOn (A : SeedC03.HMat ℕ) (s : Finset ℕ) : Prop :=
  (TowerUnified.HMatEquiv ℕ A).PosDefOn s

def hmatDiag (A : SeedC03.HMat ℕ) : Prop :=
  ∀ i j : ℕ, i ≠ j → A i j = 0

def hmatDiagonal (A : SeedC03.HMat ℕ) (i : ℕ) : ℝ := (A i i).re

def rfPacketRat {W : Coh} {E : SeedEcTower.Curve} (F : W.C.RF) (σ : CohExt.RFPacket W E) : Prop :=
  ∀ B w g ⦃b : ℝ⦄, RatReal b → W.Reg (F.S B w) (σ B w g b)

structure IsRFPacket {W : Coh} [Zonal W] {E : SeedEcTower.Curve}
    (F : W.C.RF) (P : GoodSet) (a : ℝ) (σ : CohExt.RFPacket W E) : Prop where
  fan (B w) : IsFan ⊥ (W.η.ob (F.S B w)).full a (σ B w)
  spec_fan {p : Nat.Primes} : p ∈ P → ∀ {d : ℝ}, 0 ≤ d → ∀ B w,
    IsFan ⊥ ((W.place (some p)).red d (F.S B w)).full a
      (fun g b => (W.place (some p)).spec d (F.S B w) (σ B w g b))
  map_rad (B : Box) (p : Nat.Primes) (u v g b) :
    (W.η.arr ((F.slot B).rad p u v)).map (σ B u g b) ≤ σ B v g b
  map_res (B C : Box) (w g b) :
    (W.η.arr (F.res B C w)).map (σ B w g b) ≤ σ C w g b

def dbAmbient {W : Coh} [Coords W] (F : W.C.RF) (B : Box) (w c : ℝ) : W.G.Ob :=
  W.η.ob (F.S B w) * W.η.ob ((lit W).obj (.atom 1 (fun D => ⌈c * (D : ℝ) ^ 2⌉₊) (fun _ => 1)))

structure GridTest (E : SeedEcTower.Curve) where
  A : SeedC03.HMat ℕ
  B : Box
  I : Finset ℕ
  v : ℕ → SeedC03.QRow ℕ
  n : ℕ
  cells : Set (I → curveGrid E (2 ^ n))

namespace GridTest

structure Valid {E : SeedEcTower.Curve} (r : GridTest E) (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : hmatPosDefOn r.A s
  row (i) : i ∈ r.I → PacketRow s (r.v i)
  shape : r.I.card = 1 ∨ hmatDiag r.A ∧ ∃ f : ℕ → ℕ,
    Set.MapsTo f r.I s ∧ Set.InjOn f r.I ∧
    ∀ i ∈ r.I, r.v i = SeedC03.QMat.unitRow (f i)
  pos : 0 < r.n

def a {E : SeedEcTower.Curve} (r : GridTest E) (s : Finset ℕ) (i : ℕ) : ℝ :=
  hmatSpan r.A s (r.v i)

def target {E : SeedEcTower.Curve} (r : GridTest E) (s : Finset ℕ) (K : ℝ) : ℝ :=
  hmatDetP r.A s * r.B.mass * PacketGrid.bound r.B K (r.a s) r.I r.n

end GridTest

structure DBTest (E : SeedEcTower.Curve) where
  A : SeedC03.HMat ℕ
  B : Box
  w : ℝ
  v : SeedC03.QRow ℕ
  c : ℝ
  u : ℝ
  t : ℝ
  anchors : Finset (curveDyadic E)
  d : curveDyadic E → ℝ
  tests : Finset (DiagBound.Test (curveDyadic E))

namespace DBTest

structure Valid {E : SeedEcTower.Curve} (r : DBTest E) (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : hmatPosDefOn r.A s
  row : PacketRow s r.v
  pos : 0 < r.c
  rat : RatReal r.c
  diag : DiagBound.Valid r.B (hmatSpan r.A s r.v) r.c r.u r.t r.anchors r.d
  allowed : ∀ x ∈ r.tests, DiagBound.Allowed r.B (fun _ => True) r.u r.t r.anchors r.d x

def target {E : SeedEcTower.Curve} (r : DBTest E) (s : Finset ℕ) : ℝ :=
  hmatDetP r.A s * r.B.mass * r.c *
    DiagBound.frac r.B (hmatSpan r.A s r.v) r.c r.u r.t r.anchors r.d

end DBTest

inductive PRTest (E : SeedEcTower.Curve)
  | grid : GridTest E → PRTest E
  | db : DBTest E → PRTest E

namespace PRTest

def Valid {E : SeedEcTower.Curve} (r : PRTest E) (s : Finset ℕ) : Prop :=
  match r with | .grid g => g.Valid s | .db d => d.Valid s

def target {E : SeedEcTower.Curve} (r : PRTest E) (s : Finset ℕ) (K : ℝ) : ℝ :=
  match r with | .grid g => g.target s K | .db d => d.target s

end PRTest

namespace PacketRFExt

variable {W : Coh} [W.Here] {P : GoodSet} [RRegular W P] {E : SeedEcTower.Curve}
variable (q : PacketRF W P E)

abbrev rf (A : SeedC03.HMat ℕ) : W.C.RF := RadcomC06Faithful.rf W (q.X A)
abbrev S (A : SeedC03.HMat ℕ) (B : Box) (w : ℝ) : W.C.Ob := (rf q A).S B w
abbrev gS (A : SeedC03.HMat ℕ) (B : Box) (w : ℝ) : W.G.Ob := W.η.ob (S q A B w)
abbrev packet (A : SeedC03.HMat ℕ) (v : SeedC03.QRow ℕ) : CohExt.RFPacket W E := fun B w => q.cut A B w v
abbrev axes (A : SeedC03.HMat ℕ) (i : ℕ) : CohExt.RFPacket W E := packet q A (SeedC03.QMat.unitRow i)
abbrev spec (p : Nat.Primes) (d : ℝ) (A : SeedC03.HMat ℕ) (B : Box) (w : ℝ)
    (v : SeedC03.QRow ℕ) (g : curveDyadic E) (b : ℝ) : W.C.Cut :=
  (W.place (some p)).spec d (S q A B w) (q.cut A B w v g b)

def wallIsRat (s : Finset ℕ) (c : ℝ) : Prop :=
  letI : (R W P).Length := (rpack W P).length
  q.toWallRep.Laws (.axes s false) ∧ q.toWallRep.Cover (.axes s false) ∧
  ∀ ⦃A⦄, (WallDom.axes s false).Valid A → (q.X A).rk = c * hmatDetP A s

structure Core [Zonal W] (s : Finset ℕ) (c : ℝ) : Prop where
  wall : wallIsRat q s c
  le {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    q.cut A B w v g b ≤ (gS q A B w).full
  packet_ok {A v} : (WallDom.rat s).Valid A → hmatPosDefOn A s → PacketRow s v →
    IsRFPacket (rf q A) P (hmatSpan A s v) (packet q A v)
  map_wall {A v} {p : Wall ℤ} : (WallDom.rat s).Valid A → (WallDom.rat s).Step p →
    PacketRow s v → ∀ B w g b,
    ((CohExt.rGv W P (.slot B w)).arr (q.d p A)).map (q.cut A B w v g b) ≤
      q.cut (A + p.wt) B w v g b
  inf {A v} {t : ℝ} : (WallDom.rat s).Valid A → hmatPosDefOn A s → PacketRow s v →
    RatReal t → 0 ≤ t → t ≤ hmatSpan A s v → ∀ B w g,
    q.cut A B w v g (hmatSpan A s v - t) ⊓
      ((CohExt.rGv W P (.slot B w)).arr (q.into ⟨v, 0, t⟩ A)).im = ⊥
  inf_spec {A v} {t : ℝ} : (WallDom.rat s).Valid A → hmatPosDefOn A s → PacketRow s v →
    RatReal t → 0 ≤ t → t ≤ hmatSpan A s v → ∀ {p : Nat.Primes} {d : ℝ},
    p ∈ P → 0 ≤ d → ∀ B w g,
    spec q p d A B w v g (hmatSpan A s v - t) ⊓
      ((W.place (some p)).redArr d ((CohExt.rVertexStrict W P (.slot B w)).arr (q.into ⟨v, 0, t⟩ A))).im = ⊥

structure Laws [Zonal W] (s : Finset ℕ) (c : ℝ) : Prop extends Core q s c where
  fam {A} : (WallDom.rat s).Valid A → hmatPosDefOn A s → hmatDiag A → ∀ B w,
    IsFanFam ⊥ (gS q A B w).full s (hmatDiagonal A) (fun i => axes q A i B w)
  pair {A} {i j : ℕ} {z : ℤ} : (WallDom.rat s).Valid A → hmatPosDefOn A s → hmatDiag A →
    i ∈ s → j ∈ s → i ≠ j → (z = 1 ∨ z = -1) →
    ∀ B w (g g' : curveDyadic E) ⦃b b' : ℝ⦄, 0 ≤ b → 0 ≤ b' →
    q.cut A B w (SeedC03.QMat.unitRow i + z • SeedC03.QMat.unitRow j)
      (by letI := curvePointAdd E; exact g + z • g') (b + b') ≤
      q.cut A B w (SeedC03.QMat.unitRow i) g b ⊔ q.cut A B w (SeedC03.QMat.unitRow j) g' b'

structure Basic [Zonal W] (s : Finset ℕ) (c : ℝ) : Prop extends Laws q s c where
  reg {A v} : (WallDom.rat s).Valid A → PacketRow s v →
    rfPacketRat (rf q A) (packet q A v)

def gridCut (s : Finset ℕ) (r : GridTest E) : W.G.Cut :=
  PacketGrid.ker ⊥ (gS q r.A r.B r.B.mass).full (r.a s)
    (fun i => q.cut r.A r.B r.B.mass (r.v i)) r.I r.n r.cells

def gridPrice (s : Finset ℕ) (r : GridTest E) : ℝ :=
  CohExt.qdeg W (S q r.A r.B r.B.mass) (gridCut q s r)

structure MarkedOn [Coords W] {T : SeedEcTower.Tower} (s : Finset ℕ)
    (grades : SeedC03.HMat ℕ → Prop) (domain : SeedC03.HMat ℕ → SeedC03.QRow ℕ → Prop)
    (m : TowerUnified.MarkMap T (R W P)) : Prop where
  laws : TowerUnified.MarkLaws q.toWallRep (WallDom.rat s) grades m
  cover : TowerUnified.MarkCover q.toWallRep (WallDom.rat s) grades m
  linear {A} : (WallDom.rat s).Valid A → ∀ a : SeedC03.KB,
    Arr.On (m 0 A (algebraMap SeedC03.KB T.A a)) (q.X A) (q.X A) ∧
    ∀ i : SlotV, (CohExt.rVertexStrict W P i).arr (m 0 A (algebraMap SeedC03.KB T.A a)) =
      ((RadcomC06Faithful.rf W (q.X A)).obj i).sca a
  map_cut {A H f v} : (WallDom.rat s).Valid A → grades H → f ∈ TowerUnified.towerH T H →
    PacketRow s v → domain A v → ∀ B w g b,
    ((CohExt.rGv W P (.slot B w)).arr (m H A f)).map (q.cut A B w v g b) ≤
      q.cut (A + H) B w v g b

abbrev Marked [Coords W] {T : SeedEcTower.Tower} (s : Finset ℕ)
    (m : TowerUnified.MarkMap T (R W P)) : Prop :=
  MarkedOn q s (WallDom.rat s).Valid (fun _ _ => True) m

end PacketRFExt

end Conjectures.Bsd.RadcomMegaC07C08
