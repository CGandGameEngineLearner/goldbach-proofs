import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.ZonalCoords

/-!
Faithful plain-term signature export for fans, kernel partitions, `PacketGrid`,
`DiagBound`, horizontal unary/jet cuts, `Zone.Sends`, `IsRFPacket`, `GridTest`,
`DBTest`, `PRTest`, `PacketRF.{Core, Laws, Basic, MarkedOn, Marked, Full}`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
Rank/FMeet.lean, C04/Fan/{Defs,KernelPart}.lean, C04/Diagonal/Bound.lean,
EC/USize.lean, C04/Horizontal/{Unary,Jet}.lean, ST/Frob.lean,
C04/Packet/{RF,Defs,Grid,Tests,Full}.lean, C03/Quotient/Defs.lean,
Cat/Quotient/Defs.lean, Cat/Tensor/Extra.lean, HMat/Span.lean, EC/Tower/DiagPart.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC04C06

open Filter Topology
open scoped BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.RadcomC06Faithful Conjectures.Bsd.TowerUnified

/-! ## 1. Finite meets & joins (`Rank/FMeet.lean`) -/

def fmeet {ι L : Type*} [SemilatticeInf L] (x : L) (s : Finset ι) (f : ι → L) : L :=
  s.fold (· ⊓ ·) x f

def fjoin {ι L : Type*} [SemilatticeSup L] (x : L) (s : Finset ι) (f : ι → L) : L :=
  s.fold (· ⊔ ·) x f

/-! ## 2. Packet fans & kernel partitions (`C04/Fan/{Defs,KernelPart}.lean`) -/

structure IsComplOn {L : Type*} [Lattice L] (lo hi x y : L) : Prop where
  inf : x ⊓ y = lo
  sup : x ⊔ y = hi

structure SplitsAt {L : Type*} [Lattice L] (x y u : L) : Prop where
  lower : x ⊓ y ≤ u
  upper : u ≤ x ⊔ y
  sup : (u ⊓ x) ⊔ (u ⊓ y) = u

def packetMeet {L Λ : Type*} [Lattice L] (hi : L) (P : Λ → ℝ → L) (s : Finset Λ) (d : Λ → ℝ) : L :=
  fmeet hi s (fun g => P g (d g))

def FanPair {L Λ : Type*} [Lattice L] (hi : L) (a : ℝ) (P : Λ → ℝ → L) (x y : L) : Prop :=
  ∃ s t : Finset Λ, ∃ d e : Λ → ℝ, Disjoint s t ∧
    (∀ i ∈ s, 0 ≤ d i) ∧ (∀ i ∈ t, 0 ≤ e i) ∧
    (∑ i ∈ s, d i) + (∑ i ∈ t, e i) = a ∧
    packetMeet hi P s d = x ∧ packetMeet hi P t e = y

structure IsFan {L Λ : Type*} [Lattice L] (lo hi : L) (a : ℝ) (P : Λ → ℝ → L) : Prop where
  le : lo ≤ hi
  pos : 0 < a
  mem (g : Λ) (t : ℝ) : P g t ∈ Set.Icc lo hi
  anti (g : Λ) : Antitone (P g)
  zero (g : Λ) : P g 0 = hi
  full (g : Λ) : P g a = lo
  compl {x y : L} : FanPair hi a P x y → IsComplOn lo hi x y

structure FanStable {L Λ : Type*} [Lattice L] (lo hi : L) (a : ℝ) (P : Λ → ℝ → L) (u : L) : Prop where
  mem : u ∈ Set.Icc lo hi
  splits {x y : L} : FanPair hi a P x y → SplitsAt x y u

structure IsFanFam {L Λ ι : Type*} [Lattice L] (lo hi : L) (s : Set ι)
    (a : ι → ℝ) (P : ι → Λ → ℝ → L) : Prop where
  le : lo ≤ hi
  fan {i : ι} : i ∈ s → IsFan lo hi (a i) (P i)
  stable {i j : ι} : i ∈ s → j ∈ s → i ≠ j →
    ∀ g t, FanStable lo hi (a i) (P i) (P j g t)

def kerSet {L G : Type*} [Lattice L] [Finite G] (hi : L) (x : G → L) (s : Set G) : L :=
  fmeet hi (Set.toFinite s).toFinset x

def cellKer {L ι G : Type*} [Lattice L] (lo : L) (x : ι → G → L)
    (s : Finset ι) (g : s → G) : L :=
  fjoin lo s.attach (fun i => x i (g i))

/-! ## 3. Packet grids (`C04/Packet/Grid.lean`) -/

def gridLabel {E : SeedEcTower.Curve} {n : ℕ} (g : curveGrid E (2 ^ n)) : curveDyadic E := by
  letI : AddCommGroup (curvePoint E) := curvePointAdd E
  exact ⟨g.val, AddSubgroup.mem_iSup_of_mem n g.property⟩

def gridDepth (a : ℝ) (n : ℕ) : ℝ := a / (2 ^ n) ^ 2

def gridSingle {L : Type*} [Lattice L] {E : SeedEcTower.Curve}
    (a : ℝ) (P : curveDyadic E → ℝ → L) (n : ℕ) (g : curveGrid E (2 ^ n)) : L :=
  P (gridLabel g) (gridDepth a n)

def gridCell {L ι : Type*} [Lattice L] {E : SeedEcTower.Curve}
    (lo : L) (a : ι → ℝ) (P : ι → curveDyadic E → ℝ → L)
    (I : Finset ι) (n : ℕ) : (I → curveGrid E (2 ^ n)) → L :=
  cellKer lo (fun i => gridSingle (a i) (P i) n) I

def gridKer {L ι : Type*} [Lattice L] {E : SeedEcTower.Curve}
    (lo hi : L) (a : ι → ℝ) (P : ι → curveDyadic E → ℝ → L)
    (I : Finset ι) (n : ℕ) (cells : Set (I → curveGrid E (2 ^ n))) : L :=
  letI := Classical.propDecidable
  if h : cells.Finite then
    fmeet hi h.toFinset (gridCell lo a P I n)
  else hi

def gridBound {ι : Type*} (B : Box) (K : ℝ) (a : ι → ℝ) (I : Finset ι) (n : ℕ) : ℝ :=
  K * B.nuLo * n * (B.h / B.ell + ∑ i ∈ I, gridDepth (a i) n)

/-! ## 4. Diagonal bounds (`C04/Diagonal/Bound.lean`) -/

structure DiagTest (α : Type*) where
  h : ℝ
  g : α
  y : ℝ
  z : ℝ

structure DiagValid {α : Type*} (B : Box) (a c u t : ℝ) (s : Finset α) (d : α → ℝ) : Prop where
  h_pos : 0 < B.h
  u_nonneg : 0 ≤ u
  u_le : u ≤ B.h
  t_nonneg : 0 ≤ t
  d_nonneg : ∀ i ∈ s, 0 ≤ d i
  sum_le : ∑ i ∈ s, d i ≤ B.nuHi * a + c

structure DiagAllowed {α : Type*} (B : Box) (depth : ℝ → Prop) (u t : ℝ)
    (s : Finset α) (d : α → ℝ) (r : DiagTest α) : Prop where
  h_nonneg : 0 ≤ r.h
  h_le : r.h ≤ B.h
  y_nonneg : 0 ≤ r.y
  z_nonneg : 0 ≤ r.z
  depth_ok : depth r.y
  small : B.nuLo * (r.h - u + r.y) + r.z ≤ t ∨
    (r.g ∈ s ∧ B.nuLo * r.y ≤ t + d r.g ∧ r.z ≤ d r.g)

def diagArea (B : Box) (u t : ℝ) : ℝ :=
  (t ^ 2 - (max (t - B.nuLo * (B.h - u)) 0) ^ 2) / (2 * B.nuLo)

def diagFrac {α : Type*} (B : Box) (a c u t : ℝ) (s : Finset α) (d : α → ℝ) : ℝ :=
  (u + ((B.h - u) * (∑ i ∈ s, (t + d i) * d i) +
    diagArea B u t * (B.nuHi * a + c - ∑ i ∈ s, d i)) / (B.nuLo * a * c)) / B.h

def DiagBound {L α : Type*} [LE L]
    (B : Box) (a c : ℝ) (depth : ℝ → Prop)
    (rank : L → ℝ) (top : L)
    (pref : ℝ → L) (rect : ℝ → α → ℝ → ℝ → L) : Prop :=
  ∀ ⦃u t : ℝ⦄ ⦃s : Finset α⦄ ⦃d : α → ℝ⦄, DiagValid B a c u t s d →
  ∀ ⦃tests : Finset (DiagTest α)⦄, (∀ r ∈ tests, DiagAllowed B depth u t s d r) →
  ∃ x ≤ top, x ≤ pref u ∧ (∀ r ∈ tests, x ≤ rect r.h r.g r.y r.z) ∧
    rank top - rank x ≤ rank top * diagFrac B a c u t s d

/-! ## 5. Unary register, Lattes band sections, jets (`EC/USize`, `C04/Horizontal/{Unary,Jet}`) -/

def usize (w : ℝ) (D : ℕ) : ℕ := 8 * ⌊w * D ^ 2 / 8⌋₊

def moldUnary (w : ℝ) : Mold := Mold.plain 1 (usize w)

def cohUnary (W : Coh) [Coords W] (t w : ℝ) : W.C.Ob :=
  ((lit W).obj (moldUnary w)).tag t

section LattesBand
variable (E : SeedEcTower.Curve) {R : Type*} [CommRing R]

def lattesNum (x u : R) : R := (x ^ 2 - E.a * u ^ 2) ^ 2 - 8 * E.b * x * u ^ 3
def lattesDen (x u : R) : R := 4 * u * (x ^ 3 + E.a * x * u ^ 2 + E.b * u ^ 3)
def lattesQuad (x u : R) : R := 4 * (3 * E.a * x ^ 2 + 9 * E.b * x * u - (E.a : R) ^ 2 * u ^ 2)

def lattesPre (d i : ℕ) (x u : R) : R :=
  if i ≤ d % 4 then x ^ i * u ^ (d % 4 - i)
  else x ^ (i - 1) * u ^ (d % 4 + 3 - i) * lattesQuad E x u

def lattesStep (d i : ℕ) : ℕ := (d - i) / 4

def lattesRow (d j : ℕ) (x u : R) : R :=
  if _ : d = 0 then 1
  else lattesPre E d (j % 4) x u *
    lattesRow (lattesStep d (j % 4)) (j / 4) (lattesNum E x u) (lattesDen E x u)
termination_by d
decreasing_by unfold lattesStep; omega

def lattesHalf (n j : ℕ) (x z : R) : R :=
  z ^ (n % 2) * lattesRow E (n / 2) j x (z ^ 2)

def lattesForm (n j : ℕ) (x y z : R) : R :=
  if j ≤ n / 2 then lattesHalf E n j x z
  else y * lattesHalf E (n - 3) (j - (n / 2 + 1)) x z

def curveBand (A : Type) [CommRing A] (n : ℕ) (j : Fin n) : (E.X A).Fn :=
  lattesForm E n j (E.sx A) (E.sy A) (E.sz A)

def curveBandSec (A : Type) [CommRing A] (n : ℕ) : (Fin n → A) →ₗ[A] (E.X A).Fn where
  toFun c := ∑ j, c j • curveBand E A n j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

/-- Origin formal arc characterized uniquely by `P.z = PowerSeries.X` (`EC/Jet/Arc.lean`). -/
def curveArc (A : Type) [CommRing A] [IsLocalRing A] [E.Smooth A] : E.Proj (PowerSeries A) :=
  Classical.epsilon fun P => P.z = PowerSeries.X

/-- Translated formal arc centered at `P` (`EC/Jet/Basic.lean:32`). -/
def curveArcAt (A : Type) [CommRing A] [IsLocalRing A] [E.Smooth A] (P : E.Proj A) :
    E.Proj (PowerSeries A) :=
  letI : E.Smooth (PowerSeries A) := E.smooth_map PowerSeries.C
  curveArc E A + P.map PowerSeries.C

/-- Vanishing to order `r` along the formal arc at `P` (`EC/Jet/Basic.lean:131`). -/
def curveVan (A : Type) [CommRing A] [IsLocalRing A] [E.Smooth A] (P : E.Proj A)
    (r : ℕ) (s : (E.X A).Fn) : Prop :=
  PowerSeries.X ^ r ∣ (@s (SeedEcTower.AG.LR.of A (PowerSeries A)) (curveArcAt E A P))

end LattesBand

def curveJetSpec (E : SeedEcTower.Curve) (w : ℝ) (P : curvePoint E) (b : ℝ)
    (J : (moldUnary w).Mat (moldUnary b)) : Prop :=
  J.Global ⊤ ∧ ∀ D x, (J D).mulVec x = 0 ↔
    if usize b D < usize w D then
      curveVan E KB (SeedEcTower.Curve.Point.toProj P) (usize b D)
        (curveBandSec E KB (usize w D) x)
    else x = 0

def curveJetChoice (E : SeedEcTower.Curve) (w : ℝ) (P : curvePoint E) (b : ℝ) :
    (moldUnary w).Mat (moldUnary b) :=
  Classical.epsilon (curveJetSpec E w P b)

def cohJet (W : Coh) [Coords W] (E : SeedEcTower.Curve)
    (t w : ℝ) (P : curvePoint E) (b : ℝ) : W.G.Cut :=
  (W.η.arr (((lit W).obj (moldUnary w)).enter t)).map
    ((lit W).map (curveJetChoice E w P (min w b))).ker

/-! ## 6. Quotient codimension, arithmetic Frobenius, `IsRFPacket` (`C04/Packet/RF.lean`) -/

def obCodim {C : Sheet} [C.Length] (X : C.Ob) (U : C.Cut) : ℝ := X.rk - len U

def obCross {C : Sheet} [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V

def cohQdeg (W : Coh) (A : W.C.Ob) (U : W.G.Cut) : ℝ := W.d A - W.deg A U

def avIsFrob {p : Nat.Primes} {K : Type*} [Field K] [Algebra ℚ K]
    (v : AV K (some p)) (g : K ≃ₐ[ℚ] K) : Prop :=
  ∀ x : K, v.abs x ≤ 1 → v.abs (g x - x ^ p.val) < 1

def avFrob {p : Nat.Primes} {K : Type*} [Field K] [Algebra ℚ K]
    (v : AV K (some p)) : K ≃ₐ[ℚ] K :=
  Classical.epsilon (avIsFrob v)

def curveGal (E : SeedEcTower.Curve) (g : KB ≃ₐ[ℚ] KB) :
    @AddEquiv (curvePoint E) (curvePoint E) (curvePointAdd E).toAdd (curvePointAdd E).toAdd := by
  letI : AddCommGroup (curvePoint E) := curvePointAdd E
  refine
    { toFun := fun P => E.map g.toAlgHom.toRingHom P
      invFun := fun P => E.map g.symm.toAlgHom.toRingHom P
      left_inv := fun P =>
        (E.map_map g.toAlgHom.toRingHom g.symm.toAlgHom.toRingHom P).trans (by
          have hcomp : g.symm.toAlgHom.toRingHom.comp g.toAlgHom.toRingHom = RingHom.id KB := by
            ext x; exact g.symm_apply_apply x
          rw [hcomp]
          exact E.map_id P)
      right_inv := fun P =>
        (E.map_map g.symm.toAlgHom.toRingHom g.toAlgHom.toRingHom P).trans (by
          have hcomp : g.toAlgHom.toRingHom.comp g.symm.toAlgHom.toRingHom = RingHom.id KB := by
            ext x; exact g.apply_symm_apply x
          rw [hcomp]
          exact E.map_id P)
      map_add' := fun P Q => by
        have h := (E.map g.toAlgHom.toRingHom).map_add P Q
        exact h }

def zoneSends {p : Nat.Primes} {E : SeedEcTower.Curve} (S : Zone (some p))
    (n : ℤ) (g g' : curveDyadic E) : Prop :=
  ∀ v ∈ S, curveGal E (avFrob v ^ n) g.val = g'.val

abbrev RFPacket (W : Coh) (E : SeedEcTower.Curve) :=
  Box → ℝ → curveDyadic E → ℝ → W.G.Cut

def RFPacketRat {W : Coh} {E : SeedEcTower.Curve} (F : W.C.RF) (σ : RFPacket W E) : Prop :=
  ∀ B w g ⦃b : ℝ⦄, RatReal b → W.Reg (F.S B w) (σ B w g b)

abbrev specPacket {W : Coh} [W.Here] {E : SeedEcTower.Curve} (F : W.C.RF)
    (p : Nat.Primes) (d : ℝ) (σ : RFPacket W E)
    (B : Box) (w : ℝ) (g : curveDyadic E) (b : ℝ) : W.C.Cut :=
  (W.place (some p)).spec d (F.S B w) (σ B w g b)

structure IsRFPacket {W : Coh} [Zonal W] {E : SeedEcTower.Curve}
    (F : W.C.RF) (P : GoodSet) (a : ℝ) (σ : RFPacket W E) : Prop where
  fan (B : Box) (w : ℝ) : IsFan ⊥ (W.η.ob (F.S B w)).full a (σ B w)
  spec_fan {p : Nat.Primes} : p ∈ P → ∀ {d : ℝ}, 0 ≤ d → ∀ B w,
    IsFan ⊥ ((W.place (some p)).red d (F.S B w)).full a (specPacket F p d σ B w)
  map_rad (B : Box) (p : Nat.Primes) (u v : ℝ) (g : curveDyadic E) (b : ℝ) :
    (W.η.arr ((F.slot B).rad p u v)).map (σ B u g b) ≤ σ B v g b
  map_res (B C : Box) (w : ℝ) (g : curveDyadic E) (b : ℝ) :
    (W.η.arr (F.res B C w)).map (σ B w g b) ≤ σ C w g b
  map_cross {p : Nat.Primes} {d : ℝ} {B C : Box} {n : ℤ} :
    p ∈ P → 0 ≤ d → Box.Aligned p d B C →
    C.band.translate (n * logPrime p) = B.band →
    ∀ {S : Zone (some p)} {g g' : curveDyadic E}, zoneSends S n g g' → ∀ w b,
    (Arr.comp (F.cross p d B C w) (project W S ((W.place (some p)).red d (F.S B w)))).map
      (specPacket F p d σ B w g b) ≤ specPacket F p d σ C w g' b

/-! ## 7. `HMat.Diagonal`, `HMat.span`, `PacketRow`, price tests, `PacketRF.{Full, Marked}` -/

def hmatDiagonal {ι : Type} (A : SeedC03.HMat ι) : Prop := ∀ ⦃i j : ι⦄, i ≠ j → A i j = 0

def hmatSpan {ι : Type} (A : SeedC03.HMat ι) (s : Finset ι) (v : SeedC03.QRow ι) : ℝ :=
  let u : SeedC03.QMat (↥s) Unit :=
    ⟨fun i _ => star (v () i.val),
      ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  ((u.adj * Ring.inverse (A.restr s).mat * u).tr)⁻¹

inductive PacketRow (s : Finset ℕ) : SeedC03.QRow ℕ → Prop
  | axis {i : ℕ} (hi : i ∈ s) : PacketRow s (QMat.unitRow i)
  | pair {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
      {z : ℤ} (hz : z = 1 ∨ z = -1) :
      PacketRow s (QMat.unitRow i + z • QMat.unitRow j)

structure GridTest (E : SeedEcTower.Curve) where
  A : SeedC03.HMat ℕ
  B : Box
  I : Finset ℕ
  v : ℕ → SeedC03.QRow ℕ
  n : ℕ
  cells : Set (I → curveGrid E (2 ^ n))

structure GridTestValid {E : SeedEcTower.Curve} (r : GridTest E) (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : r.A.PosDefOn s
  row (i : ℕ) : i ∈ r.I → PacketRow s (r.v i)
  shape : r.I.card = 1 ∨ hmatDiagonal r.A ∧ ∃ f : ℕ → ℕ,
    Set.MapsTo f r.I s ∧ Set.InjOn f r.I ∧
    ∀ i ∈ r.I, r.v i = QMat.unitRow (f i)
  pos : 0 < r.n

def GridTestTarget {E : SeedEcTower.Curve} (r : GridTest E) (s : Finset ℕ) (K : ℝ) : ℝ :=
  (r.A.restr s).detP * r.B.mass *
    gridBound r.B K (fun i => hmatSpan r.A s (r.v i)) r.I r.n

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
  tests : Finset (DiagTest (curveDyadic E))

structure DBTestValid {E : SeedEcTower.Curve} (r : DBTest E) (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : r.A.PosDefOn s
  row : PacketRow s r.v
  pos : 0 < r.c
  rat : RatReal r.c
  diag : DiagValid r.B (hmatSpan r.A s r.v) r.c r.u r.t r.anchors r.d
  allowed : ∀ x ∈ r.tests, DiagAllowed r.B (fun _ => True) r.u r.t r.anchors r.d x

def DBTestTarget {E : SeedEcTower.Curve} (r : DBTest E) (s : Finset ℕ) : ℝ :=
  (r.A.restr s).detP * r.B.mass * r.c *
    diagFrac r.B (hmatSpan r.A s r.v) r.c r.u r.t r.anchors r.d

inductive PRTest (E : SeedEcTower.Curve)
  | grid : GridTest E → PRTest E
  | db : DBTest E → PRTest E

def PRTestValid {E : SeedEcTower.Curve} (r : PRTest E) (s : Finset ℕ) : Prop :=
  match r with
  | .grid g => GridTestValid g s
  | .db d => DBTestValid d s

def PRTestTarget {E : SeedEcTower.Curve} (r : PRTest E) (s : Finset ℕ) (K : ℝ) : ℝ :=
  match r with
  | .grid g => GridTestTarget g s K
  | .db d => DBTestTarget d s

section PacketRFSigs
variable {W : Coh} {P : GoodSet} {E : SeedEcTower.Curve}

abbrev pktRf [W.Here] [RRegular W P] (q : PacketRF W P E) (A : SeedC03.HMat ℕ) : W.C.RF :=
  rf W (q.X A)

abbrev pktS [W.Here] [RRegular W P] (q : PacketRF W P E) (A : SeedC03.HMat ℕ) (B : Box) (w : ℝ) : W.C.Ob :=
  (pktRf q A).S B w

abbrev pktGS [W.Here] [RRegular W P] (q : PacketRF W P E) (A : SeedC03.HMat ℕ) (B : Box) (w : ℝ) : W.G.Ob :=
  W.η.ob (pktS q A B w)

abbrev pktPacket [W.Here] [RRegular W P] (q : PacketRF W P E) (A : SeedC03.HMat ℕ) (v : SeedC03.QRow ℕ) : RFPacket W E :=
  fun B w => q.cut A B w v

abbrev pktAxes [W.Here] [RRegular W P] (q : PacketRF W P E) (A : SeedC03.HMat ℕ) (i : ℕ) : RFPacket W E :=
  pktPacket q A (QMat.unitRow i)

abbrev pktSpec [W.Here] [RRegular W P] (q : PacketRF W P E)
    (p : Nat.Primes) (d : ℝ) (A : SeedC03.HMat ℕ) (B : Box) (w : ℝ)
    (v : SeedC03.QRow ℕ) (g : curveDyadic E) (b : ℝ) : W.C.Cut :=
  (W.place (some p)).spec d (pktS q A B w) (q.cut A B w v g b)

def pktGv (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] (i : SlotV) : (R W P).Map W.G :=
  { Dom := ((rack W P).pt i).Dom
    dom_zero := ((rack W P).pt i).dom_zero
    dom_plus := ((rack W P).pt i).dom_plus
    dom_iso := ((rack W P).pt i).dom_iso
    ob := fun X => W.η.ob (((rack W P).pt i).ob X)
    arr := fun f => W.η.arr (((rack W P).pt i).arr f)
    src_arr := fun f => (W.η.src_arr _).trans (congrArg W.η.ob (((rack W P).pt i).src_arr f))
    tgt_arr := fun f => (W.η.tgt_arr _).trans (congrArg W.η.ob (((rack W P).pt i).tgt_arr f))
    arr_id' := fun X hX => (congrArg W.η.arr (((rack W P).pt i).arr_id' X hX)).trans
      (W.η.arr_id' _ (Map.Total.all _))
    arr_add' := fun f g hp hs ht =>
      (congrArg W.η.arr (((rack W P).pt i).arr_add' f g hp hs ht)).trans
        (W.η.arr_add' _ _ ⟨(((rack W P).pt i).src_arr f).trans (by rw [hp.src]; exact (((rack W P).pt i).src_arr g).symm),
          (((rack W P).pt i).tgt_arr f).trans (by rw [hp.tgt]; exact (((rack W P).pt i).tgt_arr g).symm)⟩
          (Map.Total.all _) (Map.Total.all _))
    arr_comp' := fun g f hm hs ht hu =>
      (congrArg W.η.arr (((rack W P).pt i).arr_comp' g f hm hs ht hu)).trans
        (W.η.arr_comp' _ _ ((((rack W P).pt i).tgt_arr f).trans (by rw [hm]; exact (((rack W P).pt i).src_arr g).symm))
          (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)) }

structure PacketRFCore [Zonal W] [RRegular W P] (q : PacketRF W P E) (s : Finset ℕ) (c : ℝ) : Prop where
  wall :
    letI : (R W P).Length := (rpack W P).length
    q.toWallRep.IsRat s c
  le {A : SeedC03.HMat ℕ} {v : SeedC03.QRow ℕ} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    q.cut A B w v g b ≤ (pktGS q A B w).full
  packet {A : SeedC03.HMat ℕ} {v : SeedC03.QRow ℕ} : (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
    IsRFPacket (pktRf q A) P (hmatSpan A s v) (pktPacket q A v)
  map_wall {A : SeedC03.HMat ℕ} {v : SeedC03.QRow ℕ} {p : Wall ℤ} :
    (WallDom.rat s).Valid A → (WallDom.rat s).Step p → PacketRow s v → ∀ B w g b,
    ((pktGv W P (.slot B w)).arr (q.d p A)).map (q.cut A B w v g b) ≤
      q.cut (A + p.wt) B w v g b
  inf {A : SeedC03.HMat ℕ} {v : SeedC03.QRow ℕ} {t : ℝ} :
    (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
    RatReal t → 0 ≤ t → t ≤ hmatSpan A s v → ∀ B w g,
    q.cut A B w v g (hmatSpan A s v - t) ⊓
      ((pktGv W P (.slot B w)).arr (q.into ⟨v, 0, t⟩ A)).im = ⊥
  inf_spec {A : SeedC03.HMat ℕ} {v : SeedC03.QRow ℕ} {t : ℝ} :
    (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
    RatReal t → 0 ≤ t → t ≤ hmatSpan A s v → ∀ {p : Nat.Primes} {d : ℝ},
    p ∈ P → 0 ≤ d → ∀ B w g,
    pktSpec q p d A B w v g (hmatSpan A s v - t) ⊓
      ((W.place (some p)).redArr d (((rack W P).pt (.slot B w)).arr (q.into ⟨v, 0, t⟩ A))).im = ⊥

structure PacketRFLaws [Zonal W] [RRegular W P] (q : PacketRF W P E) (s : Finset ℕ) (c : ℝ) : Prop
    extends PacketRFCore q s c where
  fam {A : SeedC03.HMat ℕ} : (WallDom.rat s).Valid A → A.PosDefOn s → hmatDiagonal A → ∀ B w,
    IsFanFam ⊥ (pktGS q A B w).full s (fun i => hmatSpan A s (QMat.unitRow i))
      (fun i => pktAxes q A i B w)
  pair {A : SeedC03.HMat ℕ} {i j : ℕ} {z : ℤ} :
    (WallDom.rat s).Valid A → A.PosDefOn s → hmatDiagonal A →
    i ∈ s → j ∈ s → i ≠ j → (z = 1 ∨ z = -1) →
    ∀ B w (g g' : curveDyadic E) ⦃b b' : ℝ⦄, 0 ≤ b → 0 ≤ b' →
    q.cut A B w (QMat.unitRow i + z • QMat.unitRow j) (g + z • g') (b + b') ≤
      q.cut A B w (QMat.unitRow i) g b ⊔ q.cut A B w (QMat.unitRow j) g' b'

structure PacketRFBasic [Zonal W] [RRegular W P] (q : PacketRF W P E) (s : Finset ℕ) (c : ℝ) : Prop
    extends PacketRFLaws q s c where
  reg {A : SeedC03.HMat ℕ} {v : SeedC03.QRow ℕ} : (WallDom.rat s).Valid A → PacketRow s v →
    RFPacketRat (pktRf q A) (pktPacket q A v)

def pktGridCut [W.Here] [RRegular W P] (q : PacketRF W P E) (s : Finset ℕ) (r : GridTest E) : W.G.Cut :=
  gridKer ⊥ (pktGS q r.A r.B r.B.mass).full (fun i => hmatSpan r.A s (r.v i))
    (fun i => q.cut r.A r.B r.B.mass (r.v i)) r.I r.n r.cells

def pktGridPrice [W.Here] [RRegular W P] (q : PacketRF W P E) (s : Finset ℕ) (r : GridTest E) : ℝ :=
  cohQdeg W (pktS q r.A r.B r.B.mass) (pktGridCut q s r)

def dbAmbient [Coords W] (F : W.C.RF) (B : Box) (w c : ℝ) : W.G.Ob :=
  W.η.ob (F.S B w) * W.η.ob (cohUnary W 0 c)

def dbPref [Coords W] (F : W.C.RF) (B : Box) (w c h : ℝ) : W.G.Cut :=
  (W.η.arr (F.res B (B.band.box h) w)).ker * (W.η.ob (cohUnary W 0 c)).full

def dbRect [Coords W] (F : W.C.RF) (σ : RFPacket W E) (B : Box) (w c h : ℝ)
    (g : curveDyadic E) (y z : ℝ) : W.G.Cut :=
  obCross (W.η.ob (F.S B w)) (W.η.ob (cohUnary W 0 c))
    ((W.η.arr (F.res B (B.band.box h) w)).ker ⊔ σ B w g y)
    (cohJet W E 0 c g.val z)

def pktDbCut [Coords W] [RRegular W P] (q : PacketRF W P E) (r : DBTest E) : W.G.Cut :=
  fmeet (dbPref (pktRf q r.A) r.B r.w r.c r.u) r.tests
    (fun x => dbRect (pktRf q r.A) (pktPacket q r.A r.v) r.B r.w r.c x.h x.g x.y x.z)

def pktDbPrice [Coords W] [RRegular W P] (q : PacketRF W P E) (r : DBTest E) : ℝ :=
  obCodim (dbAmbient (pktRf q r.A) r.B r.w r.c) (pktDbCut q r)

def pktPrice [Coords W] [RRegular W P] (q : PacketRF W P E) (s : Finset ℕ) : PRTest E → ℝ
  | .grid g => pktGridPrice q s g
  | .db d => pktDbPrice q d

def pktPriceBound [Coords W] [RRegular W P] (q : PacketRF W P E) (s : Finset ℕ) (c K : ℝ) : Prop :=
  ∀ ⦃r : PRTest E⦄, PRTestValid r s → pktPrice q s r ≤ c * PRTestTarget r s K

/-- Full restriction packet system (`C04/Packet/Full.lean:87`). -/
structure PacketRFFull [Coords W] [RRegular W P] (q : PacketRF W P E)
    (s : Finset ℕ) (c K : ℝ) : Prop extends PacketRFBasic q s c where
  K_nonneg : 0 ≤ K
  priceBound : pktPriceBound q s c K

/-- Marked restriction packet system (`C04/Packet/Defs.lean:136`). -/
structure PacketRFMarkedOn [Coords W] [RRegular W P] [(R W P).Linear KB] {T : SeedEcTower.Tower}
    (q : PacketRF W P E) (s : Finset ℕ) (grades : SeedC03.HMat ℕ → Prop)
    (domain : SeedC03.HMat ℕ → SeedC03.QRow ℕ → Prop) (m : MarkMap T (R W P)) : Prop where
  laws : TowerUnified.MarkLaws q.toWallRep (WallDom.rat s) grades m
  cover : TowerUnified.MarkCover q.toWallRep (WallDom.rat s) grades m
  linear : TowerUnified.MarkLinear q.toWallRep (WallDom.rat s) m
  map_cut {A H : SeedC03.HMat ℕ} {f : T.A} {v : SeedC03.QRow ℕ} :
    (WallDom.rat s).Valid A → grades H → f ∈ towerH T H →
    PacketRow s v → domain A v → ∀ B w g b,
    ((pktGv W P (.slot B w)).arr (m H A f)).map (q.cut A B w v g b) ≤
      q.cut (A + H) B w v g b

abbrev PacketRFMarked [Coords W] [RRegular W P] [(R W P).Linear KB] {T : SeedEcTower.Tower}
    (q : PacketRF W P E) (s : Finset ℕ) (m : MarkMap T (R W P)) : Prop :=
  PacketRFMarkedOn q s (WallDom.rat s).Valid (fun _ _ => True) m

end PacketRFSigs

end Conjectures.Bsd.RadcomMegaC04C06
