import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC14C15a
import Conjectures.Bsd.ClosureExportRadcomBook2Keep

/-!
Faithful signature-only mirror of EC/Defs.lean, EC/Metric/Kappa.lean,
EC/Local/Grid.lean, EC/Jet/Basic.lean, LitMult/{Base,Defs,Coord,Wall,Bracket}.lean,
and C15/Brkt.lean over SeedEcTower and ClosureExportTowerBridge
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15

open Filter CategoryTheory
open Conjectures.Bsd.SeedC03 (RP)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space

/-- Uniform arithmetic cost envelope at place r. -/
def kCost : RP → ℕ → ℝ
  | none, n => n
  | some p, n =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(n : ℚ_[p.val])‖⁻¹

/-- Archimedean loss factor (1 at finite places). -/
def archLoss : RP → ℝ → ℝ
  | none, c => c
  | some _, _ => 1

/-- Good reduction at primes p >= 5 not dividing the short-Weierstrass discriminant. -/
def CurveGood (E : Curve) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬ (p.val : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2

/-- Curve of a given color (E or auxiliary curve M). -/
def colorCurve (c : Color) (E : Curve) : Curve :=
  match c with
  | .E => E
  | .M => Conjectures.Bsd.SeedEC.Curve.aux

namespace Ec

variable (E : Curve)

/-- Full world space of infinite colored curve powers. -/
abbrev world := E.powX KB color

/-- n-torsion over KB. -/
def grid (n : ℕ) : AddSubgroup (E.Point KB) := (nsmulAddMonoidHom n).ker

/-- 2-primary torsion subgroup. -/
def dyadic : AddSubgroup (E.Point KB) :=
  { carrier := {P | ∃ k : ℕ, P ∈ grid E (2 ^ k)},
    zero_mem' := ⟨0, (grid E _).zero_mem⟩,
    neg_mem' := by
      rintro P ⟨j, hp⟩
      exact ⟨j, (grid E _).neg_mem hp⟩, add_mem' := by
      rintro P Q ⟨j, hp⟩ ⟨k, hq⟩
      have hm : ∀ {a b : ℕ} {R : E.Point KB}, a ∣ b → R ∈ grid E a → R ∈ grid E b := by
        rintro a b R ⟨c, rfl⟩ hR
        change (a * c) • R = 0
        rw [Nat.mul_comm, mul_smul]
        change c • (a • R) = 0
        rw [show a • R = 0 from hR, smul_zero]
      exact ⟨max j k, (grid E _).add_mem
        (hm (pow_dvd_pow 2 (le_max_left j k)) hp)
        (hm (pow_dvd_pow 2 (le_max_right j k)) hq)⟩ }

open Classical in
/-- Galois action on algebraic points. -/
def gal (g : Gal(KB/ℚ)) : E.Point KB ≃+ E.Point KB where
  toFun := Conjectures.Bsd.SeedEcTower.Curve.map E g.toAlgHom.toRingHom
  invFun := Conjectures.Bsd.SeedEcTower.Curve.map E g.symm.toAlgHom.toRingHom
  left_inv P := by
    change WeierstrassCurve.Affine.Point.map g.symm.toAlgHom.toRingHom.toIntAlgHom
      (WeierstrassCurve.Affine.Point.map g.toAlgHom.toRingHom.toIntAlgHom P) = P
    cases P with
    | zero => rfl
    | some x y h =>
      change WeierstrassCurve.Affine.Point.some (g.symm (g x)) (g.symm (g y)) _ =
        WeierstrassCurve.Affine.Point.some x y h
      simp only [AlgEquiv.symm_apply_apply]
  right_inv P := by
    change WeierstrassCurve.Affine.Point.map g.toAlgHom.toRingHom.toIntAlgHom
      (WeierstrassCurve.Affine.Point.map g.symm.toAlgHom.toRingHom.toIntAlgHom P) = P
    cases P with
    | zero => rfl
    | some x y h =>
      change WeierstrassCurve.Affine.Point.some (g (g.symm x)) (g (g.symm y)) _ =
        WeierstrassCurve.Affine.Point.some x y h
      simp only [AlgEquiv.apply_symm_apply]
  map_add' := map_add _

/-- Projection onto the i-th E-colored axis. -/
def projE (i : ℕ) : world E ⟶ E.X KB :=
  E.axisAt KB .E color i

/-- Width line bundle on the world space. -/
abbrev wLine (W : HMat ℕ) : Line (world E) :=
  E.width kbI color W

/-- Width line bundle scaled by D^2. -/
abbrev dLine (D : ℕ) (W : HMat ℕ) : Line (world E) :=
  wLine E (D ^ 2 • W)

/-- Translated local coordinate z centered at P. -/
def zAt {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A] (P : E.Proj A) : (E.X A).Fn :=
  fun {R} Q => (Q - P.map (algebraMap A R)).z

/-- Determinant bracket of two length-2 columns. -/
def brkt {R : Type*} [CommRing R] (x y : Bool → R) : R :=
  x false * y true - x true * y false

end Ec

/-- Pointwise size gauge interface (abstracting EC/Metric/Gauge.lean). -/
structure GaugeSpec (E : Curve) where
  size : ∀ {r : RP}, Conjectures.Bsd.SeedC03.Abs r →
    Line (Ec.world E) → (Ec.world E).Fn → (∀ {R : LR KB}, Ec.world E R → ℝ)
  isOver : Conjectures.Bsd.SeedC03.NF → (Ec.world E).Fn → Prop
  deck : HMat ℕ → (pt KB ⟶ Ec.world E) → (Ec.world E).Fn →ₗ[KB] (Ec.world E).Fn
  thetaDeck : ∀ (c : Color), ℕ → (pt KB ⟶ (colorCurve c E).X KB) →
    ((colorCurve c E).X KB).Fn → ((colorCurve c E).X KB).Fn
  normScale : Color → ℕ
  normScale_pos : ∀ c, 0 < normScale c
  wallCost : ℝ
  wallCost_nonneg : 0 ≤ wallCost
  denom : Option KB → ℕ
  denom_pos : ∀ a, 0 < denom a

/-- Canonical classical placeholder for gauge specifications inside signatures. -/
class Arithmetic : Prop where
  nonempty_gauge (E : Curve) : Nonempty (GaugeSpec E)

/-- Sequence of raw sections on the world space of E. -/
abbrev LitMult (E : Curve) := ℕ → (Ec.world E).Fn

namespace LitMult

/-- Nonnegative rational exponent scaled by D^2, rounded to a multiple of 8. -/
def k (r : ℚ) (D : ℕ) : ℕ := Conjectures.Bsd.RadcomC14C15A.usize (r : ℝ) D

/-- Fixed raw function raised to varying powers k r D. -/
def bake {E : Curve} (f : (Ec.world E).Fn) (r : ℚ) : LitMult E :=
  fun D => f ^ k r D

/-- Uniform gauge bound for a line section. -/
def LineLE {E : Curve} (gs : GaugeSpec E) (L : Line (Ec.world E)) {r : RP}
    (v : Conjectures.Bsd.SeedC03.Abs r) (s : (Ec.world E).Fn) (B : ℝ) : Prop :=
  ∀ {R : LR KB} (x : Ec.world E R), gs.size v L s x ≤ B

/-- Section in L.sects bounded by 1 at v. -/
def LineSmall {E : Curve} (gs : GaugeSpec E) (L : Line (Ec.world E)) {r : RP}
    (v : Conjectures.Bsd.SeedC03.Abs r) (s : (Ec.world E).Fn) : Prop :=
  s ∈ L.sects ∧ LineLE gs L v s 1

/-- Admissible literal multiplier of width W and archimedean cost c. -/
structure Good {E : Curve} (gs : GaugeSpec E) (W : HMat ℕ) (m : LitMult E) (c : ℝ) : Prop where
  allowed : W.Allowed
  mem : ∀ᶠ D in divFilter, m D ∈ (Ec.dLine E D W).sects
  isOver : ∃ F : Conjectures.Bsd.SeedC03.NF, ∀ᶠ D in divFilter, gs.isOver F (m D)
  bound : ∃ n : ℕ, 0 < n ∧ ∀ᶠ D in divFilter, ∀ ⦃r : RP⦄ (v : Conjectures.Bsd.SeedC03.Abs r),
    LineLE gs (Ec.dLine E D W) v (m D) (kCost r n * archLoss r (Real.exp (c * (D : ℝ) ^ 2)))

/-- Admissible literal multiplier with some finite archimedean cost. -/
def Adm {E : Curve} (gs : GaugeSpec E) (W : HMat ℕ) (m : LitMult E) : Prop :=
  ∃ c, Good gs W m c

/-- Generic image containment over divFilter. -/
def ImgLE {E : Curve} {ι : Type} [Fintype ι]
    (A d : HMat ℕ) (m : LitMult E) (e : ι → HMat ℕ) (t : ι → LitMult E) : Prop :=
  ∀ᶠ D in divFilter, ∀ f ∈ (Ec.dLine E D (A - d)).sects,
    ∃ g : ι → (Ec.world E).Fn, (∀ i, g i ∈ (Ec.dLine E D (A - e i)).sects) ∧
      m D * f = ∑ i, t i D * g i

/-- Reduced image containment at a finite place v and depth b. -/
def ImgLEAt {E : Curve} (gs : GaugeSpec E) {ι : Type} [Fintype ι]
    {q : Nat.Primes} (v : Conjectures.Bsd.SeedC03.Abs (some q)) (b : ℝ)
    (A d : HMat ℕ) (m : LitMult E) (e : ι → HMat ℕ) (t : ι → LitMult E) : Prop :=
  ∀ᶠ D in divFilter, ∀ f, LineSmall gs (Ec.dLine E D (A - d)) v f →
    ∃ g : ι → (Ec.world E).Fn, (∀ i, LineSmall gs (Ec.dLine E D (A - e i)) v (g i)) ∧
      LineLE gs (Ec.dLine E D A) v (m D * f - ∑ i, t i D * g i) (Real.exp (-b * (D : ℝ) ^ 2))

/-- Rigidified pullback along a finite matrix substitution. -/
def pull {E : Curve} (W : HMat ℕ) (B : QMat ℕ ℕ) (m : LitMult E) : LitMult E :=
  fun D => E.widthPull kbI color color (D ^ 2 • W) B (m D)

/-- Translation by a fixed torsion point. -/
def deck {E : Curve} (gs : GaugeSpec E) (W : HMat ℕ) (t : pt KB ⟶ Ec.world E) (m : LitMult E) :
    LitMult E :=
  fun D => gs.deck (D ^ 2 • W) t (m D)

/-- Coordinate type (X or Y). -/
inductive Coord
  | X
  | Y
deriving DecidableEq, Inhabited

instance : Fintype Coord := ⟨{.X, .Y}, by rintro (_ | _) <;> simp⟩

def RationalLabel : Option KB → Prop
  | none => True
  | some a => ∃ q : ℚ, (q : KB) = a

namespace Coord

def deg : Coord → ℕ
  | X => 2
  | Y => 3

def label {E : Curve} {F : Type*} [Field F] (d : Coord) : E.Point F → Option F
  | .zero => none
  | .some x y _ => match d with
    | X => some x
    | Y => some y

def num (d : Coord) (E : Curve) (A : Type) [CommRing A] : (E.X A).Fn :=
  match d with
  | X => E.sx A
  | Y => E.sy A

def den (d : Coord) (E : Curve) (A : Type) [CommRing A] : (E.X A).Fn :=
  E.sz A ^ d.deg

def lin (d : Coord) (E : Curve) {A : Type} [CommRing A] : Option A → (E.X A).Fn
  | none => d.den E A
  | some a => d.num E A - a • d.den E A

def factor (d : Coord) (E : Curve) (gs : GaugeSpec E) (a : Option KB) : KB :=
  (gs.normScale .E : KB) ^ d.deg * gs.denom a

def un (d : Coord) (E : Curve) (gs : GaugeSpec E) (a : Option KB) : (E.X KB).Fn :=
  d.factor E gs a • d.lin E a

def form (d : Coord) (E : Curve) (gs : GaugeSpec E) (i : ℕ) (a : Option KB) : (Ec.world E).Fn :=
  (Ec.projE E i).comap (d.un E gs a)

def basic : Bool → Option KB
  | false => none
  | true => some 0

def pencil (d : Coord) (E : Curve) (gs : GaugeSpec E) (i : ℕ) (b : Bool) : (Ec.world E).Fn :=
  d.form E gs i (basic b)

def ell (d : Coord) (E : Curve) (gs : GaugeSpec E) (i : ℕ) (a : Option KB) (r : ℚ) : LitMult E :=
  bake (d.form E gs i a) r

def baseWidth (d : Coord) (i : ℕ) : HMat ℕ :=
  d.deg • (QMat.unitRow i).sq

def width (d : Coord) (i : ℕ) (r : ℚ) : HMat ℕ :=
  (d.deg * r) • (QMat.unitRow i).sq

def bracket (d : Coord) (E : Curve) (gs : GaugeSpec E) (i j q : ℕ) (r : ℚ) : LitMult E :=
  bake (Ec.brkt (d.pencil E gs i) (d.pencil E gs j ^ q)) r

def brWidth (d : Coord) (i j q : ℕ) (r : ℚ) : HMat ℕ :=
  d.width i r + d.width j (r * q)

end Coord

/-- Scaled origin section on color curve c. -/
def theta (E : Curve) (gs : GaugeSpec E) (c : Color) (A : Type) [CommRing A] :
    ((colorCurve c E).X A).Fn :=
  (gs.normScale c : A) • (colorCurve c E).sz A

/-- Unary wall section of degree n at P. -/
def wallSection (E : Curve) (gs : GaugeSpec E) (c : Color)
    (P : (colorCurve c E).Point KB) (n : ℕ) : ((colorCurve c E).X KB).Fn :=
  gs.thetaDeck c n (-((colorCurve c E).points KB P)) (theta E gs c KB ^ n)

/-- Rigidified row pullback of a degree-n section. -/
def rowPull (E : Curve) (a : Color) (v : QRow ℕ) (n : ℕ) :
    ((colorCurve a E).X KB).Fn →ₗ[KB] (Ec.world E).Fn :=
  (n • (colorCurve a E).theta KB).cpull (E.row kbI a color v) (Ec.wLine E (n • v.sq)) 0

/-- Literal wall along row v at torsion point P of depth r. -/
def wall (E : Curve) (gs : GaugeSpec E) (a : Color) (v : QRow ℕ)
    (P : (colorCurve a E).Point KB) (r : ℚ) : LitMult E :=
  fun D => rowPull E a v (k r D) (wallSection E gs a P (k r D))

end LitMult

end Conjectures.Bsd.MegaC14C15
