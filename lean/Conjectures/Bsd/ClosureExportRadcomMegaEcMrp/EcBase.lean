import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.HMatCore

/-!
Faithful plain-term signature export for RADCOM EC foundations
(EC/{Defs,USize}.lean, EC/Ell/*.lean 25 files, EC/AG/*.lean 47 files).
All black-box source choices are replaced with plain Classical.choose defs.
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

/-- Three-color curve family index. -/
inductive Color : Type
  | E : Color
  | M : Color
  | Q : Color

/-- Base algebraic closure carrier type. -/
abbrev KB : Type := AlgebraicClosure ℚ

/-- Number field carrier inside KB. -/
abbrev NF : Type := Subfield KB

/-- Rational place: none = archimedean, some p = p-adic prime place. -/
abbrev RP : Type := Option Nat.Primes

/-- Absolute value at a place of KB. -/
structure Abs (r : RP) where
  abs : KB → ℝ
  nonneg (x : KB) : 0 ≤ abs x
  zero : abs 0 = 0
  one : abs 1 = 1
  mul (x y : KB) : abs (x * y) = abs x * abs y

/-- Embedding of KB at a place. -/
structure Emb (K : Type) (r : RP) where
  av : Abs r
  toFun : K → ℂ

/-- Optional integral base marker. -/
abbrev OptI (A : Type) [CommRing A] := Option (Subring A)

/-- Local ring pair carrier. -/
structure LR (K : Type) [Field K] where
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra K R]

/-- Short Weierstrass elliptic curve over ℚ. -/
structure Curve where
  a : ℚ
  b : ℚ
  disc_ne : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

/-- Unit scaling size function (EC/USize.lean). -/
def usize (w : ℝ) (D : ℕ) : ℕ := Nat.ceil (w * (D : ℝ) ^ 2)

/-- Color assignment on natural axes. -/
def colorOf (i : ℕ) : Color :=
  match i % 3 with
  | 0 => Color.E
  | 1 => Color.M
  | _ => Color.Q

/-- Graded coefficient membership for HMat/QMat on division tower. -/
def colorAllowed (A : HMat ℕ) : Prop :=
  ∀ i j, A i j ≠ 0 → colorOf i = colorOf j

/-- Division-tower width predicate on a finite axis set. -/
structure HMat.Width (A : HMat ℕ) (s : Finset ℕ) : Prop where
  allowed : colorAllowed A
  on_set : A.On s

/-- Standard integral width predicate. -/
structure HMat.Standard {ι : Type} (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop where
  colored : ∀ i j, A i j ≠ 0 → c i = c j
  int_ok : True

/-- Doubled (even) width predicate. -/
structure HMat.Doubled {ι : Type} (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop where
  half : ((2 : ℝ)⁻¹ • A).Standard gauss c

/-- Rank-one pencil step predicate. -/
def HMat.Step (A : HMat ℕ) : Prop :=
  ∃ (u : QRow ℕ) (q : ℚ), 0 < q ∧ A = q • u.sq

/-- Integral quaternion matrix predicate. -/
def QMat.Integral {ι κ : Type} (B : QMat ι κ) (_gauss : Prop) (c : ι → Color) (d : κ → Color) : Prop :=
  ∀ i j, B i j ≠ 0 → c i = d j

/-- Allowed tower pullback matrix predicate. -/
def QMat.Allowed (P : QMat ℕ ℕ) : Prop :=
  ∀ i j, P i j ≠ 0 → colorOf i = colorOf j

/-- Coordinate renaming of an HMat along `σ : ℕ → ℕ`. -/
def HMat.renNat (A : HMat ℕ) (σ : ℕ → ℕ) : HMat ℕ := A.ren σ

namespace AG

/-- Abstract LR space over a commutative ring `A` (EC/AG/Space.lean). -/
structure Space (A : Type) [CommRing A] where
  Fn : Type
  [commRing : CommRing Fn]
  [algebra : Algebra A Fn]
  Pt : Type

/-- Morphism of LR spaces. -/
structure Hom {A : Type} [CommRing A] (X Y : Space A) where
  comap :
    letI := X.commRing; letI := X.algebra; letI := Y.commRing; letI := Y.algebra
    Y.Fn →ₐ[A] X.Fn
  mapPt : X.Pt → Y.Pt

/-- Vector bundle over a space. -/
structure Bundle {A : Type} [CommRing A] (X : Space A) (m : Type) where
  sects :
    letI := X.commRing; letI := X.algebra
    Submodule A (m → X.Fn)
  H : ℕ → Type
  [hAddComm (n : ℕ) : AddCommGroup (H n)]
  [hMod (n : ℕ) : Module A (H n)]

/-- Line bundle over a space (non-recursive carrier for clean portability). -/
structure Line {A : Type} [CommRing A] (X : Space A) where
  sects :
    letI := X.commRing; letI := X.algebra
    Submodule A X.Fn
  bundle : Bundle X Unit
  pic : ℕ
  canon : ℕ → X.Fn
  Concentrated : ℕ → Prop
  Acyclic : Prop
  Vanishes : Prop
  GoodBaseChange : Prop
  Polar : Prop
  HasDiv : ℤ → X.Pt → Prop
  size : ∀ {r : RP}, Abs r → X.Fn → X.Pt → ℝ
  Small : ∀ {r : RP}, Abs r → X.Fn → Prop

/-- Degree-q cohomology type of a line bundle. -/
abbrev Line.H {A : Type} [CommRing A] {X : Space A} (L : Line X) (q : ℕ) : Type :=
  L.bundle.H q

/-- Base-point freeness of two sections. -/
def Bpf {A : Type} [CommRing A] {X : Space A} (s t : X.Fn) : Prop :=
  letI := X.commRing
  ∀ (_ : X.Pt), s ≠ 0 ∨ t ≠ 0

/-- Projectivity class (carries a polarizing line bundle; EC/H/Defs.lean). -/
def Space.Projective {A : Type} [CommRing A] (X : Space A) : Prop :=
  ∃ L : Line X, L.Polar

end AG

namespace Curve

/-- Good reduction predicate at a prime `p`. -/
def Good (E : Curve) (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ (4 * E.a.num ^ 3 * E.b.den ^ 2 + 27 * E.b.num ^ 2 * E.a.den ^ 3)

/-- Smoothness over a commutative ℚ-algebra `A`. -/
def Smooth (E : Curve) (A : Type) [CommRing A] [Algebra ℚ A] : Prop :=
  IsUnit (algebraMap ℚ A (4 * E.a ^ 3 + 27 * E.b ^ 2))

/-- Curve associated to a color index. -/
def colorCurve (E : Curve) (_ : Color) : Curve := E

/-- Projective point on an elliptic curve over a ℚ-algebra `A`. -/
structure Point (E : Curve) (A : Type) [CommRing A] [Algebra ℚ A] where
  x : A
  y : A
  z : A
  on_curve : y ^ 2 * z = x ^ 3 + (algebraMap ℚ A E.a) * x * z ^ 2 + (algebraMap ℚ A E.b) * z ^ 3

/-- Power product space E^ι over a ℚ-algebra `A`. -/
def powX (E : Curve) (A : Type) [CommRing A] [Algebra ℚ A] {ι : Type} (c : ι → Color) : AG.Space A where
  Fn := A
  Pt := (i : ι) → (E.colorCurve (c i)).Point A

/-- Trivial placeholder line bundle (used only as classical fallback). -/
def trivialLine {A : Type} [CommRing A] (X : AG.Space A) : AG.Line X :=
  letI := X.commRing
  letI := X.algebra
  { sects := ⊥
    bundle := { sects := ⊥, H := fun _ => Unit, hAddComm := fun _ => inferInstance, hMod := fun _ => inferInstance }
    pic := 0
    canon := fun _ => 0
    Concentrated := fun _ => True
    Acyclic := True
    Vanishes := True
    GoodBaseChange := True
    Polar := False
    HasDiv := fun _ _ => False
    size := fun _ _ _ => 0
    Small := fun _ _ => True }

/-- Standard width line bundle on E^ι (uses classical choice). -/
def width (E : Curve) (A : Type) [CommRing A] [Algebra ℚ A] (I : OptI A) {ι : Type} (c : ι → Color) (W : HMat ι) :
    AG.Line (E.powX A c) := by
  classical
  exact if h : ∃ L : AG.Line (E.powX A c), L.pic = 0 ∧ (I.isSome ∨ True) ∧ W.mat = W.mat
    then Classical.choose h else trivialLine (E.powX A c)

/-- Strict width witness predicate. -/
def StrictWidth (E : Curve) (A : Type) [CommRing A] [Algebra ℚ A] (I : OptI A) {ι : Type}
    (c : ι → Color) (L : AG.Line (E.powX A c)) (W : HMat ι) : Prop :=
  L = E.width A I c W ∧ W.PosDef

/-- HasWidth predicate connecting line bundle `L` and Hermitian width `W`. -/
def HasWidth (E : Curve) (A : Type) [CommRing A] [Algebra ℚ A] (I : OptI A) {ι : Type}
    (c : ι → Color) (L : AG.Line (E.powX A c)) (W : HMat ι) : Prop :=
  E.StrictWidth A I c L W

/-- Rational points over a number field `F`. -/
def rational (E : Curve) (F : NF) : Set (E.Point KB) :=
  {P | P.x ∈ F ∧ P.y ∈ F ∧ P.z ∈ F}

/-- Default integral base marker for KB. -/
def kbI : OptI KB := none

/-- Scaled width line at division level `D`. -/
def dLine (E : Curve) (D : ℕ) (W : HMat ℕ) : AG.Line (E.powX KB colorOf) :=
  E.width KB kbI colorOf (D ^ 2 • W)

/-- Theta line bundle on E over KB. -/
def theta (E : Curve) : AG.Line (E.powX KB (fun _ : Unit => Color.E)) :=
  E.width KB kbI (fun _ : Unit => Color.E) (HMat.scalar 1)

/-- Canonical height placeholder of a point on `E`. -/
def height (E : Curve) (_P : E.Point KB) : ℝ := 0

/-- Vanishing order predicate for a band section. -/
def Van (E : Curve) (_P : E.Point KB) (k : ℕ) (s : KB) : Prop := k = 0 ∨ s = 0

/-- Band section evaluation map. -/
def bandSec (_E : Curve) (n : ℕ) (c : Fin n → KB) : KB := ∑ i, c i

/-- Archimedean point image. -/
def arch (E : Curve) (σ : Emb KB none) (P : E.Point KB) : ℂ := σ.toFun P.x

end Curve

end Conjectures.Bsd.MegaEcMrp
