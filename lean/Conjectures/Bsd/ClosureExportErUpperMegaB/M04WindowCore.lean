import Conjectures.Bsd.ClosureExportErUpperMegaB.M01RootsAndBridge

/-!
Pure no-sugar RankCircuits.Window definitions and 40-file pillar classes:
Kernel, Thin, Echo.Angle, Heat.{Clip,Gauss,Pair,Cov,Mixed,Transfer},
Cell.{Palette,Tests}, Rail.Basic, Lap.{Exponential,End}, and End.Large.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB.Window

open Filter MeasureTheory Real ProbabilityTheory
open scoped Topology

def width : ℝ := 1 / 10

def tent (x : ℝ) : ℝ := max (width - |x|) 0

abbrev PPIdx := Nat.Primes × Bool

def ppow (q : PPIdx) : ℕ := if q.2 then 2 else 1

def logp (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)

def shift (q : PPIdx) : ℝ := (ppow q : ℝ) * logp q.1

def weight (q : PPIdx) : ℝ := logp q.1 * Real.exp (-shift q / 2)

open Classical in
def kernel (S : Set Nat.Primes) (f : PPIdx → ℝ) (d : ℝ) : ℝ :=
  ∑' q : PPIdx,
    if q.1 ∈ S ∧ |d - shift q| ≤ 1 then weight q * tent (d - shift q) * f q else 0

open Classical in
def patchMass (S : Set Nat.Primes) (d : ℝ) : ℝ :=
  ∑' q : PPIdx, if q.1 ∈ S ∧ |d - shift q| ≤ 1 then weight q else 0

def tentMoment : ℝ :=
  (∫ x in Set.Ioc 0 width, Real.exp (x / 2)) *
    (∫ x in Set.Ioc 0 width, Real.exp (-x / 2))

def Z (S : Set Nat.Primes) (d : ℝ) : ℝ :=
  kernel S (fun _ => 1) d - tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2))

def ppAngle (θ : Nat.Primes → ℝ) (q : PPIdx) : ℝ := (ppow q : ℝ) * θ q.1

def K (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : ℝ → ℝ :=
  kernel S (fun q => 2 * Real.cos (ppAngle θ q))

def polyBound (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x) ^ n

def lap (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-σ * x) * f x

structure KernelFacts (S : Set Nat.Primes) : Prop where
  patch_mass : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, patchMass S d ≤ C * Real.exp (d / 2)
  poly_Z : polyBound (Z S)
  lap_Z : ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), |lap (Z S) σ| ≤ C

structure RadialScores (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ) : Prop where
  poly_K : polyBound (K S θ)
  lap_K : ∀ c : ℝ, c < (r : ℝ) →
    ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ * lap (K S θ) σ ≤ -(width ^ 2) * c

def Spaced {ι : Type*} (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|

structure Separated {ι : Type*} (s : Finset ι) (x : ι → ℝ) : Prop where
  spaced : Spaced s x
  avoid : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j →
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
      10 < |(a : ℝ) * x i + (b : ℝ) * x j - ((a : ℝ) + (b : ℝ)) * x k|

def off {ι : Type*} (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) : ℝ :=
  ∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2

structure TraceAngle (p : Nat.Primes) (θ : ℝ) : Prop where
  large : 4 < p.val
  mem : θ ∈ Set.Icc 0 Real.pi
  integral : ∃ a : ℤ, 2 * Real.sqrt (p.val : ℝ) * Real.cos θ = (a : ℝ)

def clip (a x : ℝ) : ℝ := (|a + x| - |a - x|) / 2

abbrev gauss : Measure ℝ := gaussianReal 0 2

def pairAt (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, Real.cos θ * z.1 + Real.sin θ * z.2)

def pair (θ : ℝ) : Measure (ℝ × ℝ) := (gauss.prod gauss).map (pairAt θ)

def clipCov (θ a b : ℝ) : ℝ :=
  ∫ z, clip a z.1 * clip b z.2 ∂(pair θ)

def mixed (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d a b : ℝ) : ℝ :=
  kernel S (fun q => clipCov (ppAngle θ q) a b) d

def MixedBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d B : ℝ) : Prop :=
  |K S θ d| ≤ B ∧ ∀ a b : ℝ, |mixed S θ d a b| ≤ B

def MixedPoly (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ d : ℝ, 0 ≤ d → MixedBound S θ d (C * (1 + d) ^ n)

def radius (X x : ℝ) : ℝ := 3 * X ^ 4 + X ^ 3 * clip X x

def HeatAvg (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (X : ℝ) (J : ℝ → ℝ) : Prop :=
  Continuous J ∧
  ∀ (d c B : ℝ),
    (∀ a : ℝ, 2 * X ^ 4 ≤ a → ∀ z : ℝ, 1 ≤ z →
      |(∫ x, mixed S θ d a (z * radius X x) ∂gauss) - c| ≤ B) →
    |J d - c| ≤ B

def SepBound (U D : ℝ) (F : Bool → Bool → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ t, x i ∈ Set.Icc 0 U) → Separated t x → (∀ i, 0 < m i) →
      off t m (fun i j => F (σ i) (σ j) |x i - x j|) ≤ D * ∑ i ∈ t, m i ^ 2

def profiles (f g : ℝ → ℝ) (a b : Bool) : ℝ → ℝ :=
  if a = b then f else g

def profile (S : Set Nat.Primes) (X z c : ℝ) (J : ℝ → ℝ) (i d : ℝ) : ℝ :=
  (z * Z S d + (c - X⁻¹)) + i * J d

def testProf (S : Set Nat.Primes) (X z : ℝ) (J : ℝ → ℝ) : Bool → Bool → ℝ → ℝ :=
  profiles (profile S X z 0 J 1) (profile S X z 0 J (-1))

def rankProf (S : Set Nat.Primes) (X z r : ℝ) (J : ℝ → ℝ) : Bool → Bool → ℝ → ℝ :=
  let f := profile S X z (width ^ 2 * r) J 1
  profiles f f

def LargeBounds (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < (r : ℝ) → ∃ c' : ℝ, c ≤ c' ∧ ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∃ (z : ℝ) (J : ℝ → ℝ),
      HeatAvg S θ X J ∧ |z| ≤ X ^ 11 ∧
      SepBound (X ^ (k + 3)) (X ^ 10) (testProf S X z J) ∧
      SepBound (X ^ (k + 3)) (X ^ k) (rankProf S X z c' J)

abbrev Style := ℝ × ℝ

structure Palette where
  n : ℕ
  np : 0 < n
  c : ℝ → ℝ
  meas : Measurable c
  cap : ℝ
  mem : ∀ x : ℝ, c x ∈ Set.Ioc 0 cap
  base : Measure ℝ
  prob : IsProbabilityMeasure base

namespace Palette

def period (P : Palette) : ℝ := width / (P.n : ℝ)

def wrap (P : Palette) : ℝ → ℝ :=
  toIocMod (div_pos (by norm_num [width] : (0 : ℝ) < width) (Nat.cast_pos.mpr P.np)) 0

def unif (P : Palette) : Measure ℝ :=
  (ENNReal.ofReal P.period)⁻¹ • volume.restrict (Set.Ioc 0 P.period)

def atStyle (P : Palette) (t : ℝ) (a : Style) : Style := (P.wrap (t + a.1), a.2)

def z (P : Palette) (x : ℝ) : ℝ := Real.exp (P.wrap x / 2)

def C (P : Palette) (a : Style) : ℝ := P.z a.1 * P.c a.2

def norm (P : Palette) : ℝ := ∫ x, Real.exp (-P.wrap x) ∂P.unif

def f (P : Palette) (x : ℝ) : ℝ := Real.exp (-P.wrap x) / P.norm

end Palette

abbrev RailPoint := ℝ × ℝ × ℝ

def rot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * v.1 + Real.sin θ * v.2, -Real.sin θ * v.1 + Real.cos θ * v.2)

def railShift (d θ : ℝ) (z : RailPoint) : RailPoint :=
  (z.1 + d, rot θ z.2)

structure Rail (d θ : ℝ) where
  μ : Measure RailPoint
  marginal : MeasurePreserving (fun z => (z.1, z.2.1)) μ (volume.prod gauss)
  invariant : MeasurePreserving (railShift d θ) μ μ

abbrev Color := Nat.Primes → Bool

def clear : Color := fun _ => false

def colored (θ : Nat.Primes → ℝ) (χ : Color) (p : Nat.Primes) : ℝ :=
  if χ p then θ p + Real.pi else θ p

def hue (χ : Color) (q : PPIdx) : ℝ :=
  (if χ q.1 then (-1 : ℝ) else 1) ^ ppow q

structure Tracks (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) where
  rail : ∀ p ∈ S, Rail (logp p) (θ p)

open Classical in
def Tracks.strip {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ) (p : Nat.Primes) (s : Set ℝ) : Measure RailPoint :=
  if h : p ∈ S then (R.rail p h).μ.restrict (Prod.fst ⁻¹' s) else 0

def band : Set ℝ := Set.Ioc 0 width

def stripe (x y : ℝ) (q : PPIdx) (t : ℝ) : Set ℝ :=
  Set.Ioc (t + max x (y - shift q)) (t + min x (y - shift q) + width)

def bank (X : ℝ) : ℝ := 10 ^ 5 * X ^ 4

def jitter (X : ℝ) : ℝ := (2 * (⌈Real.exp (100 * X)⌉₊ : ℝ))⁻¹

def jitWeight (X : ℝ) : ℝ := jitter X ^ 2 / 3

abbrev Two := Style × Style

namespace Palette

variable (P : Palette) (X : ℝ)

def b (a : Style) : ℝ := bank X * P.z a.1

def fb (a : Style) : ℝ := P.f a.1 * P.b X a

def ff (a : Two) : ℝ := P.f a.1.1 * P.f a.2.1

def payoff (h : ℝ) (a : Two) (u v : ℝ) : ℝ :=
  P.ff a * (P.b X a.1 * P.b X a.2 +
    h * (clip (P.C a.1) u * clip (P.C a.2) v) +
    jitWeight X * (clip (P.C a.1 / jitter X) u * clip (P.C a.2 / jitter X) v))

def moment (a : Style) (g : ℝ → ℝ) : ℝ :=
  ∫ z in band, P.fb X (P.atStyle z a) * g z

def charge (d : ℝ) (a : Two) : ℝ :=
  Real.exp (d / 2) *
    (P.moment X a.1 (fun z => Real.exp (-z / 2)) *
      P.moment X a.2 (fun z => Real.exp (z / 2))) +
  Real.exp (-d / 2) *
    (P.moment X a.1 (fun z => Real.exp (z / 2)) *
      P.moment X a.2 (fun z => Real.exp (-z / 2)))

def reward {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ) (χ : Color) (q : PPIdx) (x y i t : ℝ) (a : Two) : ℝ :=
  ∫ z, P.payoff X (i * hue χ q)
    (P.atStyle (z.1 - (t + x)) a.1, P.atStyle (z.1 + shift q - (t + y)) a.2)
    z.2.1 (rot (ppAngle θ q) z.2).1
    ∂(R.strip q.1 (stripe x y q t))

open Classical in
def cellScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ) (χ : Color) (x y i t : ℝ) (a : Two) : ℝ :=
  (∑' q : PPIdx,
    if q.1 ∈ S ∧ |y - x - shift q| ≤ 1 then weight q * P.reward X R χ q x y i t a else 0) -
    P.charge X (y - x) a

def echoScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ) (χ : Color) (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  P.cellScore X R χ x y i t a + Real.exp (-g / 2) * (
    P.cellScore X R χ (x - g) y (ζ * i) t a +
    P.cellScore X R χ (y - g) x (ζ * i) t a.swap)

def sortedScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ) (χ : Color) (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  if x < y then P.echoScore X R χ ζ g x y i t a
  else P.echoScore X R χ ζ g y x i t a.swap

end Palette

def mark (spin a b : Bool) : ℝ :=
  if spin = true ∧ a ≠ b then -1 else 1

def LayoutBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (χ : Color) (spin : Bool) (P : Palette) (X U D c ζ g : ℝ) : Prop :=
  ∃ R : Tracks S θ,
    ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
      (∀ i ∈ s, x i ∈ Set.Icc 0 U) → Separated s x → (∀ i, 0 < m i) →
        ∀ (t : ℝ) (a : Fin n → Style),
          off s m (fun i j =>
            P.sortedScore X R χ ζ g (x i) (x j) (mark spin (σ i) (σ j)) t (a i, a j) +
            (width ^ 2 * c - X⁻¹ / 4)) ≤
            D * ∑ i ∈ s, m i ^ 2

def CellBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (χ : Color) (spin : Bool) (P : Palette) (X U D c ζ : ℝ) : Prop :=
  ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |Real.cos (2 * k * θ p) - (-ζ)| < δ →
      LayoutBound S θ χ spin P X U D c ζ (2 * k * logp p)

def CellShort (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4 * X ^ 4 → (P.n : ℝ) ≤ Real.exp (2 * X) →
    ∀ ζ : ℝ, ζ = 1 ∨ ζ = -1 → CellBound S θ χ true P X X (X ^ 10) 0 ζ

def CellLong (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < (r : ℝ) → ∃ c' : ℝ, c ≤ c' ∧ ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4 * X ^ 4 →
      (∀ a : ℝ, 2 * X ^ 4 ≤ P.c a) → P.n = 1 →
        CellBound S θ χ true P X (X ^ (k + 3)) (X ^ 10) 0 1 ∧
        CellBound S θ χ false P X (X ^ (k + 3)) (X ^ k) c' 1

structure CellTests (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (χ : Color) (r : ℕ) : Prop where
  raw : CellShort S θ clear
  twist : CellShort S θ χ
  long : CellLong S θ χ r

class MixedPolyTheory : Prop where
  mixed_poly : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color),
    Sᶜ.Finite → (∀ p ∈ S, TraceAngle p (θ p)) → KernelFacts S →
    CellShort S θ χ → MixedPoly S (colored θ χ)

class RadialOfLargeTheory : Prop where
  radial_of_large : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ),
    KernelFacts S → MixedPoly S θ → LargeBounds S θ r → RadialScores S θ r

class RadialOfCellTestsTheory : Prop where
  radial : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℕ),
    CellTests S θ χ r → Sᶜ.Finite → (∀ p ∈ S, TraceAngle p (θ p)) →
    KernelFacts S → RadialScores S (colored θ χ) r

end Conjectures.Bsd.ErUpperMegaB.Window
