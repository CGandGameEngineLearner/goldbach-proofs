import Conjectures.Bsd.ClosureExportRcBalletMega.M03NsaAndScales

/-!
Faithful zero-command interfaces for `Window`, `Palette`, `Tracks`, `CellTests`,
`EC.Env`, `SPD`, `Param`, `Gear`, `Scene`, `Cell`, and `Tile`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/Assembly/{Param,Gain,Scene,Tiles,Cost}.lean,
Window/Cell/Tests.lean, SPD/*, and EC/*.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega

open Filter Real

namespace Window

/-- Prime-power index `(p, isSquare)`. -/
abbrev PPIdx := Nat.Primes × Bool

def ppow (p : PPIdx) : ℕ := if p.2 then 2 else 1

def logp (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)

def shift (p : PPIdx) : ℝ := (ppow p : ℝ) * logp p.1

def clip (C u : ℝ) : ℝ := max (-C) (min C u)

structure Color where
  sign : Nat.Primes → ℝ
  valid : ∀ p : Nat.Primes, sign p = 1 ∨ sign p = -1

def clear : Color := ⟨fun _ => 1, fun _ => Or.inl rfl⟩

def hue (χ : Color) (p : PPIdx) : ℝ := if p.2 then 1 else χ.sign p.1

def ppAngle (θ : Nat.Primes → ℝ) (p : PPIdx) : ℝ := (ppow p : ℝ) * θ p.1

def rot (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos a * v.1 - Real.sin a * v.2, Real.sin a * v.1 + Real.cos a * v.2)

def width : ℝ := 1 / 100

def mark (spin a b : Bool) : ℝ :=
  (if spin && a then -1 else 1) * (if spin && b then -1 else 1)

structure Style where
  id : ℕ

structure Palette where
  n : ℕ
  cap : ℝ
  c : ℝ → ℝ
  period : ℝ
  period_pos : 0 < period
  period_le : period ≤ width
  n_real : (n : ℝ) ≤ cap

structure Tracks (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) where
  rail : ∀ p : Nat.Primes, p ∈ S → ℝ × ℝ → ℝ
  nonneg : ∀ (p : Nat.Primes) (hp : p ∈ S) (v : ℝ × ℝ), 0 ≤ rail p hp v
  stripMass : Nat.Primes → Set ℝ → ℝ
  stripMass_nonneg : ∀ (p : Nat.Primes) (B : Set ℝ), 0 ≤ stripMass p B

structure Separated {ι : Type} (s : Finset ι) (x : ι → ℝ) : Prop where
  spaced : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|
  avoid : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j →
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
    10 < |(a : ℝ) * x i + (b : ℝ) * x j - ((a : ℝ) + b) * x k|

def off {ι : Type} (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) : ℝ :=
  ∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2

def LayoutBound (A : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color)
    (spin : Bool) (P : Palette) (X U D c ζ gap : ℝ) : Prop :=
  ∃ R : Tracks A θ,
    ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool)
      (t : ℝ) (a : Fin n → Style),
      (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ U) →
      Separated s x →
      (∀ i : Fin n, 0 < m i) →
      off s m (fun i j =>
        (R.stripMass ⟨2, Nat.prime_two⟩ (Set.Icc (x i) (x j)) +
         mark spin (σ i) (σ j) * P.cap * ζ * gap) +
        (width ^ 2 * c - X⁻¹ / 4)) ≤
      D * ∑ i ∈ s, m i ^ 2

def CellBound (A : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color)
    (spin : Bool) (P : Palette) (X U D c ζ : ℝ) : Prop :=
  ∃ (L δ : ℝ), 0 < δ ∧
    ∀ (p : Nat.Primes), p ∈ A → L < logp p →
    ∀ (k : ℕ), 0 < k →
    1 + ζ * Real.cos (2 * (k : ℝ) * θ p) ≤ δ →
    LayoutBound A θ χ spin P X U D c ζ (2 * (k : ℝ) * logp p)

def CellShort (A : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∀ᶠ X in Filter.atTop,
    ∀ (P : Palette), P.cap ≤ 4 * X ^ 4 → (P.n : ℝ) ≤ Real.exp (2 * X) →
    ∀ (ζ : ℝ), (ζ = 1 ∨ ζ = -1) →
    CellBound A θ χ false P X X (X ^ 10) 0 ζ

def CellTests (A : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (rt : ℕ) : Prop :=
  CellShort A θ clear ∧
  CellShort A θ χ ∧
  ∀ c : ℝ, c < (rt : ℝ) →
    ∃ c' : ℝ, c ≤ c' ∧ ∃ d : ℕ, 0 < d ∧
    ∀ᶠ X in Filter.atTop,
      ∀ (P : Palette), P.cap ≤ 4 * X ^ 4 → (P.n : ℝ) ≤ Real.exp (2 * X) →
      CellBound A θ clear false P X (X ^ 27) (X ^ d) c' 1 ∧
      CellBound A θ χ false P X X (X ^ 10) 0 1

end Window

namespace EC

/-- Elliptic-curve arithmetic environment mirroring `EC.Env`. -/
structure Env where
  r : ℕ
  rad : ℝ
  bad : Finset Nat.Primes
  tr : Nat.Primes → ℤ
  θ : Nat.Primes → ℝ
  tr_bound : ∀ p : Nat.Primes, p ∉ bad → |(tr p : ℝ)| ≤ 2 * Real.sqrt (p.val : ℝ)
  hasse_cos : ∀ p : Nat.Primes, p ∉ bad → Real.cos (θ p) = (tr p : ℝ) / (2 * Real.sqrt (p.val : ℝ))
  rad_sign : rad = 1 ∨ rad = -1

def Env.Untwisted (E : Env) : Prop := E.rad = 1

def Env.flip (E : Env) : Window.Color :=
  ⟨fun _ => E.rad, fun _ => E.rad_sign⟩

end EC

namespace SPD

/-- Hyperbolic coordinates `(logH, logV, theta)` for `SPD.hv`. -/
structure Point where
  logH : ℝ
  logV : ℝ
  theta : ℝ

def dsq (p q : Point) : ℝ :=
  (p.logH - q.logH) ^ 2 + (p.logV - q.logV) ^ 2 +
  Real.exp (p.logV - q.logH) * (p.theta - q.theta) ^ 2

end SPD

namespace Assembly

/-- Tangent coordinate parameters mirroring `Assembly.Param`. -/
structure Param where
  h : ℝ
  v : ℝ
  θ : ℝ
  c : ℝ

namespace Param

def x (r m v : ℝ) : Param := ⟨r / m, v, 0, 0⟩
def y (v : ℝ) : Param := ⟨0, v, 0, 0⟩
def shear (p : Param) (k : ℝ) : Param := ⟨p.h, p.v, p.θ + k, p.c⟩

def dsq (r : ℝ) (p q : Param) : ℝ :=
  r * ((p.h - q.h) ^ 2 + (p.v - q.v) ^ 2) +
  Real.exp (p.v - p.h) * (p.θ - q.θ) ^ 2

def gain (r m v k : ℝ) : ℝ :=
  let t := (x r m 0).shear k
  m / 2 * (dsq r t (y v) - dsq r t (x r m v) - dsq r (x r m v) (y v))

def ρ (r : ℝ) (p q : Param) : ℝ := Real.sqrt (dsq r p q)

def L (r : ℝ) (p : Param) : ℝ := r * (p.h ^ 2 + p.v ^ 2 + p.θ ^ 2)

end Param

/-- Chamber-closure gear parameters mirroring `Assembly.Gear`. -/
structure Gear (r : ℝ) where
  m : ℝ
  hm : 1 ≤ m
  v : ℝ
  g : ℝ
  hg : 0 < g
  bracket : ∀ᶠ k in nhds (0 : ℝ), g * k ^ 2 ≤ Param.gain r m v k

def Gear.charge {r : ℝ} (G : Gear r) : ℝ :=
  G.m * r * (Real.exp (2 / G.m) - 1)

def jitter (X : ℝ) : ℝ := 1 / Real.exp (100 * X)
def bank (X : ℝ) : ℝ := 100000 * X ^ 4

/-- Ambient analytic window scene mirroring `Assembly.Scene`. -/
structure Scene where
  X : ℝ
  big : 1 ≤ X
  P : Window.Palette
  count : (P.n : ℝ) ≤ Real.exp (2 * X)
  period_ok : 1 ≤ P.period * Real.exp (12 * X)

/-- Frequency cell mirroring `Assembly.Cell`. -/
structure Cell where
  x : ℝ
  a : ℝ × ℝ
  m : ℝ
  pos : 0 < m
  σ : ℝ
  sign : σ = 1 ∨ σ = -1

def Cell.box (C : Cell) (t : ℝ) : Set ℝ :=
  Set.Ioc (C.x + t) (C.x + t + Window.width)

end Assembly

end Conjectures.Bsd.RcBalletMega
