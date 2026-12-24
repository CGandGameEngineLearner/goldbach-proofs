import Conjectures.Bsd.ClosureExportRcBalletMega.M07BalletCore
import Conjectures.Bsd.ClosureExportRcBalletMega.M08BalletRunSession

/-!
Faithful zero-command interfaces for `RankCircuits.Assembly` layout, cost,
picture, scenario, accounting, and delivery layers.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/Assembly/{Recipe,Layout,Cost,Picture,Account,Deliver,Price,Register,Sheet,Exhaust,Exchange,ExchangeCost,ExchangeGate,Receipt,Retain,Mixing,Pooling,Lift,Mesh,Margin,Reserve,Vault,VolMap}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega.Assembly

open Filter Real MeasureTheory
open Ballet Window

namespace StripProfile

def f (q : Strip) (x : ℝ) : ℝ := q.m * Real.exp (q.x - x)
def clipAt (q : Strip) (x : ℝ) : ℝ := q.C * Real.exp ((x - q.x) / 2)
def bankAt (q : Strip) (x : ℝ) : ℝ := q.b * Real.exp ((x - q.x) / 2)
def mass (q : Strip) : ℝ := ∫ x in q.band, f q x
def moment (q : Strip) (a : ℝ) : ℝ := ∫ x in q.band, f q x * bankAt q x * Real.exp (a * x)

def meet (q q' : Strip) (p : PPIdx) : Set ℝ :=
  {x : ℝ | x ∈ q.band ∧ x + shift p ∈ q'.band}

def pay (q q' : Strip) (d : Recipe) (h x y u v : ℝ) : ℝ :=
  f q x * f q' y *
    (bankAt q x * bankAt q' y +
      h * (clip (clipAt q x) u * clip (clipAt q' y) v) +
      d.η ^ 2 / 3 * (clip (clipAt q x / d.η) u * clip (clipAt q' y / d.η) v))

def reward (q q' : Strip) (d : Recipe) {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ) (χ : Color) (p : PPIdx) : ℝ :=
  (ppow p : ℝ) * R.stripMass p.1 (meet q q' p) *
    pay q q' d (q.σ * q'.σ * hue χ p) q.x q'.x 0 0

end StripProfile

/-- Return prime and phase gap mirroring `Assembly.Return`. -/
structure Return where
  p : Nat.Primes
  k : ℕ
  ζ : ℝ
  hk : 0 < k
  sign : ζ = 1 ∨ ζ = -1

namespace Return

def gap (e : Return) : ℝ := 2 * (e.k : ℝ) * logp e.p

def error (e : Return) (d : Recipe) (θ : Nat.Primes → ℝ) : ℝ :=
  Real.sqrt (1 + e.ζ * Real.cos (2 * (e.k : ℝ) * θ e.p)) + (1 - e.ζ) / 2 * d.η

structure Pair (e : Return) (q q' : Strip) : Prop where
  x : q'.x = q.x - e.gap
  ℓ : q'.ℓ = q.ℓ
  m : q'.m = q.m * Real.exp (-e.gap / 2)
  C : q'.C = q.C
  b : q'.b = q.b
  σ : q'.σ = e.ζ * q.σ

def Accurate (e : Return) (d : Recipe) (θ : Nat.Primes → ℝ) (X U : ℝ) : Prop :=
  Real.exp (-e.gap) ≤ 2 / Real.exp (U / 2 + 12 * X) ∧
  e.error d θ ≤ 2 / Real.exp (U / 2 + 12 * X)

end Return

/-- Crossing edge mirroring `Assembly.Step`. -/
structure Step (I : Type) where
  q : PPIdx
  low : I
  high : I

/-- Full layout data mirroring `Assembly.Layout`. -/
structure Layout (I E : Type) where
  d : Recipe
  ret : Return
  slot : I × Bool → Strip
  step : E → Step (I × Bool)

namespace Layout

structure Legal {I E : Type} (L : Layout I E) (S : Set Nat.Primes) : Prop where
  prime : L.ret.p ∈ S
  pairs : ∀ i : I, L.ret.Pair (L.slot (i, false)) (L.slot (i, true))
  rank : L.d.rank = true → L.ret.ζ = 1 ∧ ∀ j : I × Bool, (L.slot j).σ = 1
  separate : ∀ (j j' : I × Bool) (x : ℝ), x ∈ (L.slot j).band → x ∈ (L.slot j').band → j = j'
  span : ∀ i j : I, (L.slot (i, false)).x + (L.slot (i, false)).ℓ <
    (L.slot (j, false)).x + logp L.ret.p
  edges : ∀ a : E, (L.step a).q.1 ∈ S ∧ (L.step a).q.1 ≠ L.ret.p
  injective : Function.Injective L.step
  route : ∀ a b : E, (L.step a).q.1 = (L.step b).q.1 →
    (L.step a).low ≠ (L.step b).high ∧
    ((L.step a).low = (L.step b).low ∨ (L.step a).high = (L.step b).high →
      (L.step a).q = (L.step b).q)

def reward {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (R : Tracks S θ) (χ : Color) : ℝ :=
  ∑ a : E, StripProfile.reward (L.slot (L.step a).low) (L.slot (L.step a).high) L.d R χ (L.step a).q

def moment {I E : Type} [Fintype I] (L : Layout I E) (a : ℝ) : ℝ :=
  ∑ j : I × Bool, StripProfile.moment (L.slot j) a

def cover {I E : Type} [Fintype I] (L : Layout I E) : ℝ :=
  L.moment (-1 / 2) * L.moment (1 / 2)

def mass {I E : Type} [Fintype I] (L : Layout I E) : ℝ :=
  ∑ j : I × Bool, StripProfile.mass (L.slot j)

def cost {I E : Type} [Fintype I] (L : Layout I E) : ℝ :=
  ∑ j : I × Bool, (L.slot j).cost L.d

def blemish {I E : Type} [Fintype I] (L : Layout I E) : ℝ :=
  ∑ j : I × Bool, (L.slot j).blemish

def error {I E : Type} [Fintype I] (L : Layout I E) (θ : Nat.Primes → ℝ) : ℝ :=
  L.ret.error L.d θ * L.cover

def debit {I E : Type} [Fintype I] (L : Layout I E) {r : ℝ} (G : Gear r) : ℝ :=
  if L.d.rank then (2 - 2 / (L.d.N : ℝ)) * G.g * L.mass else 0

def Bound {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ) : Prop :=
  L.reward R χ - L.cover ≤
    G.charge * (1 + 30 / (L.d.N : ℝ)) - L.debit G +
    K * (L.cost + L.error θ)

end Layout

def Budget {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
    L.Legal S → (L.d.rank = true → χ = clear) → L.Bound G R χ K

def Budgets (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℝ) : Prop :=
  ∀ G : Gear r, ∃ (R : Tracks S θ) (K : ℝ),
    1 ≤ K ∧ Budget G R clear K ∧ Budget G R χ K

def SceneTarget (S : Scene) (d : Recipe) : ℝ :=
  if d.rank then 20 else Real.exp (100 * S.X)

structure SceneRegime (S : Scene) (d : Recipe) : Prop where
  hj : d.η = jitter S.X
  rounds : (d.N : ℝ) ≤ S.X ^ 13
  rank : d.rank = true → S.X ^ 12 ≤ (d.N : ℝ) ∧ ∀ a : ℝ, 2 * S.X ^ 4 ≤ S.P.c a

/-- Accounting scenario mirroring `Assembly.Scenario` in `Account.lean`. -/
structure Scenario {r : ℝ} (G : Gear r) (K : ℝ) (S : Scene) (d : Recipe) (U D c : ℝ) : Prop where
  regime : SceneRegime S d
  length : U ≤ S.X ^ 27
  diagonal : (d.N : ℝ) * S.X ^ 10 ≤ D
  target_nonneg : 0 ≤ c
  rank : d.rank = true → G.charge - 4 * G.g ≤ -2 * c
  test : d.rank = false → c = 0
  large : (10 : ℝ) ^ 20 * (K + G.charge + G.g) ≤ S.X

/-- Picture configuration mirroring `Assembly.Picture` in `Picture.lean`. -/
structure Picture (I : Type) (A : Set Nat.Primes) where
  S : Scene
  t : ℝ
  d : Recipe
  e : Return
  U : ℝ
  C : I → Cell
  jitter_ok : d.η = jitter S.X
  inside : ∀ i : I, 0 ≤ (C i).x ∧ (C i).x ≤ U
  apart : ∀ i j : I, i ≠ j → 100 < |(C i).x - (C j).x|
  avoid : ∀ i j k : I, i ≠ j → ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
    10 < |(a : ℝ) * (C i).x + (b : ℝ) * (C j).x - ((a : ℝ) + b) * (C k).x|
  rank : d.rank = true → e.ζ = 1 ∧ ∀ i : I, (C i).σ = 1
  span : 100 * (U + 1) < logp e.p
  prime : e.p ∈ A

namespace Picture

def M {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A) : ℝ :=
  ∑ i : I, (P.C i).m

def Q {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A) : ℝ :=
  ∑ i : I, ((P.C i).m) ^ 2

def reserve {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A) : ℝ :=
  (P.d.N : ℝ) * P.S.X ^ 9 * P.Q + P.M ^ 2 / P.S.X ^ 4

def offDiagScore {I : Type} [Fintype I] [DecidableEq I] {A : Set Nat.Primes} (P : Picture I A)
    {θ : Nat.Primes → ℝ} (R : Tracks A θ) (χ : Color) (D c : ℝ) : Prop :=
  (∑ i : I, ∑ j : I,
    if i = j then 0
    else R.stripMass ⟨2, Nat.prime_two⟩ (Set.Icc (P.C i).x (P.C j).x) +
      (P.C i).m * (P.C j).m * (width ^ 2 * c - P.S.X⁻¹ / 4)) ≤ D * P.Q

end Picture

end Conjectures.Bsd.RcBalletMega.Assembly
