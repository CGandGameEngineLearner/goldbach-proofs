import Conjectures.Bsd.ClosureDotPort02.AssemblyRecipe
import Conjectures.Bsd.ClosureDotPort02.AssemblyGain
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Layout blob 1a15066c4b6ec661bc962d58d03273726d7d8858.
-/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open MeasureTheory Real

namespace Strip
variable (q : Strip)

def f (x : ℝ) := q.m * exp (q.x-x)
def clipAt (x : ℝ) := q.C * exp ((x-q.x)/2)
def bankAt (x : ℝ) := q.b * exp ((x-q.x)/2)
def mass := ∫ x in q.band, q.f x
def moment (a : ℝ) := ∫ x in q.band, q.f x * q.bankAt x * exp (a*x)

def meet (q' : Strip) (p : Conjectures.Bsd.SeedTests.Window.PPIdx) : Set ℝ :=
  {x | x ∈ q.band ∧ x + Conjectures.Bsd.SeedTests.Window.shift p ∈ q'.band}

def pay (q' : Strip) (d : Recipe) (h x y u v : ℝ) :=
  q.f x * q'.f y *
    (q.bankAt x * q'.bankAt y +
      h * (Conjectures.Bsd.SeedTests.Window.clip (q.clipAt x) u *
        Conjectures.Bsd.SeedTests.Window.clip (q'.clipAt y) v) +
      d.η^2/3 * (Conjectures.Bsd.SeedTests.Window.clip (q.clipAt x/d.η) u *
        Conjectures.Bsd.SeedTests.Window.clip (q'.clipAt y/d.η) v))

def reward (q' : Strip) (d : Recipe) {S : Set Nat.Primes}
    {θ : Nat.Primes → ℝ} (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ)
    (χ : Conjectures.Bsd.SeedTests.Window.Color)
    (p : Conjectures.Bsd.SeedTests.Window.PPIdx) :=
  Conjectures.Bsd.SeedTests.Window.weight p * ∫ z,
    q.pay q' d (q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p)
      z.1 (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) z.2.1
      (Conjectures.Bsd.SeedTests.Window.rot (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1
    ∂R.strip p.1 (q.meet q' p)
end Strip

structure Return where
  p : Nat.Primes
  k : ℕ
  ζ : ℝ
  hk : 0 < k
  sign : ζ = 1 ∨ ζ = -1

namespace Return
variable (e : Return)
def gap := 2 * e.k * Conjectures.Bsd.SeedTests.Window.logp e.p
def error (d : Recipe) (θ : Nat.Primes → ℝ) :=
  √(1 + e.ζ * cos (2 * e.k * θ e.p)) + (1-e.ζ)/2 * d.η
structure Pair (q q' : Strip) : Prop where
  x : q'.x = q.x - e.gap
  ℓ : q'.ℓ = q.ℓ
  m : q'.m = q.m * exp (-e.gap/2)
  C : q'.C = q.C
  b : q'.b = q.b
  σ : q'.σ = e.ζ * q.σ
end Return

structure Step (I : Type) where
  q : Conjectures.Bsd.SeedTests.Window.PPIdx
  low : I
  high : I

structure Layout (I E : Type) where
  d : Recipe
  ret : Return
  slot : I × Bool → Strip
  step : E → Step (I × Bool)

namespace Layout
variable {I E : Type} (L : Layout I E)
structure Legal (S : Set Nat.Primes) : Prop where
  prime : L.ret.p ∈ S
  pairs : ∀ i, L.ret.Pair (L.slot (i,false)) (L.slot (i,true))
  rank : L.d.rank = true → L.ret.ζ = 1 ∧ ∀ j, (L.slot j).σ = 1
  separate : ∀ j j' x, x ∈ (L.slot j).band → x ∈ (L.slot j').band → j = j'
  span : ∀ i j, (L.slot (i,false)).x + (L.slot (i,false)).ℓ <
    (L.slot (j,false)).x + Conjectures.Bsd.SeedTests.Window.logp L.ret.p
  edges : ∀ a, (L.step a).q.1 ∈ S ∧ (L.step a).q.1 ≠ L.ret.p
  injective : Function.Injective L.step
  route : ∀ a b, (L.step a).q.1 = (L.step b).q.1 →
    (L.step a).low ≠ (L.step b).high ∧
    ((L.step a).low = (L.step b).low ∨ (L.step a).high = (L.step b).high →
      (L.step a).q = (L.step b).q)

variable [Fintype I] [Fintype E]
def reward {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ)
    (χ : Conjectures.Bsd.SeedTests.Window.Color) :=
  ∑ a, (L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q

def moment (a : ℝ) := ∑ j, (L.slot j).moment a
def cover := L.moment (-1/2) * L.moment (1/2)
def mass := ∑ j, (L.slot j).mass
def cost := ∑ j, (L.slot j).cost L.d
def debit {r : ℝ} (G : Gear r) :=
  if L.d.rank then (2 - 2/L.d.N) * G.g * L.mass else 0

def Bound {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ)
    (χ : Conjectures.Bsd.SeedTests.Window.Color) (K : ℝ) : Prop :=
  L.reward R χ - L.cover ≤
    G.charge * (1 + 30/L.d.N) - L.debit G +
    K * (L.cost + L.ret.error L.d θ * L.cover)
end Layout

def Budget {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ)
    (χ : Conjectures.Bsd.SeedTests.Window.Color) (K : ℝ) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
    L.Legal S → (L.d.rank = true → χ = Conjectures.Bsd.SeedTests.Window.clear) →
    L.Bound G R χ K

def Budgets (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (χ : Conjectures.Bsd.SeedTests.Window.Color) (r : ℝ) : Prop :=
  ∀ G : Gear r, ∃ (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (K : ℝ),
    1 ≤ K ∧ Budget G R Conjectures.Bsd.SeedTests.Window.clear K ∧ Budget G R χ K

end OAI.NumberTheory.RankCircuits.Assembly
