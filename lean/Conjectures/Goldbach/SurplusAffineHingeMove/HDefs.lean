import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace NianAffineMove
noncomputable section
open Finset

def oddEuler (A : ℕ) : ℝ :=
  ∏ p ∈ A.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)
def u (N n : ℕ) : ℝ := Real.log n / Real.log N
def H (N n : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * max 0 (z - u N d)
def G (N n : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * max 0 (u N d - z)

/-- For false we estimate the absolute size, for true the increment by h. -/
def swing (b : Bool) (h : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  if b then |f z - f (z+h)| else |f z|
def gain (b : Bool) (h : ℝ) : ℝ :=
  if b then |h| ^ (1/40:ℝ) else 1
def smooth (N s w : ℕ) : Prop :=
  ∀ p ∈ w.primeFactors, (s:ℝ) * u N p ≤ 1
def rough (N s v : ℕ) : Prop :=
  ∀ p ∈ v.primeFactors, 1 ≤ 2*(s:ℝ) * u N p
def harmonic (N s w : ℕ) : ℝ :=
  oddEuler w * (w:ℝ) ^ ((s:ℝ)/Real.log N - 1)

-- Same coefficients as AlpogeAquilaIntegratedHingeHighRankTail.Defs.
noncomputable def sinProd (N m n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors,
    4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2

noncomputable def dyadicBlock (N j n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), sinProd N m n / ((m : ℝ) ^ 4)


end
end NianAffineMove
