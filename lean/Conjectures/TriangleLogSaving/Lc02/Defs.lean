import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

open Finset
open scoped Classical

namespace LC02

def N : ℕ := 82990547640
def k : ℕ := 3^20
def D : ℕ := 9218586
def cell (j i : ℕ) : ℕ := N/4+1+2*(j+k*i)
def col (j : ℕ) := (range 3).image (cell j)
def A := (range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
def rows (S : Finset ℕ) := S.biUnion col
def same (S T : Finset ℕ) := ∀ d ∈ Icc 1 D,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
def G (S : Finset ℕ) := ((rows S).filter Nat.Prime).card
def H (S : Finset ℕ) := ((rows S).filter fun x => x.minFac^5 ≤ N^2).card
def M (S : Finset ℕ) := 30*(H S : ℤ) + 10*(G S : ℤ) - 27*(S.card : ℤ)
def valid (r : ℕ) (S T : Fin r → Finset ℕ) :=
  (∀ i, S i ⊆ A ∧ T i ⊆ A ∧ same (S i) (T i) ∧
    (S i).card = 420 ∧ H (S i) = 101 ∧ H (T i) = 101 ∧
    M (S i) = 0 ∧ M (T i) = -10) ∧
  (∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
def W (w : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x.Prime then 0 else (if D < x/x.minFac then 1 else 0) - w x.minFac - w (x/x.minFac)
def R (w : ℕ → ℤ) (j : ℕ) : ℤ := ∑ x ∈ col j, W w x

end LC02
