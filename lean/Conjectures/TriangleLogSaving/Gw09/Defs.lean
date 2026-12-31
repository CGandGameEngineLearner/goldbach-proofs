import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ExtraS

open scoped Topology

def mD (n : ℕ) := (range (n+1)).sup fun j : ℕ =>
  if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0
def I (n : ℕ) := (Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def A (n : ℕ) := (I n).filter Nat.Prime
def U (n : ℕ) := (I n).filter fun x => Real.sqrt (Real.log n) < Real.log (n-x).minFac

def core (n : ℕ) := Ico (n/4+1) (n/4+1+n/256)
def raw (n s : ℕ) := (A n).filter fun x => x ∈ U n ∧ x+s ∈ U n
def elite (n s : ℕ) := (A n).filter fun x =>
  x ∈ U n ∧ x+s ∈ U n ∧ ∀ a ∈ A n, a % mD n = x % mD n → a=x
def reaches (n s : ℕ) (F : Finset ℤ) := (elite n s).filter fun x =>
  ∃ t ∈ F, ∃ y ∈ U n, (y:ℤ) = (x:ℤ)+t
def covers (n s : ℕ) (F : Finset ℤ) :=
   0 ∉ F ∧ (s:ℤ) ∉ F ∧ (elite n s).card ≤ 2*(reaches n s F).card
def adjust (n : ℕ) : ℝ := (n:ℝ) / (Nat.totient n : ℝ)
def Y (n : ℕ) : ℝ := (n:ℝ) / (Real.log n)^2 * n / (Nat.totient n : ℝ)

structure Stage (n s : ℕ) : Prop where
  hn : 100000 ≤ n
  he : Even n
  sl : n < 8*s
  sh : 5*s < n
  hm : 2*mD n ∣ s
  sd : 210 ∣ s

end ExtraS
