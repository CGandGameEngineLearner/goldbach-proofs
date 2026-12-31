import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ConeM

def D (a : ℝ) (x : ℕ) := (Real.log x)^a
def wid (a r : ℝ) (x p : ℕ) := (p:ℝ) * r / D a x
def len (a r : ℝ) (x p : ℕ) := ⌊wid a r x p⌋₊
def cut (c : ℝ) (x : ℕ) := ⌊Real.sqrt (c * x)⌋₊
def slab (c d : ℝ) (x : ℕ) := Ioc (cut c x) (cut d x)
def strip (p B q : ℕ) := Ioc (p*q) (2*p*(p+B) - p*q)
def minor (p B : ℕ) := ((Ico p (p+B)).filter Nat.Prime).sigma
  (fun q => (strip p B q).filter Nat.Prime)
def cone (a r c d : ℝ) (x : ℕ) :=
  ((slab c d x).filter Nat.Prime).sigma (fun p => minor p (len a r x p))
def pop (a : ℝ) (n : ℕ) := (Icc 1 n).filter fun y =>
  n ≤ 4*y ∧ 2*y < n ∧ (n-y).Prime ∧ ¬ y.Prime ∧
  (1 - 1/D a n) * (n:ℝ) < 2 * (y.minFac:ℝ)^2
def pairs (a : ℝ) (x : ℕ) := ((Ico x (2*x)).filter Even).sigma (pop a)
def factor (a : ℝ) (x : ℕ) := (Real.log x)^((3:ℝ)+2*a) / (x:ℝ)^2
def Fine (w : ℝ) (s : Finset ℕ) (e : ℝ) :=
  |((s.filter Nat.Prime).card:ℝ) * w - s.card| ≤ e
def tau (n : ℕ) := Real.sqrt (Real.log n)
def tw (z : ℕ) : ℝ := if z.Prime then Real.log z else 0

end ConeM
