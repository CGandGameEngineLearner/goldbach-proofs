import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Size

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


def admissible (n : ℕ) (C : Finset ℕ) : Prop :=
 (C ⊆ (Icc 1 n).filter (fun x => n ≤ 4*x ∧ 2*x < n) ∧
    ∀ x ∈ C, sqrt (log n) < log (n-x).minFac) ∧
 (∀ i ∈ range (2*modN n),
   ((B n).filter fun x => x % (2*modN n)=i).card =
   (C.filter fun x => x % (2*modN n)=i).card) ∧
 (∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*modN n ≤ n) →
    cross (A n) (B n) (j*modN n) = cross (A n) C (j*modN n)) ∧
 (∀ x ∈ A n, (x+modN n ∈ B n ↔ x+modN n ∈ C) ∧
   (x-modN n ∈ B n ↔ x-modN n ∈ C))

def price (n : ℕ) := (n:ℝ) / (log n)^2 * n / n.totient

def keep (n D : ℕ) (C : Finset ℕ) := (move n D).filter fun p =>
  ¬bad n p ∧ ¬ (p+D).Prime ∧ n-p ∈ C ∧ n-(p+D) ∉ C

structure Step (n D : ℕ) : Prop where
 pos : 0 < D
 hi : 8*D ≤ n
 low : n ≤ 32*D
 dvd : 2*modN n ∣ D
 mp : 0 < modN n
 count : (n:ℝ) ≤ 32*T n^8*modN n

def flip (n : ℕ) (X : Finset ℕ) := X.image (fun x => n-x)
def nextC (n D : ℕ) (C : Finset ℕ) : Finset ℕ :=
 (C \ flip n (keep n D C)) ∪ flip n ((keep n D C).image (· + D))

end AsymG
