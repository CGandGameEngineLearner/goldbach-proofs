import Mathlib

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RoughH

def zone (n : ℕ) := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def modH (n : ℕ) := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0
def thick (l : ℝ) (n : ℕ) (C : Finset ℕ) :=
   C ⊆ zone n ∧ ∀ x ∈ C, l < Real.log (n-x).minFac
def tally (X S : Finset ℕ) (d : ℤ) :=
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
def matchH (m : ℕ) (S T : Finset ℕ) := ∀ i ∈ Finset.range (2*m),
   (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card
def agree (n m : ℕ) (X S T : Finset ℕ) :=
   ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
     tally X S (j*m) = tally X T (j*m)
def legal (n m : ℕ) (S : Finset ℕ) :=
  (n:ℝ) ≤ 10*Real.log n*S.card ∧ Real.log n*S.card ≤ (n:ℝ) ∧
  ∀ x ∈ S, ∀ y ∈ S, x % m=y % m → x=y
def config (n m : ℕ) (l : ℝ) (X S T : Finset ℕ) :=
  X ⊆ zone n ∧ (∀ x ∈ X, l < Real.log x.minFac) ∧
  thick l n S ∧ thick l n T ∧ legal n m X ∧ legal n m S ∧ legal n m T ∧
  matchH m S T ∧ agree n m X S T ∧ Disjoint X S
def cloud (n : ℕ) (l : ℝ) (D : Finset ℤ) := (range (n+1)).filter fun (x : ℕ) =>
    ∀ a ∈ D, l < Real.log (((x:ℤ)+a).natAbs.minFac)
end RoughH
