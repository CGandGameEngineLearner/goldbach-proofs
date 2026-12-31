import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ReflectP

open scoped Topology

def mD (n : ℕ) := (range (n+1)).sup fun j : ℕ =>
  if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0
def I (n : ℕ) := (Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def A (n : ℕ) := (I n).filter Nat.Prime
def U (n : ℕ) := (I n).filter fun x => Real.sqrt (Real.log n) < Real.log (n-x).minFac
def shift (P : Finset ℕ) (t : ℕ) := P.image (fun x => x+t)
def cong (S T : Finset ℕ) := ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
def block (n q s : ℕ) (X : Finset ℕ) :=
  let K := X ∪ shift X (2*q+s)
  let S := K ∪ shift X (q+s)
  let T := K ∪ shift X q
  0 < q ∧ n < 8*s ∧ 5*s < n ∧ 2*mD n ∣ s ∧
  (S ∪ T).card = 4*X.card ∧ S ∪ T ⊆ U n ∧ ¬ cong S T ∧
  Disjoint (A n) S ∧ (∀ x ∈ X, ∀ a ∈ A n, a % mD n=(x+q) % mD n → a=x+q)

structure Params (n q s : ℕ) : Prop where
  hn : 100000 ≤ n
  he : Even n
  lo : n ≤ 80*q
  hi : 60*q ≤ n
  sl : n < 8*s
  sh : 6*s ≤ n
  hm : 2*mD n ∣ s
  qd : 30 ∣ q
  sd : 30 ∣ s

def core (n : ℕ) := Ico (n/4+1) (n/4+1+n/256)
def roots (n q s : ℕ) : Finset ℤ := {-(n:ℤ), (q:ℤ)-n, (q:ℤ)+s-n, 2*(q:ℤ)+s-n}
def base (n q s : ℕ) := (core n).filter fun x =>
  x ∈ U n ∧ x+q ∈ U n ∧ x+(q+s) ∈ U n ∧ x+(2*q+s) ∈ U n
def hits (q : ℕ) (X : Finset ℕ) := X.filter fun x => (x+q).Prime
def clean (n q s : ℕ) := (base n q s).filter fun x =>
  ¬x.Prime ∧ ¬(x+(q+s)).Prime ∧ ¬(x+(2*q+s)).Prime ∧
  ∀ a ∈ A n, a % mD n = (x+q) % mD n → a=x+q

end ReflectP
