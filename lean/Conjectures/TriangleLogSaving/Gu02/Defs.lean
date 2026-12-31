import Mathlib

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

def inj (m : ℕ) := fun (X : Finset ℕ) => ∀ x ∈ X, ∀ y ∈ X, x % m = y % m → x = y
def corr := fun (X Y : Finset ℕ) (z : ℤ) =>
  ((X ×ˢ Y).filter fun p => (p.2 : ℤ) - (p.1 : ℤ) = z).card
def hit (m : ℕ) := fun (X Y : Finset ℕ) (j : ℤ) => corr X Y (j*m)
def dy (k : ℕ) := fun z : ℕ => (Finset.range (k+1)).sup fun j : ℕ =>
   if (2 : ℕ)^j ≤ z then (2 : ℕ)^j else 0
def H (m : ℕ) := fun (X Y : Finset ℕ) => ((X ×ˢ Y).filter fun p =>
    p.1 % m = p.2 % m ∧ p.1 % (2*m) ≠ p.2 % (2*m)).card
def plus (m : ℕ) := fun (X Y : Finset ℕ) => X.filter fun x => x+m ∈ Y
def minus (m : ℕ) := fun (X Y : Finset ℕ) => X.filter fun x => m ≤ x ∧ x-m ∈ Y
def F (m : ℕ) := fun (X Y : Finset ℕ) (q : ℕ) => ∑ i ∈ Finset.range q,
    min (((plus m X Y).filter fun x => x % q = i).card) (((minus m X Y).filter fun x => x % q = i).card)

def B (m b : ℕ) (X : Finset ℕ) := X ∪ (X.image (fun x => x+210)) ∪ (X.image (fun x => x+420+b*m))
def C (m b : ℕ) (X : Finset ℕ) := X ∪ (X.image (fun x => x+210+b*m)) ∪ (X.image (fun x => x+420+b*m))
def Sep (m : ℕ) (X : Finset ℕ) := ∀ x ∈ X, ∀ y ∈ X, ∀ i : ℕ, i ≤ 2 → ∀ j : ℕ, j ≤ 2 →
    (x+210*i) % m = (y+210*j) % m → x = y ∧ i = j
def asym (X : Finset ℕ) := ∀ z : ℤ, ¬ ∀ x ∈ X, ∃ y ∈ X, (x:ℤ) + y = z
def base (n m x : ℕ) := m ≤ x ∧ 5*x ≤ n ∧ Odd x
def sw (n m b : ℕ) (l : ℝ) (x : ℕ) := base n m x ∧
    l < Real.log (3*n-x).minFac ∧ l < Real.log (3*n-(x+210)).minFac ∧
    l < Real.log (3*n-(x+210+b*m)).minFac ∧ l < Real.log (3*n-(x+420+b*m)).minFac
def goodA (n : ℕ) (l : ℝ) (x : ℕ) := x < n ∧ Odd x ∧ l < Real.log (n+x).minFac
def extra (n m b : ℕ) (l : ℝ) (x : ℕ) := sw n m b l x ∧ goodA n l (x+210+b*m)
def both (n m b : ℕ) (l : ℝ) (x : ℕ) := sw n m b l x ∧ goodA n l (x-m) ∧ goodA n l (x+m)
def apart (m : ℕ) (X U : Finset ℕ) := ∀ u ∈ U, ∀ x ∈ X, ∀ i : ℕ, i ≤ 2 →
    u % m ≠ (x+210*i) % m
def leftS (m : ℕ) (P : Finset ℕ) := P.image fun x => x-m
def rightS (m : ℕ) (Q : Finset ℕ) := Q.image fun x => x+m
def onS (m b : ℕ) (Z : Finset ℕ) := Z.image fun x => x+210+b*m
def A (m b : ℕ) (P Q Z U : Finset ℕ) := leftS m P ∪ rightS m Q ∪ onS m b Z ∪ U
def batch (m : ℕ) (P Q Z U X : Finset ℕ) := Sep m X ∧
    (∀ x ∈ X, m ≤ x) ∧ P ⊆ X ∧ Q ⊆ X ∧ Z ⊆ X ∧ Disjoint P Q ∧ apart m X U ∧ inj m U
def bal (d e : ℕ) (P Q : Finset ℕ) := (∀ i ∈ range d,
  (P.filter fun x => x % d = i).card = (Q.filter fun x => x % d = i).card) ∧
  ∀ x ∈ P, ∀ y ∈ Q, x % e ≠ y % e
end ShiftR
