import Conjectures.TriangleLogSaving.Gr05.Primary

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


def arena (n : ℕ) := (Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def Aset (n : ℕ) := (arena n).filter Nat.Prime
def Bset (n : ℕ) := (arena n).filter (fun x => (n-x).Prime)
def Uset (n : ℕ) := (arena n).filter fun x => Real.sqrt (Real.log n) < Real.log (n-x).minFac
def free (n : ℕ) (P Q : Finset ℕ) := Uset n \ (Aset n ∪ P ∪ Q)
def back (n : ℕ) (T : Finset ℕ) := T.image fun z => n-z
def minusT (T : Finset ℕ) := T.image fun z => -(z:ℤ)
def reach (n : ℕ) (E : Finset ℕ) : Set ℤ := {x | ∃ e ∈ E, (e:ℤ) = n+x}
def extend (n : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) (x : ℤ) :=
  if x ∈ reach n E then w ((n:ℤ)+x).toNat else 0
def lag (P Q : Finset ℕ) (d x : ℕ) : ℝ :=
  ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
  ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
def marker (S : Finset ℕ) (x : ℕ) : ℝ := if x ∈ S then 1 else 0

structure Print (n : ℕ) (T P Q : Finset ℕ) (U V : ℤ) : Prop where
  ne : U ≠ V
  shift : U+V ≠ 0
  p : ∀ f : ℤ → ℝ, (∑ p ∈ P, f p) =
    ∑ z ∈ T, (f ((n:ℤ)-z-U) + f ((n:ℤ)-z-V))
  q : ∀ f : ℤ → ℝ, (∑ q ∈ Q, f q) =
    ∑ z ∈ T, (f ((n:ℤ)-z+U) + f ((n:ℤ)-z+V))

def spaced (T : Finset ℕ) (D : Finset ℤ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ a ∈ D, ∀ b ∈ D, (x:ℤ)+a = y+b → x = y

end Crown
