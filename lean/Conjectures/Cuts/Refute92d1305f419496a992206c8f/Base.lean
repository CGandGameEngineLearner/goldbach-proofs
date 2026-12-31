import Conjectures.TriangleLogSaving.Gr05.Defs

-- Uses our verified Gr05 cutoff and roughness convention.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology

open Crown

def lo (n : ℕ) := n/2+1
def hiB (n : ℕ) := 3*n/4
def band (n : ℕ) := Icc (lo n) (hiB n)
def J (n D : ℕ) := Icc (lo n) (hiB n-D)
def core (n : ℕ) := (band n).filter Nat.Prime
def move (n D : ℕ) := (J n D).filter fun p => p.Prime ∧ clean n (p+D)
def A (n : ℕ) := ((Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n).filter Nat.Prime
def B (n : ℕ) := ((Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n).filter fun x => (n-x).Prime
def modN (n : ℕ) := (range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0
def bad (n p : ℕ) : Prop := ∃ a ∈ A n, (n-p) % (modN n) = a % (modN n)
def z (n : ℕ) (i : ℕ) : ℝ := n / (Real.log n)^((i:ℝ)/16)
def vol (n : ℕ) (i : ℕ) : ℝ := (n:ℝ)^3 / (Real.log n)^((i:ℝ)/16)
def cross (X Y : Finset ℕ) (d : ℤ) : ℝ :=
 (((X ×ˢ Y).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card:ℝ)

end AsymG
