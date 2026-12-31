import Mathlib
import Conjectures.TriangleLogSaving.Dc01
import Conjectures.TriangleLogSaving.Dc10.Core
import Conjectures.TriangleLogSaving.Dn03.Active
import Conjectures.TriangleLogSaving.Dn03.Tables
import Conjectures.TriangleLogSaving.Dn03.Rows
import Conjectures.TriangleLogSaving.Dn03.Low


/-
Use the column wheel and cofactor fork certificates of DN03, together
with DC01's factor counts and DC10's row certificates. The charge defined
below is supported, on the symmetric difference of any two admissible
tables with equal divisor readings, on at most 25 designated columns.
Each has three detecting shifts. The first 24 have singleton shifts.
-/
open Finset DN03
open scoped Classical
noncomputable section
namespace JDN
def rows (S : Finset ℕ) := S.biUnion col
def same (S T : Finset ℕ) := ∀ d ∈ Icc 1 D,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
def G (S : Finset ℕ) := ((rows S).filter Nat.Prime).card
def C (S : Finset ℕ) (h : ℕ) := (S.filter fun j => (j+h) % k ∈ S).card
def b (S : Finset ℕ) (h : ℕ) := (C S h + C (A \ S) h) % 2
def U (S T : Finset ℕ) := (S \ T) ∪ (T \ S)
def forces (j : ℕ) := ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T → j ∉ U S T
def reads (j h : ℕ) := ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T → j ∈ U S T → b S h ≠ b T h
def links (h a j : ℕ) := a ∈ A ∧ j ∈ A ∧ (a+h) % k = j
def pcs (p : ℕ) : Bool := p == 4363 || p == 4373 || p == 4451
def hidden (x : ℕ) : Bool := [4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493].any fun p => x % p == 0 && decide (D < x/p)
def unitCost (x : ℕ) : ℤ := (if hidden x then 1 else 0) -
  (if x % 4363 = 0 then 1 else 0) - (if x % 4373 = 0 then 1 else 0) -
  (if x % 4451 = 0 then 1 else 0) + (if x % 6038129 = 0 then 1 else 0)
def cost (j : ℕ) : ℤ := unitCost (cell j 0) + unitCost (cell j 1) + unitCost (cell j 2)

end JDN
end
