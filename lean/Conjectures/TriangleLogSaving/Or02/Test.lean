import Conjectures.TriangleLogSaving.Or02.Base

namespace OR02
open Finset
open scoped Classical
noncomputable section

abbrev Trial := ℕ × ℕ × ℕ × ℕ
def tests := (D ×ˢ D ×ˢ D ×ˢ D).filter fun t =>
  let (x,y,z,u) := t
  (x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)
def hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,u) := t
  (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
def count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
def gaps := tests.filter fun t => count B t < 2
def pack := fun R : Finset (ℕ × ℕ × ℕ × ℕ) =>
  R ⊆ gaps ∧ ∀ C ∈ E, (R.filter fun t => hit C t).card ≤ 1
def demand := fun R : Finset (ℕ × ℕ × ℕ × ℕ) => ∑ t ∈ R, (2 - count B t)

end

def supplements : List ℕ := [0,0,1,1,2,2,3,3,4,4,5,6,6,7,7,8,9,10,10]
def P : Finset Trial := {(46,43,46,47),(91,37,91,62),(148,100,148,134),(158,112,158,139),(164,99,164,121),(55,154,101,108),(0,92,0,126),(126,0,126,42),(32,80,42,139)}

end OR02
