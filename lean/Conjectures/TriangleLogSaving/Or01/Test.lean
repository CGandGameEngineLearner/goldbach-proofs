import Conjectures.TriangleLogSaving.Or01.Base

namespace OR01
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
def P : Finset (ℕ × ℕ × ℕ × ℕ) := {(164,99,164,121),(17,6,17,130),(126,0,126,71),(158,112,158,139),(169,81,169,124),(46,1,46,92),(86,31,86,62),(91,26,91,107)}
def X := gaps.filter fun t => t.1 = t.2.2.1 ∧ count B t = 1 ∧ t ∉ P ∧
  ∀ C ∈ E, hit C t → ∀ u ∈ P, ¬ hit C u

end
end OR01
