import Conjectures.TriangleLogSaving.Or03.Base

namespace OR03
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
def P : Finset (ℕ × ℕ × ℕ × ℕ) := {(0,92,0,126),(12,46,12,126),(46,43,46,47),(63,34,63,95),(91,37,91,62),(126,0,126,42),(148,100,148,134),(158,112,158,139),(164,99,164,121),(14,126,15,117),(32,80,42,139),(55,154,101,108),(90,140,40,142)}
def W : Finset (ℕ × ℕ × ℕ × ℕ) := {(46,43,46,47),(55,154,101,108),(91,37,91,62),(148,100,148,134),(164,99,164,121),(158,112,158,139)}

end
end OR03
