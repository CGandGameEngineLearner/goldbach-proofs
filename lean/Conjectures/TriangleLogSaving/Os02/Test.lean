import Conjectures.TriangleLogSaving.Os02.Base

namespace OS02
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
def three := fun M => ∀ t ∈ tests, t.1 = t.2.2.1 → 2 ≤ count M t
def four := fun M => ∀ t ∈ tests, t.1 ≠ t.2.2.1 → 2 ≤ count M t
def sep := fun M => three M ∧ four M
def both := fun H : Finset (Finset ℕ) => free (B ∪ H) ∧ sep (B ∪ H)
def waste := fun H : Finset (Finset ℕ) => (H.filter fun C => ¬ok C).card
def cost := fun (n k : ℕ) =>
  (∃ H, basic H ∧ both H ∧ H.card = n ∧ waste H = k) ∧
  ∀ H, basic H → both H → H.card = n → k ≤ waste H

end
end OS02
