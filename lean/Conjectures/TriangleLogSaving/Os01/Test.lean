import Conjectures.TriangleLogSaving.Os01.Base

namespace OS01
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
def sharp := fun (p : Finset (Finset ℕ) → Prop) (n : ℕ) =>
  (∃ M, p M ∧ M.card = n) ∧ ∀ M, p M → n ≤ M.card
end
end OS01
