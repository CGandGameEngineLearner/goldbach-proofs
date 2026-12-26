import Conjectures.TriangleLogSaving.Or04.Base

namespace OR04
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
def sharp := fun (p : Finset (Finset ℕ) → Prop) (n : ℕ) =>
  (∃ H, p H ∧ H.card = n) ∧ ∀ H, p H → n ≤ H.card
def best := fun H : Finset (Finset ℕ) =>
  valid H ∧ H.card = 9 ∧ free (B ∪ H) ∧ three (B ∪ H)
def gaps4 := fun H : Finset (Finset ℕ) =>
  (tests.filter fun t => t.1 ≠ t.2.2.1 ∧ count (B ∪ H) t < 2).card

end
def holes : Finset Trial := {(90,140,40,142),(90,140,53,142)}
end OR04
