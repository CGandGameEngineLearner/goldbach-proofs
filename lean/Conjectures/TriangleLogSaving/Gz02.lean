import Mathlib
import Conjectures.TriangleLogSaving.Gz02.Translate
import Conjectures.TriangleLogSaving.Gz02.Exhaustion

theorem Conjectures.TriangleLogSaving.Gz02 : (open scoped Classical in
let I := Finset.Ico 256 512
let B := I.filter fun (x : ℕ) => (1024-x).Prime
let cong := fun S T : Finset ℕ => ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
let R := fun (S : Finset ℕ) (d : ℕ) => (S.filter fun x => x+d ∈ S).card
∀ S T : Finset ℕ, S ⊆ B → T ⊆ I → 22 ≤ S.card → S.card = T.card →
  (∀ d ∈ Finset.Icc 1 255, R S d = R T d) → cong S T) := by
  intro I B cong R S T sb ti hm hc hr
  exact GZ02.solve GZ02.exhausted sb ti hm hc hr
