import Mathlib

theorem Conjectures.MolsTen.BurnsideOrbitCountingIdentity : ∀ (m n : ℕ) (a : Fin m → Fin n → ℝ) (F : Fin m → ℝ) (S : Fin n → ℝ), (∀ g, ∑ x, a g x = F g) → (∀ x, ∑ g, a g x = S x) → ∑ g, F g = ∑ x, S x := by
  intro m n a F S hF hS
  calc ∑ g, F g = ∑ g, ∑ x, a g x :=
        Finset.sum_congr rfl fun g _ => (hF g).symm
    _ = ∑ x, ∑ g, a g x := Finset.sum_comm
    _ = ∑ x, S x := Finset.sum_congr rfl fun x _ => hS x
