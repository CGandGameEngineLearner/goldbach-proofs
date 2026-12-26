import Mathlib

theorem Conjectures.MolsTen.BregmanThreePointIdentity : (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ), (∀ x y, D x y = f x - f y - ∑ i, g y i * (x i - y i)) → ∀ x y z, D x z = D x y + D y z + ∑ i, (g y i - g z i) * (x i - y i)) := by
  intro n f g D h x y z
  rw [h x z, h x y, h y z]
  have h1 : ∑ i, g z i * (x i - z i) = ∑ i, g z i * (x i - y i) + ∑ i, g z i * (y i - z i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h2 : ∑ i, (g y i - g z i) * (x i - y i) = ∑ i, g y i * (x i - y i) - ∑ i, g z i * (x i - y i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, h2]
  ring
