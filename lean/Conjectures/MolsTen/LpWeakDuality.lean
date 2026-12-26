import Mathlib

theorem Conjectures.MolsTen.LpWeakDuality : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ), (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → (∀ j, ∑ i, A j i * x i ≤ b j) → (∀ i, c i ≤ ∑ j, A j i * y j) → ∑ i, c i * x i ≤ ∑ j, b j * y j := by
  intro m n A b c x y hx hy hprimal hdual
  calc ∑ i, c i * x i ≤ ∑ i, (∑ j, A j i * y j) * x i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdual i) (hx i)
    _ = ∑ j, (∑ i, A j i * x i) * y j := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, b j * y j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hprimal j) (hy j)
