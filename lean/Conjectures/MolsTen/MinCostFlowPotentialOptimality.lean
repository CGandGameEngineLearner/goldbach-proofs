import Mathlib

theorem Conjectures.MolsTen.MinCostFlowPotentialOptimality : (∀ (n : ℕ) (c f g : Fin n → Fin n → ℝ) (b pi : Fin n → ℝ), (∀ i j, 0 ≤ f i j) → (∀ i j, 0 ≤ g i j) → (∀ i, ∑ j, f i j - ∑ j, f j i = b i) → (∀ i, ∑ j, g i j - ∑ j, g j i = b i) → (∀ i j, 0 ≤ c i j + pi i - pi j) → (∀ i j, g i j * (c i j + pi i - pi j) = 0) → ∑ i, ∑ j, g i j * c i j ≤ ∑ i, ∑ j, f i j * c i j) := by
  intro n c f g b p hf _ bf bg h hz
  have eq (u : Fin n → Fin n → ℝ) (hu : ∀ i, ∑ j, u i j - ∑ j, u j i = b i) :
      (∑ i, ∑ j, u i j * c i j) + ∑ i, b i * p i =
        ∑ i, ∑ j, u i j * (c i j + p i - p j) := by
    simp_rw [← hu, sub_mul, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun i j => u j i * p i),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  apply le_of_add_le_add_right (a := ∑ i, b i * p i)
  rw [eq f bf, eq g bg]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (hz i j).trans_le (mul_nonneg (hf i j) (h i j))
