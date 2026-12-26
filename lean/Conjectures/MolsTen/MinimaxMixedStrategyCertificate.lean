import Mathlib

theorem Conjectures.MolsTen.MinimaxMixedStrategyCertificate : ∀ (n m : ℕ) (A : Fin n → Fin m → ℝ) (p : Fin n → ℝ) (q : Fin m → ℝ) (v : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ j, 0 ≤ q j) → ∑ j, q j = 1 → (∀ j, v ≤ ∑ i, p i * A i j) → (∀ i, ∑ j, q j * A i j ≤ v) → ∑ i, ∑ j, p i * q j * A i j = v := by
  intro n m A p q v hp hpsum hq hqsum hlow hhigh
  have hge : v ≤ ∑ i, ∑ j, p i * q j * A i j := by
    calc v = ∑ j, q j * v := by
          rw [← Finset.sum_mul, hqsum, one_mul]
      _ ≤ ∑ j, q j * (∑ i, p i * A i j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hlow j) (hq j)
      _ = ∑ i, ∑ j, p i * q j * A i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hle : ∑ i, ∑ j, p i * q j * A i j ≤ v := by
    calc ∑ i, ∑ j, p i * q j * A i j
        = ∑ i, p i * (∑ j, q j * A i j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ ∑ i, p i * v :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hhigh i) (hp i)
      _ = v := by rw [← Finset.sum_mul, hpsum, one_mul]
  exact le_antisymm hle hge
