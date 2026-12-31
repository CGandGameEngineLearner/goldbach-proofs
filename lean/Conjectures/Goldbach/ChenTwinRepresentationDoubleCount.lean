import Mathlib

theorem Conjectures.Goldbach.ChenTwinRepresentationDoubleCount : (∀ X : ℕ,
  (∑ n ∈ Finset.Icc X (2 * X), ∑ p ∈ Finset.range (2 * X + 1), ∑ q ∈ Finset.range (2 * X + 1),
      if (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          (Nat.Prime q ∧ (q + 2).primeFactorsList.length ≤ 2) ∧ Nat.Prime (p + 2) ∧ p + q = n
        then 1 else 0) =
    ∑ p ∈ Finset.range (2 * X + 1), ∑ q ∈ Finset.range (2 * X + 1),
      if (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          (Nat.Prime q ∧ (q + 2).primeFactorsList.length ≤ 2) ∧ Nat.Prime (p + 2) ∧
          X ≤ p + q ∧ p + q ≤ 2 * X
        then 1 else 0) := by
  intro X
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp_rw [← and_assoc, ite_and]
  split_ifs <;> simp_all [Finset.mem_Icc]
