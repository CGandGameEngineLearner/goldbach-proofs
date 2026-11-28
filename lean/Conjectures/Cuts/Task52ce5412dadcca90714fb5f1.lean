import Mathlib

theorem Conjectures.Cuts.Task52ce5412dadcca90714fb5f1 : ∀ (x1 : Finset ℕ) (x2 x3 : ℕ → ℤ) (x4 : ℕ → Bool), (∀ x5 ∈ x1, x3 x5 = if x4 x5 = Bool.true then (-1 : ℤ) else (1 : ℤ)) → ∑ x6 ∈ x1, x2 x6 - ∑ x6 ∈ x1, x2 x6 * x3 x6 = (2 : ℤ) * ∑ x6 ∈ x1 with x4 x6 = Bool.true, x2 x6 := by
  intro S w sign neg hsign
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hsign n hn]
  by_cases h : neg n = true <;> simp [h] <;> ring
