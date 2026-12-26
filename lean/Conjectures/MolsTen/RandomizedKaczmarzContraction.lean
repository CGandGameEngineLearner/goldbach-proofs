import Mathlib

theorem Conjectures.MolsTen.RandomizedKaczmarzContraction : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (e : Fin n → ℝ) (lam : ℝ), (∀ i, ∑ j, (A i j) ^ 2 = 1) → lam * ∑ j, (e j) ^ 2 ≤ ∑ i, (∑ j, A i j * e j) ^ 2 → ∑ i, ∑ j, (e j - (∑ k, A i k * e k) * A i j) ^ 2 ≤ ((m : ℝ) - lam) * ∑ j, (e j) ^ 2 := by
  intro m n A e lam hrow hspec
  have hpyth : ∀ i, ∑ j, (e j - (∑ k, A i k * e k) * A i j) ^ 2
      = (∑ j, (e j) ^ 2) - (∑ k, A i k * e k) ^ 2 := by
    intro i
    set s : ℝ := ∑ k, A i k * e k with hs
    have hcross : ∑ j, e j * A i j = s := by
      rw [hs]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc ∑ j, (e j - s * A i j) ^ 2
        = ∑ j, ((e j) ^ 2 - 2 * s * (e j * A i j) + s ^ 2 * (A i j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (∑ j, (e j) ^ 2) - 2 * s * (∑ j, e j * A i j)
            + s ^ 2 * (∑ j, (A i j) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ j, (e j) ^ 2) - s ^ 2 := by
          rw [hcross, hrow i]
          ring
  calc ∑ i, ∑ j, (e j - (∑ k, A i k * e k) * A i j) ^ 2
      = ∑ i, ((∑ j, (e j) ^ 2) - (∑ k, A i k * e k) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hpyth i
    _ = (m : ℝ) * (∑ j, (e j) ^ 2) - ∑ i, (∑ k, A i k * e k) ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((m : ℝ) - lam) * ∑ j, (e j) ^ 2 := by
        have h := hspec
        nlinarith [h]
