import Mathlib

theorem Conjectures.Goldbach.SpectralBoxArithSwapSymmetry : (
let arith : ℕ → ℝ → ℝ → ℝ := fun N X Y =>
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊,
    if Nat.Coprime (n * m) N then
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m *
      Real.sqrt ((n : ℝ) * (m : ℝ)) *
      ((if n ≠ m ∧ (N : ℤ) ∣ (n : ℤ) - (m : ℤ) then (1 : ℝ) else 0) -
        (if N ∣ n + m then (1 : ℝ) else 0))
    else 0
∀ (N : ℕ) (X Y : ℝ), arith N X Y = arith N Y X) := by
  intro arith N X Y
  dsimp only [arith]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have h : (N : ℤ) ∣ (n : ℤ) - m ↔ (N : ℤ) ∣ (m : ℤ) - n := by
    rw [← neg_sub, dvd_neg]
  simp only [Nat.mul_comm n m, mul_comm (ArithmeticFunction.vonMangoldt n),
    mul_comm (n : ℝ) (m : ℝ), ne_comm (a := n) (b := m), h, Nat.add_comm n m]
