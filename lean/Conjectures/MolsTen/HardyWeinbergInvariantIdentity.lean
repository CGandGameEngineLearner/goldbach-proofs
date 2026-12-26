import Mathlib

theorem Conjectures.MolsTen.HardyWeinbergInvariantIdentity : ∀ (p q : ℝ), p + q = 1 → 0 ≤ p → 0 ≤ q → p ^ 2 + p * q = p ∧ q ^ 2 + p * q = q ∧ (p ^ 2 + p * q) ^ 2 + 2 * (p ^ 2 + p * q) * (q ^ 2 + p * q) + (q ^ 2 + p * q) ^ 2 = 1 := by
  intro p q hsum hp hq
  have hpp : p ^ 2 + p * q = p := by
    have h1 : p ^ 2 + p * q = p * (p + q) := by ring
    rw [h1, hsum, mul_one]
  have hqq : q ^ 2 + p * q = q := by
    have h1 : q ^ 2 + p * q = q * (p + q) := by ring
    rw [h1, hsum, mul_one]
  refine ⟨hpp, hqq, ?_⟩
  rw [hpp, hqq]
  have h2 : p ^ 2 + 2 * p * q + q ^ 2 = (p + q) ^ 2 := by ring
  rw [h2, hsum]
  norm_num
