import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

-- adapted from L-quadratic-primes-cut-5977687c92c6c76c82333f91 and
-- L-quadratic-primes-cut-7b914547acd666a034066dce (same uniform witness x3 = 24, x4 = 577):
-- 577 = 24 ^ 2 + 1 is prime, and 577 ^ 250 >= (24 ^ 2) ^ 250 = 24 ^ 500 > 24 ^ 331.

theorem Conjectures.Cuts.Taskb07eb0fa70653b4261b71b7c :
    ∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (331 : ℕ) < x4 ^ (250 : ℕ) := by
  intro x1 hx1
  refine ⟨24, 577, by omega, by norm_num, by norm_num, ?_⟩
  have h1 : (24 : ℕ) ^ (331 : ℕ) < 24 ^ (500 : ℕ) :=
    Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h2 : (24 : ℕ) ^ (500 : ℕ) ≤ (577 : ℕ) ^ (250 : ℕ) := by
    have h3 : (24 : ℕ) ^ (500 : ℕ) = ((24 : ℕ) ^ (2 : ℕ)) ^ (250 : ℕ) := by
      rw [← pow_mul]
    rw [h3]
    exact Nat.pow_le_pow_left (by norm_num) 250
  omega
