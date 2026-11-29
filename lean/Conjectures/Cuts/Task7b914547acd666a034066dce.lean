import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

-- adapted from L-quadratic-primes-cut-8acbb033904223cf1f2b71bf (same uniform witness
-- x3 = 24, x4 = 577): 577 = 24 ^ 2 + 1 is prime, and 24 ^ 2 = 576 < 577 = 577 ^ 1.

theorem Conjectures.Cuts.Task7b914547acd666a034066dce :
    ∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (2 : ℕ) < x4 ^ (1 : ℕ) := by
  intro x1 hx1
  refine ⟨24, 577, by omega, by norm_num, by norm_num, by norm_num⟩
