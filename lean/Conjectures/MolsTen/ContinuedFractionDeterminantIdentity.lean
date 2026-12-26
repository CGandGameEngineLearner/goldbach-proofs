import Mathlib

theorem Conjectures.MolsTen.ContinuedFractionDeterminantIdentity : (∀ (a : ℕ → ℤ) (p q : ℕ → ℤ), p 1 * q 0 - p 0 * q 1 = 1 → (∀ n, p (n + 2) = a (n + 2) * p (n + 1) + p n) → (∀ n, q (n + 2) = a (n + 2) * q (n + 1) + q n) → ∀ n, p (n + 1) * q n - p n * q (n + 1) = (-1) ^ n) := by
  intro a p q h hp hq n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [hp n,hq n,pow_succ,← ih]
    ring
