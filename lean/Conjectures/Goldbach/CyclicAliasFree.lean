import Mathlib

theorem Conjectures.Goldbach.CyclicAliasFree :
    ∀ n a b : ℕ, a≤n → b≤n → ((a+b)%(2*n+1)=n ↔ a+b=n) := by
  intro n a b ha hb
  have hlt : a + b < 2*n + 1 := by omega
  rw [Nat.mod_eq_of_lt hlt]
