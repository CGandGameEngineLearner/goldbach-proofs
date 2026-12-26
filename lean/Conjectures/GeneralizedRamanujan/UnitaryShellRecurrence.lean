import Mathlib

theorem Conjectures.GeneralizedRamanujan.UnitaryShellRecurrence : (by
  classical
  exact ∀ Q : ℚ, 1 < Q → let v := fun n : ℕ => Q^(n+2*(n/2)); let a := fun n : ℕ => (v n-(if n=0 then 0 else v (n-1)))/Q^(2*n); a 0=1 ∧ a 1=(Q-1)/Q^2 ∧ a 2=1-1/Q^3 ∧ ∀ n : ℕ, 0 < n → a (n+2)=a n) := by
  classical
  intro Q hQ
  let v : ℕ → ℚ := fun n => Q ^ (n + 2 * (n / 2))
  let a : ℕ → ℚ := fun n => (v n - (if n = 0 then 0 else v (n - 1))) / Q ^ (2 * n)
  change a 0 = 1 ∧ a 1 = (Q - 1) / Q ^ 2 ∧ a 2 = 1 - 1 / Q ^ 3 ∧ ∀ n : ℕ, 0 < n → a (n + 2) = a n
  have hQ0 : Q ≠ 0 := by linarith
  have hodd : ∀ k : ℕ, a (2 * k + 1) = (Q - 1) / Q ^ 2 := by
    intro k
    have h1 : 2 * k + 1 + 2 * ((2 * k + 1) / 2) = 4 * k + 1 := by omega
    have h2 : 2 * (2 * k + 1) = 4 * k + 2 := by omega
    have h3 : 2 * k + 1 - 1 = 2 * k := by omega
    have h4 : 2 * k + 2 * (2 * k / 2) = 4 * k := by omega
    have h5 : ¬ (2 * k + 1 = 0) := by omega
    simp only [a, v, h5, ite_false, h3, h1, h4, h2]
    have hQ4k : Q ^ (4 * k) ≠ 0 := pow_ne_zero _ hQ0
    rw [pow_add, pow_add]
    rw [show Q ^ (4 * k) * Q ^ 1 - Q ^ (4 * k) = Q ^ (4 * k) * (Q - 1) by ring]
    rw [mul_div_mul_left _ _ hQ4k]
  have heven : ∀ k : ℕ, a (2 * k + 2) = 1 - 1 / Q ^ 3 := by
    intro k
    have h1 : 2 * k + 2 + 2 * ((2 * k + 2) / 2) = 4 * k + 4 := by omega
    have h2 : 2 * (2 * k + 2) = 4 * k + 4 := by omega
    have h3 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    have h4 : 2 * k + 1 + 2 * ((2 * k + 1) / 2) = 4 * k + 1 := by omega
    have h5 : ¬ (2 * k + 2 = 0) := by omega
    simp only [a, v, h5, ite_false, h3, h4, h1, h2]
    have hQ4k1 : Q ^ (4 * k + 1) ≠ 0 := pow_ne_zero _ hQ0
    have hQ3 : Q ^ 3 ≠ 0 := pow_ne_zero 3 hQ0
    rw [show 4 * k + 4 = 4 * k + 1 + 3 by omega, pow_add]
    rw [show Q ^ (4 * k + 1) * Q ^ 3 - Q ^ (4 * k + 1) = Q ^ (4 * k + 1) * (Q ^ 3 - 1) by ring]
    rw [mul_div_mul_left _ _ hQ4k1]
    rw [sub_div, div_self hQ3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [a, v]
  · simpa using hodd 0
  · simpa using heven 0
  · intro n hn
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · have hn3 : n = 2 * (n / 2 - 1) + 2 := by omega
      have hn4 : n + 2 = 2 * (n / 2) + 2 := by omega
      have hA : a n = 1 - 1 / Q ^ 3 := by
        rw [hn3]
        exact heven (n / 2 - 1)
      have hB : a (n + 2) = 1 - 1 / Q ^ 3 := by
        rw [hn4]
        exact heven (n / 2)
      rw [hA, hB]
    · have hn2 : n = 2 * (n / 2) + 1 := by omega
      have hn4 : n + 2 = 2 * (n / 2 + 1) + 1 := by omega
      have hA : a n = (Q - 1) / Q ^ 2 := by
        rw [hn2]
        exact hodd (n / 2)
      have hB : a (n + 2) = (Q - 1) / Q ^ 2 := by
        rw [hn4]
        exact hodd (n / 2 + 1)
      rw [hA, hB]
