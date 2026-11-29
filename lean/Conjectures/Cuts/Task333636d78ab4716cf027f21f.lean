import Mathlib

namespace Conjectures.Cuts.Task333636d78ab4716cf027f21f_aux

/-- Every divisor of `x4 ^ 2 + 1` passes the threshold filter, given the hypothesis. -/
theorem filter_eq_divisors {x1 x4 : ℕ}
    (h : ∀ x3 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), ∀ (x5 : ℕ), Nat.Prime x5 →
      x5 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) → x5 ^ (1000 : ℕ) ≤ x3 ^ (1323 : ℕ))
    (hx4 : x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1)) :
    ((x4 ^ (2 : ℕ) + (1 : ℕ)).divisors).filter
      (fun x5 => x5 ^ (1000 : ℕ) ≤ ((2 : ℕ) * x1) ^ (1323 : ℕ) ∨ ¬Nat.Prime x5) =
      (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors := by
  apply Finset.filter_eq_self.mpr
  intro x5 hx5
  by_cases hp : Nat.Prime x5
  · left
    have hdvd : x5 ∣ x4 ^ (2 : ℕ) + (1 : ℕ) := Nat.dvd_of_mem_divisors hx5
    have h1 : x5 ^ (1000 : ℕ) ≤ x4 ^ (1323 : ℕ) := h x4 hx4 x5 hp hdvd
    have h2 : x4 ≤ (2 : ℕ) * x1 := (Finset.mem_Ioc.mp hx4).2
    exact le_trans h1 (Nat.pow_le_pow_left h2 1323)
  · exact Or.inr hp

end Conjectures.Cuts.Task333636d78ab4716cf027f21f_aux

theorem Conjectures.Cuts.Task333636d78ab4716cf027f21f :
    ∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → (∀ x3 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), ∀ (x5 : ℕ), Nat.Prime x5 → x5 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) → x5 ^ (1000 : ℕ) ≤ x3 ^ (1323 : ℕ)) → ∑ x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), Real.log ↑(x4 ^ (2 : ℕ) + (1 : ℕ)) ≤ ∑ x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors with x5 ^ (1000 : ℕ) ≤ ((2 : ℕ) * x1) ^ (1323 : ℕ) ∨ ¬Nat.Prime x5, ArithmeticFunction.vonMangoldt x5 := by
  intro x1 _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro x4 hx4
  rw [← ArithmeticFunction.vonMangoldt_sum (n := x4 ^ (2 : ℕ) + (1 : ℕ))]
  rw [Conjectures.Cuts.Task333636d78ab4716cf027f21f_aux.filter_eq_divisors h hx4]
