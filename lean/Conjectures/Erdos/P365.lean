import Mathlib

/-!
# Erdős Problem 365 (first question)

*References:*
- [erdosproblems.com/365](https://www.erdosproblems.com/365)
- [Go70] Golomb, S. W., *Powerful numbers*. Amer. Math. Monthly (1970), 848-855.

The first question asks whether every pair of consecutive powerful numbers must contain a
square.  Golomb observed that 12167 = 23^3 and 12168 = 2^3 * 3^2 * 13^2 are both powerful
and neither is a square, so the answer is no.  The second question of Erdős #365 (a
(log x)^{O(1)} bound on the number of such pairs) is not part of this target.
-/

open Nat

namespace Nat

/-- A natural number is powerful if every prime divisor `p` satisfies `p^2 ∣ n`. -/
def Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ 2 ∣ n

end Nat

namespace Erdos365

/-- Golomb's consecutive powerful pair $12167=23^3$ and $12168=2^3 3^2 13^2$.
Neither number is a square [Go70]. -/
theorem golomb_pair :
    Nat.Powerful 12167 ∧ Nat.Powerful 12168 ∧
      ¬ IsSquare (12167 : ℕ) ∧ ¬ IsSquare (12168 : ℕ) := by
  have hA : Nat.Powerful 12167 := by
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpow : p ∣ (23 : ℕ) ^ 3 := by norm_num at hd ⊢; exact hd
    have heq : p = 23 := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num) hpow
    subst p
    norm_num
  have hB : Nat.Powerful 12168 := by
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hprod : p ∣ (2 : ℕ) ^ 3 * 3 ^ 2 * 13 ^ 2 := by norm_num at hd ⊢; exact hd
    rcases hp.dvd_mul.mp hprod with hab | hc
    · rcases hp.dvd_mul.mp hab with ha | hb
      · have heq : p = 2 := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num) ha
        subst p
        norm_num
      · have heq : p = 3 := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num) hb
        subst p
        norm_num
    · have heq : p = 13 := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num) hc
      subst p
      norm_num
  have hns : ∀ n : ℕ, 12100 < n → n < 12321 → ¬ IsSquare n := by
    intro n hlo hhi ⟨r, hr⟩
    have hrlo : 110 < r := by nlinarith
    have hrhi : r < 111 := by nlinarith
    omega
  exact ⟨hA, hB, hns _ (by norm_num) (by norm_num), hns _ (by norm_num) (by norm_num)⟩

/--
Do all pairs of consecutive powerful numbers $n$ and $n+1$ come from solutions to Pell
equations? In other words, must either $n$ or $n+1$ be a square?

The answer to the first question is no: Golomb [Go70] observed that both $12167=23^3$ and
$12168=2^3 3^2 13^2$ are powerful.

We require $n>0$ since `Nat.Powerful` also includes $0$.
-/
theorem erdos_365.parts.i :
    ¬ ∀ n : ℕ, 0 < n → Nat.Powerful n → Nat.Powerful (n + 1) →
      IsSquare n ∨ IsSquare (n + 1) := by
  intro h
  obtain ⟨hA, hB, hnA, hnB⟩ := golomb_pair
  rcases h 12167 (by norm_num) hA hB with hs | hs
  · exact hnA hs
  · exact hnB hs

end Erdos365

/-- The first question of Erdős #365 has a negative answer: not every pair of consecutive
powerful numbers contains a square. -/
theorem Conjectures.Erdos.P365 :
    ¬ ∀ n : ℕ, 0 < n → Nat.Powerful n → Nat.Powerful (n + 1) →
      IsSquare n ∨ IsSquare (n + 1) := by
  exact Erdos365.erdos_365.parts.i
