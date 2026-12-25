import Mathlib

/-! Divisors of products of powers of pairwise non-dividing primes. -/

namespace CDB

variable {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R] [DecompositionMonoid R]

theorem dvd_pow_mul (p Y : R) (hp : Prime p) :
    ∀ (a : ℕ) (x : R), x ∣ p ^ a * Y → ∃ i ≤ a, ∃ x', x = p ^ i * x' ∧ x' ∣ Y := by
  intro a
  induction a with
  | zero => intro x hx; exact ⟨0, le_rfl, x, by simp, by simpa using hx⟩
  | succ a ih =>
    intro x hx
    by_cases h : p ∣ x
    · obtain ⟨x1, rfl⟩ := h
      have h1 : x1 ∣ p ^ a * Y := by
        rw [pow_succ', mul_assoc] at hx
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hx
      obtain ⟨i, hi, x', rfl, h'⟩ := ih x1 h1
      exact ⟨i + 1, by omega, x', by rw [pow_succ', mul_assoc], h'⟩
    · have hr : IsRelPrime x (p ^ (a + 1)) :=
        ((hp.irreducible.isRelPrime_iff_not_dvd).mpr h).symm.pow_right
      exact ⟨0, by omega, x, by simp, hr.dvd_of_dvd_mul_left hx⟩

theorem dvd_prod_primes : ∀ (n : ℕ) (p : Fin n → R), (∀ j, Prime (p j)) →
    ∀ (a : Fin n → ℕ) (x : R), x ∣ ∏ j, p j ^ a j →
    ∃ b : Fin n → ℕ, (∀ j, b j ≤ a j) ∧ Associated x (∏ j, p j ^ b j) := by
  intro n
  induction n with
  | zero =>
    intro p _ a x hx
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hx ⊢
    exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hx)
  | succ n ih =>
    intro p hp a x hx
    rw [Fin.prod_univ_succ] at hx
    obtain ⟨i, hi, x', rfl, h'⟩ := dvd_pow_mul (p 0) _ (hp 0) (a 0) x hx
    obtain ⟨b, hb, hass⟩ := ih (fun j => p j.succ) (fun j => hp _) (fun j => a j.succ) x' h'
    refine ⟨Fin.cons i b, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hi
      · simpa using hb j
    · rw [Fin.prod_univ_succ]
      simpa using hass.mul_left (p 0 ^ i)

end CDB
