import Mathlib

/-!
# Cut `L-goldbach-cut-14cd2a198754af23db1179ef`

Premise 2/2 of `L-goldbach-cut-12d3c02167c2602dbf388c6e`: a prime is never twice a sixth power
of an even-sized base, i.e. `x2 + x2 ≠ 2 * x1 ^ 6` for a prime `x2` and `2 ≤ x1`.

Indeed `x2 + x2 = 2 * x1 ^ 6` forces `x2 = x1 ^ 6`, and `x1 ^ 6 = x1 ^ 3 * x1 ^ 3` with
`1 < x1 ^ 3` (because `2 ≤ x1`), so `x1 ^ 6` is a product of two factors different from `1`
and therefore composite (`Nat.not_prime_mul`).

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task14cd2a198754af23db1179ef_aux

/-- A sixth power with base `≥ 2` is not prime. -/
private lemma not_prime_pow_six (x1 : ℕ) (hx1 : (2 : ℕ) ≤ x1) : ¬ Nat.Prime (x1 ^ (6 : ℕ)) := by
  have h3 : 1 < x1 ^ (3 : ℕ) := by
    have hpow : (2 : ℕ) ^ (3 : ℕ) ≤ x1 ^ (3 : ℕ) := Nat.pow_le_pow_left hx1 3
    omega
  have hfac : x1 ^ (6 : ℕ) = x1 ^ (3 : ℕ) * x1 ^ (3 : ℕ) := by ring
  rw [hfac]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- Doubling is cancellable in `ℕ`. -/
private lemma half_of_double {a b : ℕ} (h : a + a = (2 : ℕ) * b) : a = b := by
  have hmul : (2 : ℕ) * a = (2 : ℕ) * b := by omega
  omega

end Conjectures.Cuts.Task14cd2a198754af23db1179ef_aux

theorem Conjectures.Cuts.Task14cd2a198754af23db1179ef :
∀ (x1 x2 : ℕ), (2 : ℕ) ≤ x1 → Nat.Prime x2 → x2 + x2 ≠ (2 : ℕ) * x1 ^ (6 : ℕ) := by
  intro x1 x2 hx1 hp h
  have hx : x2 = x1 ^ (6 : ℕ) :=
    Conjectures.Cuts.Task14cd2a198754af23db1179ef_aux.half_of_double h
  rw [hx] at hp
  exact Conjectures.Cuts.Task14cd2a198754af23db1179ef_aux.not_prime_pow_six x1 hx1 hp
