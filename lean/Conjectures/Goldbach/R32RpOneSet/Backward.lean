import Mathlib

/-!
# The backward direction of `L-goldbach-r32-rp-one-set`

`L-goldbach-r32-a0-two-complement` declares `depends_on = [L-goldbach-r32-rp-one-set]`, whose
frozen target is

```
∀ n : ℕ, Even n →
  (rP n = 1 ↔ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 12)
```

where `rP n` counts the unordered representations of `n` as a sum of two primes.

This file discharges the **backward** direction in full, as a finite computation:

* `rP_four`, `rP_six`, `rP_eight`, `rP_twelve` — the four values, by `decide`;
* `backward` — `n ∈ {4, 6, 8, 12} → rP n = 1`.

The **forward** direction (`rP n = 1 → n ∈ {4,6,8,12}`, i.e. "every even `n ≥ 14` has at least
two prime representations") is strictly stronger than binary Goldbach and is left open.
-/

namespace Conjectures.Goldbach.R32RpOneSet

/-- `rP n` counts the unordered representations of `n` as a sum of two primes. -/
def rP (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ =>
    x.1 ≤ x.2 ∧ x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 = n)).card

theorem rP_four : rP 4 = 1 := by decide

theorem rP_six : rP 6 = 1 := by decide

theorem rP_eight : rP 8 = 1 := by decide

theorem rP_twelve : rP 12 = 1 := by decide

/--
**The backward direction of `L-goldbach-r32-rp-one-set`.**

`4 = 2 + 2`, `6 = 3 + 3`, `8 = 3 + 5` and `12 = 5 + 7` are the unique unordered prime
representations of `4`, `6`, `8` and `12`.
-/
theorem backward {n : ℕ} (h : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 12) : rP n = 1 := by
  rcases h with h | h | h | h
  · subst h; exact rP_four
  · subst h; exact rP_six
  · subst h; exact rP_eight
  · subst h; exact rP_twelve

end Conjectures.Goldbach.R32RpOneSet

/-! ### Axiom audit -/

#print axioms Conjectures.Goldbach.R32RpOneSet.rP_four
#print axioms Conjectures.Goldbach.R32RpOneSet.rP_six
#print axioms Conjectures.Goldbach.R32RpOneSet.rP_eight
#print axioms Conjectures.Goldbach.R32RpOneSet.rP_twelve
#print axioms Conjectures.Goldbach.R32RpOneSet.backward
