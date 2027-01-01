import Mathlib

/-!
# The odd half of `Conjectures.Goldbach.R32A0TwoComplement`

The frozen target of `L-goldbach-r32-a0-two-complement` is

```
∀ n : ℕ,
  (¬ ∃ a b : ℕ, (a = 0 ∨ a.Prime) ∧ (b = 0 ∨ b.Prime) ∧ a + b = n) ↔
  (n = 1 ∨ (Odd n ∧ 27 ≤ n ∧ ¬ n.Prime ∧ ¬ (n - 2).Prime))
```

i.e. a description of the complement of `A₀ + A₀` for `A₀ = {0} ∪ {primes}`.

This file discharges the **entire odd half** of that biconditional:

* `even_odd_sum` — if `a + b` is odd, exactly one of `a`, `b` is even;
* `odd_sumset_charact` — for odd `n`, `n ∈ A₀ + A₀` iff `n` is prime or `n - 2` is prime;
* `small_odd_has_representation` — for odd `3 ≤ n ≤ 25`, `n` or `n - 2` is prime
  (a finite check over the twelve odd numbers `3, 5, …, 25`);
* `odd_half` — the odd half of the frozen biconditional itself.

The even half of the frozen target is *exactly* the binary Goldbach conjecture:
for even `n ≥ 4`, `n ∈ A₀ + A₀` iff `n` is a sum of two primes.  That half is
treated in `ImpliesGoldbach.lean`.
-/

namespace Conjectures.Goldbach.R32A0TwoComplement

/-- An even element of `A₀ = {0} ∪ {primes}` is either `0` or `2`. -/
theorem even_memA0 {x : ℕ} (hx : Even x) (hm : x = 0 ∨ Nat.Prime x) :
    x = 0 ∨ x = 2 := by
  rcases hm with h | h
  · exact Or.inl h
  · exact Or.inr (h.even_iff.mp hx)

/-- An odd element of `A₀ = {0} ∪ {primes}` is a prime. -/
theorem odd_memA0 {x : ℕ} (hx : Odd x) (hm : x = 0 ∨ Nat.Prime x) : Nat.Prime x := by
  rcases hm with h | h
  · exfalso
    obtain ⟨k, hk⟩ := hx
    omega
  · exact h

/-- If `a + b` is odd, exactly one of `a`, `b` is even. -/
theorem even_odd_sum {a b : ℕ} (h : Odd (a + b)) :
    (Even a ∧ Odd b) ∨ (Odd a ∧ Even b) := by
  rcases Nat.even_or_odd a with hae | hao
  · rcases Nat.even_or_odd b with hbe | hbo
    · exfalso
      exact (Nat.not_even_iff_odd.mpr h) (hae.add hbe)
    · exact Or.inl ⟨hae, hbo⟩
  · rcases Nat.even_or_odd b with hbe | hbo
    · exact Or.inr ⟨hao, hbe⟩
    · exfalso
      have hne : ¬ Even a := Nat.not_even_iff_odd.mpr hao
      have hnb : ¬ Even b := Nat.not_even_iff_odd.mpr hbo
      exact (Nat.not_even_iff_odd.mpr h)
        (Nat.even_add.mpr ⟨fun h' => (hne h').elim, fun h' => (hnb h').elim⟩)

/--
For odd `n`, the number `n` lies in `A₀ + A₀` exactly when `n` itself is prime or
`n - 2` is prime.

Indeed, `n` is odd, so in any decomposition `n = a + b` with `a, b ∈ A₀` exactly one of
`a, b` is even; the even one is `0` or `2`, and the odd one is a prime.
-/
theorem odd_sumset_charact {n : ℕ} (hn : Odd n) :
    (∃ a b : ℕ, (a = 0 ∨ Nat.Prime a) ∧ (b = 0 ∨ Nat.Prime b) ∧ a + b = n) ↔
      (Nat.Prime n ∨ Nat.Prime (n - 2)) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hsumOdd : Odd (a + b) := by rw [hab]; exact hn
    rcases even_odd_sum hsumOdd with ⟨hae, hbo⟩ | ⟨hao, hbe⟩
    · rcases even_memA0 hae ha with ha0 | ha2
      · refine Or.inl ?_
        have hbn : b = n := by omega
        simpa [hbn] using (odd_memA0 hbo hb)
      · refine Or.inr ?_
        have hbn : b = n - 2 := by omega
        simpa [hbn] using (odd_memA0 hbo hb)
    · rcases even_memA0 hbe hb with hb0 | hb2
      · refine Or.inl ?_
        have han : a = n := by omega
        simpa [han] using (odd_memA0 hao ha)
      · refine Or.inr ?_
        have han : a = n - 2 := by omega
        simpa [han] using (odd_memA0 hao ha)
  · rintro (h | h)
    · refine ⟨0, n, Or.inl rfl, Or.inr h, ?_⟩
      omega
    · have hle : 2 ≤ n - 2 := h.two_le
      refine ⟨2, n - 2, Or.inr Nat.prime_two, Or.inr h, ?_⟩
      omega

/--
For every odd `n` with `3 ≤ n ≤ 25`, either `n` or `n - 2` is prime.

This is the finite check that turns the general characterisation into the frozen
threshold `27`: the twelve odd numbers `3, 5, …, 25` all are a prime or one more
than a prime.
-/
theorem small_odd_has_representation {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (h25 : n ≤ 25) :
    Nat.Prime n ∨ Nat.Prime (n - 2) := by
  obtain ⟨k, hk⟩ := hn
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hkzero : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hkzero
    omega
  have hk12 : k ≤ 12 := by omega
  subst hk
  interval_cases k <;> decide

/--
The **odd half** of the frozen target of `L-goldbach-r32-a0-two-complement`.

For odd `n`, `n ∉ A₀ + A₀` iff `n = 1` or (`n ≥ 27` and neither `n` nor `n - 2` is prime).
-/
theorem odd_half {n : ℕ} (hn : Odd n) :
    (¬ ∃ a b : ℕ, (a = 0 ∨ Nat.Prime a) ∧ (b = 0 ∨ Nat.Prime b) ∧ a + b = n) ↔
      (n = 1 ∨ (Odd n ∧ 27 ≤ n ∧ ¬ Nat.Prime n ∧ ¬ Nat.Prime (n - 2))) := by
  have hQ : (¬ ∃ a b : ℕ, (a = 0 ∨ Nat.Prime a) ∧ (b = 0 ∨ Nat.Prime b) ∧ a + b = n) ↔
      (¬ Nat.Prime n ∧ ¬ Nat.Prime (n - 2)) := by
    rw [odd_sumset_charact hn, not_or]
  constructor
  · intro h
    have hq : ¬ Nat.Prime n ∧ ¬ Nat.Prime (n - 2) := hQ.mp h
    by_cases h1 : n = 1
    · exact Or.inl h1
    · right
      refine ⟨hn, ?_, hq.1, hq.2⟩
      by_contra h27
      have hlt : n < 27 := Nat.lt_of_not_ge h27
      obtain ⟨k, hk⟩ := hn
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hkzero : k = 0 := Nat.eq_zero_of_not_pos hk0
        subst hkzero
        exact h1 hk
      have h25' : n ≤ 25 := by omega
      rcases small_odd_has_representation ⟨k, hk⟩ (by omega) h25' with hp | hp
      · exact hq.1 hp
      · exact hq.2 hp
  · intro h
    rcases h with h1 | h2
    · subst h1
      intro hex
      rcases hex with ⟨a, b, ha, hb, hab⟩
      have ha1 : a ≤ 1 := by omega
      rcases Nat.lt_or_eq_of_le ha1 with hlt | heq
      · -- `a < 1`, so `a = 0` and `b = 1`
        have ha0 : a = 0 := by omega
        have hbeq : b = 1 := by omega
        rcases hb with hb0 | hbp
        · exact absurd hb0 (by omega)
        · rw [hbeq] at hbp
          exact absurd hbp Nat.not_prime_one
      · -- `a = 1`, so `b = 0`
        have haeq : a = 1 := heq
        have hbeq : b = 0 := by omega
        rcases ha with ha0' | hap
        · exact absurd ha0' (by omega)
        · rw [haeq] at hap
          exact absurd hap Nat.not_prime_one
    · exact hQ.mpr ⟨h2.2.2.1, h2.2.2.2⟩

end Conjectures.Goldbach.R32A0TwoComplement

/-! ### Axiom audit

Only the three standard Lean/Mathlib axioms may appear: `propext`, `Classical.choice`,
`Quot.sound`.  No `sorry`, no extra hypotheses, no circular dependency. -/

#print axioms Conjectures.Goldbach.R32A0TwoComplement.odd_sumset_charact
#print axioms Conjectures.Goldbach.R32A0TwoComplement.small_odd_has_representation
#print axioms Conjectures.Goldbach.R32A0TwoComplement.odd_half
