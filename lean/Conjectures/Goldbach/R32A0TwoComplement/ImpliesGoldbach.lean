import Mathlib
import Conjectures.Goldbach.R32A0TwoComplement.OddHalf

/-!
# The frozen target of `L-goldbach-r32-a0-two-complement` is equivalent to binary Goldbach

The frozen target of the task is

```
T : ∀ n : ℕ,
  (¬ ∃ a b : ℕ, (a = 0 ∨ a.Prime) ∧ (b = 0 ∨ b.Prime) ∧ a + b = n) ↔
  (n = 1 ∨ (Odd n ∧ 27 ≤ n ∧ ¬ n.Prime ∧ ¬ (n - 2).Prime))
```

with `A₀ = {0} ∪ {primes}`.

* `target_implies_binary_goldbach` proves `T → C` where `C` is binary Goldbach
  (every even `N ≥ 4` is a sum of two primes).  This is the reduction required in
  order to stop the task on the grounds that the frozen target settles a famous
  open conjecture.
* `binary_goldbach_implies_target` proves `C → T`, so `T` is *equivalent* to
  binary Goldbach: the odd half (proved in `OddHalf.lean`) is elementary, and the
  even half is exactly Goldbach.
-/

namespace Conjectures.Goldbach.R32A0TwoComplement

/-- The frozen target of `L-goldbach-r32-a0-two-complement`. -/
def R32A0TwoComplementTarget : Prop :=
  ∀ n : ℕ,
    (¬ ∃ a b : ℕ, (a = 0 ∨ Nat.Prime a) ∧ (b = 0 ∨ Nat.Prime b) ∧ a + b = n) ↔
      (n = 1 ∨ (Odd n ∧ 27 ≤ n ∧ ¬ Nat.Prime n ∧ ¬ Nat.Prime (n - 2)))

/-- Binary Goldbach: every even integer `N ≥ 4` is a sum of two primes. -/
def BinaryGoldbach : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N

/--
**The frozen target implies binary Goldbach.**

For even `N ≥ 4` the right-hand side of the frozen biconditional is false, so the
left-hand side is false as well: `N ∈ A₀ + A₀`.  Since `N` is even, either both
summands are odd primes, or one of them is the even element `0`/`2` of `A₀`.  The
case `N = 0 + N` would make `N` itself prime, impossible for even `N ≥ 4`; the
case `N = 2 + (N - 2)` is already a Goldbach representation.
-/
theorem target_implies_binary_goldbach (hT : R32A0TwoComplementTarget) : BinaryGoldbach := by
  intro N h4 hEven
  have hN := hT N
  have hRHS : ¬ (N = 1 ∨ (Odd N ∧ 27 ≤ N ∧ ¬ Nat.Prime N ∧ ¬ Nat.Prime (N - 2))) := by
    intro h
    rcases h with h1 | h2
    · omega
    · exact (Nat.not_odd_iff_even.mpr hEven) h2.1
  have hex : ∃ a b : ℕ, (a = 0 ∨ Nat.Prime a) ∧ (b = 0 ∨ Nat.Prime b) ∧ a + b = N := by
    by_contra h
    exact hRHS (hN.mp h)
  rcases hex with ⟨a, b, ha, hb, hab⟩
  rcases ha with ha0 | hap
  · -- `a = 0`: then `b = N` is prime, so `N` is an even prime, i.e. `N = 2`.
    exfalso
    have hbN : N = b := by omega
    rcases hb with hb0 | hbp
    · omega
    · have hEvenB : Even b := by rw [← hbN]; exact hEven
      have hb2 : b = 2 := hbp.even_iff.mp hEvenB
      omega
  · rcases hb with hb0 | hbp
    · -- `b = 0`: symmetric, `a = N` is an even prime, i.e. `N = 2`.
      exfalso
      have haN : N = a := by omega
      have hEvenA : Even a := by rw [← haN]; exact hEven
      have ha2 : a = 2 := hap.even_iff.mp hEvenA
      omega
    · exact ⟨a, b, hap, hbp, hab⟩

/--
**Binary Goldbach implies the frozen target.**

For odd `n` this is exactly `odd_half`.  For even `n`, `n ∈ A₀ + A₀` always holds
(`0 + 0`, `0 + 2`, or a Goldbach representation), so the left-hand side of the frozen
biconditional is false, as it must be.
-/
theorem binary_goldbach_implies_target (hG : BinaryGoldbach) : R32A0TwoComplementTarget := by
  intro n
  constructor
  · intro hnot
    rcases Nat.even_or_odd n with hEven | hOdd
    · -- `n` is even, so `n ∈ A₀ + A₀`, contradicting `hnot`.
      exfalso
      have hEven' : Even n := hEven
      obtain ⟨k, hk⟩ := hEven'
      rcases Nat.lt_trichotomy n 4 with hlt | heq | hgt
      · by_cases h0 : n = 0
        · subst h0
          exact hnot ⟨0, 0, Or.inl rfl, Or.inl rfl, rfl⟩
        · have hn2 : n = 2 := by omega
          subst hn2
          exact hnot ⟨0, 2, Or.inl rfl, Or.inr Nat.prime_two, rfl⟩
      · subst heq
        exact hnot ⟨2, 2, Or.inr Nat.prime_two, Or.inr Nat.prime_two, rfl⟩
      · obtain ⟨p, q, hp, hq, hpq⟩ := hG n (by omega) hEven
        exact hnot ⟨p, q, Or.inr hp, Or.inr hq, hpq⟩
    · exact (odd_half hOdd).mp hnot
  · intro hnot
    rcases Nat.even_or_odd n with hEven | hOdd
    · -- `n` is even, so the right-hand side of the frozen biconditional is false.
      exfalso
      have hEven' : Even n := hEven
      obtain ⟨k, hk⟩ := hEven'
      rcases hnot with h1 | h2
      · omega
      · exact (Nat.not_odd_iff_even.mpr hEven) h2.1
    · exact (odd_half hOdd).mpr hnot

/-- The frozen target of `L-goldbach-r32-a0-two-complement` is equivalent to binary Goldbach. -/
theorem target_iff_binary_goldbach :
    R32A0TwoComplementTarget ↔ BinaryGoldbach :=
  ⟨target_implies_binary_goldbach, binary_goldbach_implies_target⟩

end Conjectures.Goldbach.R32A0TwoComplement

/-! ### Axiom audit

Only the three standard Lean/Mathlib axioms may appear: `propext`, `Classical.choice`,
`Quot.sound`.  No `sorry`, no extra hypotheses, no circular dependency on the task's
entry point. -/

#print axioms Conjectures.Goldbach.R32A0TwoComplement.target_implies_binary_goldbach
#print axioms Conjectures.Goldbach.R32A0TwoComplement.binary_goldbach_implies_target
#print axioms Conjectures.Goldbach.R32A0TwoComplement.target_iff_binary_goldbach
