import Mathlib
import Conjectures.Goldbach.R32A0TwoComplement.OddHalf
import Conjectures.Goldbach.R32A0TwoComplement.ImpliesGoldbach

/-!
# The remaining gap for `L-goldbach-r32-a0-two-complement`

The frozen target is

```
T : ∀ n : ℕ,
  (¬ ∃ a b : ℕ, (a = 0 ∨ a.Prime) ∧ (b = 0 ∨ b.Prime) ∧ a + b = n) ↔
  (n = 1 ∨ (Odd n ∧ 27 ≤ n ∧ ¬ n.Prime ∧ ¬ (n - 2).Prime))
```

`OddHalf.lean` proves the whole odd half.  `ImpliesGoldbach.lean` proves
`T ↔ BinaryGoldbach`, so the *only* thing left is the even half, which is
literally the binary Goldbach conjecture.

This file states that remaining piece explicitly, with no placeholder: it is the
conjecture, not a weakened goal.
-/

namespace Conjectures.Goldbach.R32A0TwoComplement

/--
**The remaining gap.**  For every even `n ≥ 4`, `n` is a sum of two elements of
`A₀ = {0} ∪ {primes}` — equivalently, `n` is a sum of two primes.

This is *exactly* the binary Goldbach conjecture; `ImpliesGoldbach.lean` shows it is
equivalent to the frozen target `T`.
-/
def RemainingEvenHalf : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∃ a b : ℕ, (a = 0 ∨ Nat.Prime a) ∧ (b = 0 ∨ Nat.Prime b) ∧ a + b = n

/-- The remaining gap is the binary Goldbach conjecture, in `A₀`-form. -/
theorem remaining_even_half_iff_binary_goldbach :
    RemainingEvenHalf ↔ BinaryGoldbach := by
  constructor
  · intro h N h4 hEven
    rcases h N hEven h4 with ⟨a, b, ⟨ha, ⟨hb, hab⟩⟩⟩
    rcases ha with ha0 | hap
    · exfalso
      have hbN : N = b := by omega
      rcases hb with hb0 | hbp
      · omega
      · have hEvenB : Even b := by rw [← hbN]; exact hEven
        have hb2 : b = 2 := hbp.even_iff.mp hEvenB
        omega
    · rcases hb with hb0 | hbp
      · exfalso
        have haN : N = a := by omega
        have hEvenA : Even a := by rw [← haN]; exact hEven
        have ha2 : a = 2 := hap.even_iff.mp hEvenA
        omega
      · exact ⟨a, b, hap, hbp, hab⟩
  · intro h n hEven h4
    obtain ⟨p, q, ⟨hp, ⟨hq, hpq⟩⟩⟩ := h n h4 hEven
    exact ⟨p, q, Or.inr hp, Or.inr hq, hpq⟩

/--
**Odd half, restated as a standalone theorem.**  For odd `n`, the frozen target's
left-hand side is equivalent to "`n` is neither prime nor one more than a prime",
and the right-hand side adds the cutoff `n = 1` or `n ≥ 27`.
-/
theorem odd_half_of_frozen_target {n : ℕ} (hn : Odd n) :
    (¬ ∃ a b : ℕ, (a = 0 ∨ Nat.Prime a) ∧ (b = 0 ∨ Nat.Prime b) ∧ a + b = n) ↔
      (n = 1 ∨ (Odd n ∧ 27 ≤ n ∧ ¬ Nat.Prime n ∧ ¬ Nat.Prime (n - 2))) :=
  odd_half hn

end Conjectures.Goldbach.R32A0TwoComplement

/-! ### Axiom audit -/

#print axioms Conjectures.Goldbach.R32A0TwoComplement.remaining_even_half_iff_binary_goldbach
#print axioms Conjectures.Goldbach.R32A0TwoComplement.odd_half_of_frozen_target
