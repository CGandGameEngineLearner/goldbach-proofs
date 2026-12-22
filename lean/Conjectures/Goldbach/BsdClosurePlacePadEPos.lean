import Mathlib

namespace Conjectures.Goldbach

theorem BsdClosurePlacePadEPos :
    (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes), 0 < (Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K)) := by
  classical
  intro K _ _ _ p
  have hprime : (Ideal.span {(p.val : ℤ)} : Ideal ℤ).IsPrime := by
    rw [Ideal.span_singleton_prime (by exact_mod_cast p.property.ne_zero)]
    exact Nat.prime_iff_prime_int.mp p.property
  let : MulSemiringAction Gal(K/ℚ) (NumberField.RingOfIntegers K) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ K (NumberField.RingOfIntegers K)
  have : IsGaloisGroup Gal(K/ℚ) ℤ (NumberField.RingOfIntegers K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (NumberField.RingOfIntegers K) ℚ K
  exact Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero
    (p := (Ideal.span {(p.val : ℤ)} : Ideal ℤ)) Gal(K/ℚ))

end Conjectures.Goldbach
