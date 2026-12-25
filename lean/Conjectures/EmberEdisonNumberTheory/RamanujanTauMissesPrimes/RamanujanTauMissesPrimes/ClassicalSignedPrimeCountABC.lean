import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalSignedPrimeCount
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalABCLowerBound
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalDeligne
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.AbcBridge

namespace RamanujanTauMissesPrimes

theorem classical_prime_value_count_of_abc (habc : ABC) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ < X →
      ((classicalPrimeValueSet X).ncard : ℝ) ≤ C * X ^ ((1 : ℝ) / 2) := by
  obtain ⟨c, hc, hGood⟩ := tau_pow_abc_lower_bound habc tau_deligne_sq
  exact classical_prime_value_count_of_lower_bound habc (lt_min hc zero_lt_one)
    (classical_higher_prime_power_lower_bound hc hGood)

/-- The unconditional definition of the value set agrees with the upstream
`S_set` whenever the structure's coefficients are the classical coefficients. -/
theorem classicalPrimeValueSet_eq_S_set (R : RamanujanTau)
    (hR : ∀ n : ℕ+, R.τ n = tau (n : ℕ)) (X : ℝ) :
    classicalPrimeValueSet X = S_set R X := by
  ext q
  constructor
  · rintro ⟨hq, hqX, n, hn, hvalue⟩
    refine ⟨hq, hqX, ⟨n, hn⟩, ?_⟩
    change (R.τ (⟨n, hn⟩ : ℕ+)).natAbs = q
    rw [hR (⟨n, hn⟩ : ℕ+)]
    exact hvalue
  · rintro ⟨hq, hqX, n, hvalue⟩
    exact ⟨hq, hqX, (n : ℕ), n.pos, by simpa only [hR] using hvalue⟩

/-- The bound at the exponent of the upstream counting theorem. -/
theorem classical_prime_value_count_thirteen_over_twenty_two (habc : ABC) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ < X →
      ((classicalPrimeValueSet X).ncard : ℝ) ≤ C * X ^ ((13 : ℝ) / 22) := by
  obtain ⟨C, hC, X₀, hX₀, hBound⟩ := classical_prime_value_count_of_abc habc
  refine ⟨C, hC, max X₀ 1, hX₀.trans_le (le_max_left _ _), ?_⟩
  intro X hX
  have hThreshold : X₀ < X := lt_of_le_of_lt (le_max_left _ _) hX
  have hOne : (1 : ℝ) ≤ X := (lt_of_le_of_lt (le_max_right _ _) hX).le
  exact (hBound X hThreshold).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)) hC.le)

/-- The site's B01 theorem gives the classical prime-value bound directly. -/
theorem classical_prime_value_count_of_B01 :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ < X →
      ((classicalPrimeValueSet X).ncard : ℝ) ≤ C * X ^ ((1 : ℝ) / 2) :=
  classical_prime_value_count_of_abc abc_of_B01

end RamanujanTauMissesPrimes

#print axioms RamanujanTauMissesPrimes.classical_prime_value_count_of_abc
#print axioms RamanujanTauMissesPrimes.classicalPrimeValueSet_eq_S_set
#print axioms RamanujanTauMissesPrimes.classical_prime_value_count_thirteen_over_twenty_two
#print axioms RamanujanTauMissesPrimes.classical_prime_value_count_of_B01
