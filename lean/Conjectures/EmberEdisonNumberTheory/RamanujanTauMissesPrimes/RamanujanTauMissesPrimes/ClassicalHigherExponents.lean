import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalPrimePowers
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.solution

namespace RamanujanTauMissesPrimes

def classicalHigherPrimePowerValues (X : ℝ) : Set ℕ :=
  {q | q.Prime ∧ (q : ℝ) ≤ X ∧ ∃ p : ℕ+, (p : ℕ).Prime ∧ ∃ k : ℕ, 3 ≤ k ∧
    (tau ((p : ℕ) ^ (2 * k))).natAbs = q}

/-- A uniform bound for primes not dividing tau(p) extends to every prime at
even exponents at least six. -/
theorem classical_higher_prime_power_lower_bound {c : ℝ} (hc : 0 < c)
    (hGood : ∀ p m : ℕ, p.Prime → ¬ ((p : ℤ) ∣ tau p) →
      c * (p : ℝ) ^ (11 * ((m : ℝ) + 1) / 4 - 12) ≤ |(tau (p ^ m) : ℝ)|) :
    ∀ p k : ℕ, p.Prime → 3 ≤ k →
      min c 1 * (p : ℝ) ^ (2 * k) ≤ |(tau (p ^ (2 * k)) : ℝ)| := by
  intro p k hp hk
  by_cases hdiv : (p : ℤ) ∣ tau p
  · have h : p ^ (2 * k) ≤ (tau (p ^ (2 * k))).natAbs := by
      rcases hp.eq_two_or_odd' with rfl | ho
      · exact (Nat.pow_le_pow_left (by decide : 2 ≤ 8) _).trans (eight_pow_le_tau_two_pow_natAbs _)
      · exact pow_le_tau_even_pow_natAbs_of_dvd hp ho hdiv k
    have hReal : (p : ℝ) ^ (2 * k) ≤ |(tau (p ^ (2 * k)) : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h
    exact (mul_le_of_le_one_left (by positivity) (min_le_right _ _)).trans hReal
  · have hExponent : (((2 * k : ℕ) : ℝ)) ≤ 11 * (((2 * k : ℕ) : ℝ) + 1) / 4 - 12 := by
      have hkReal : (3 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    have hBase : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hPower : (p : ℝ) ^ (2 * k) ≤ (p : ℝ) ^ (11 * (((2 * k : ℕ) : ℝ) + 1) / 4 - 12) := by
      rw [← Real.rpow_natCast _ (2 * k)]
      exact Real.rpow_le_rpow_of_exponent_le hBase hExponent
    exact ((mul_le_mul_of_nonneg_right (min_le_left c 1) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hPower hc.le)).trans (hGood p (2 * k) hp hdiv)

/-- Count by the square root of the input index, without counting prime and
exponent separately. -/
theorem classical_higher_prime_value_count {c : ℝ} (hc : 0 < c)
    (hLower : ∀ p k : ℕ, p.Prime → 3 ≤ k →
      c * (p : ℝ) ^ (2 * k) ≤ |(tau (p ^ (2 * k)) : ℝ)|) (X : ℝ) :
    ((classicalHigherPrimePowerValues X).ncard : ℝ) ≤ Real.sqrt (X / c) := by
  let B := Real.sqrt (X / c)
  let A : Set ℕ+ := {n | (n : ℝ) ≤ B}
  let value : ℕ+ → ℕ := fun n => (tau ((n : ℕ) ^ 2)).natAbs
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hFinite : A.Finite := pnat_bounded_finite B
  have hSub : classicalHigherPrimePowerValues X ⊆ value '' A := by
    rintro q ⟨_, hqX, p, hp, k, hk, hq⟩
    let n : ℕ+ := ⟨(p : ℕ) ^ k, pow_pos hp.pos k⟩
    have heq : (n : ℕ) ^ 2 = (p : ℕ) ^ (2 * k) := by
      change ((p : ℕ) ^ k) ^ 2 = _
      rw [← pow_mul, Nat.mul_comm k 2]
    have hCast : (n : ℝ) ^ 2 = (p : ℝ) ^ (2 * k) := by exact_mod_cast heq
    have hl := hLower (p : ℕ) k hp hk
    rw [← hCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hq] at hl
    have hDivide : (n : ℝ) ^ 2 ≤ X / c := (le_div_iff₀ hc).mpr (by
      simpa only [mul_comm ((n : ℝ) ^ 2) c] using hl.trans hqX)
    refine ⟨n, Real.le_sqrt_of_sq_le hDivide, ?_⟩
    simpa only [value, heq] using hq
  have ha : A ⊆ {n : ℕ+ | (n : ℕ) ≤ ⌊B⌋₊} := fun _ hn => (Nat.le_floor_iff hB).mpr hn
  have hcount := (Set.ncard_le_ncard hSub (hFinite.image value)).trans
    ((Set.ncard_image_le hFinite).trans
      ((Set.ncard_le_ncard ha (pnat_bounded_finite_nat _)).trans (pnat_bounded_ncard_le _)))
  exact (by exact_mod_cast hcount : ((classicalHigherPrimePowerValues X).ncard : ℝ) ≤ ⌊B⌋₊).trans
    (Nat.floor_le hB)

end RamanujanTauMissesPrimes

#print axioms RamanujanTauMissesPrimes.classical_higher_prime_power_lower_bound
#print axioms RamanujanTauMissesPrimes.classical_higher_prime_value_count
