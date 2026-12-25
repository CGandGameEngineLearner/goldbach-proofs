import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalPrimeWitness
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalSmallExponents
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalHigherExponents

namespace RamanujanTauMissesPrimes

/-- Prime absolute values of the classical Ramanujan coefficients up to X. -/
def classicalPrimeValueSet (X : ℝ) : Set ℕ :=
  {q | q.Prime ∧ (q : ℝ) ≤ X ∧ ∃ n : ℕ, 0 < n ∧ (tau n).natAbs = q}

private theorem classical_prime_value_split (X : ℝ) :
    (classicalPrimeValueSet X).ncard ≤ 1 + (classicalPrimePowerValues 2 X).ncard +
      (classicalPrimePowerValues 4 X).ncard + (classicalHigherPrimePowerValues X).ncard := by
  let sq := classicalPrimePowerValues 2 X
  let fourth := classicalPrimePowerValues 4 X
  let high := classicalHigherPrimePowerValues X
  let extras : Set ℕ := {2}
  have hSub : classicalPrimeValueSet X ⊆ ((extras ∪ sq) ∪ fourth) ∪ high := by
    rintro q ⟨hq, hqX, n, hn, hv⟩
    by_cases hq2 : q = 2
    · exact Or.inl (Or.inl (Or.inl (Set.mem_singleton_iff.mpr hq2)))
    obtain ⟨p, k, hp, _, hk, he⟩ := (exists_tau_natAbs_eq_odd_prime_iff hq hq2).mp ⟨n, hn, hv⟩
    let a : ℕ+ := ⟨p, hp.pos⟩
    by_cases h1 : k = 1
    · have h : q ∈ sq := ⟨hq, hqX, a, hp, by
        change (tau (p ^ 2)).natAbs = q
        simpa only [h1, mul_one] using he⟩
      exact Or.inl (Or.inl (Or.inr h))
    by_cases h2 : k = 2
    · have h : q ∈ fourth := ⟨hq, hqX, a, hp, by
        change (tau (p ^ 4)).natAbs = q
        simpa [h2] using he⟩
      exact Or.inl (Or.inr h)
    exact Or.inr ⟨hq, hqX, a, hp, k, by omega, he⟩
  have hB := bounded_nat_set_finite_real X
  have hs : sq.Finite := hB.subset (fun _ h => h.2.1)
  have hf : fourth.Finite := hB.subset (fun _ h => h.2.1)
  have hh : high.Finite := hB.subset (fun _ h => h.2.1)
  have hE : extras.Finite := Set.finite_singleton 2
  have h := Set.ncard_le_ncard hSub (((hE.union hs).union hf).union hh)
  have h₁ := Set.ncard_union_le ((extras ∪ sq) ∪ fourth) high
  have h₂ := Set.ncard_union_le (extras ∪ sq) fourth
  have h₃ := Set.ncard_union_le extras sq
  have h₄ : extras.ncard = 1 := Set.ncard_singleton 2
  change (classicalPrimeValueSet X).ncard ≤ 1 + sq.ncard + fourth.ncard + high.ncard
  omega

/-- The near-power estimates from ABC and a uniform lower bound at the higher
even prime powers give an upper bound for all prime absolute values. -/
theorem classical_prime_value_count_of_lower_bound (habc : ABC) {c : ℝ} (hc : 0 < c)
    (hLower : ∀ p k : ℕ, p.Prime → 3 ≤ k →
      c * (p : ℝ) ^ (2 * k) ≤ |(tau (p ^ (2 * k)) : ℝ)|) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ < X →
      ((classicalPrimeValueSet X).ncard : ℝ) ≤ C * X ^ ((1 : ℝ) / 2) := by
  obtain ⟨Y₂, _, hFin2⟩ := E2_set_finite_of_abc habc
  obtain ⟨Y₄, _, hFin4⟩ := E4_set_finite_of_abc habc
  obtain ⟨C₂, hC₂, Z₂, _, hE2⟩ := abc_bound_E2 habc (1 / 36) (by norm_num)
  obtain ⟨C₄, hC₄, Z₄, _, hE4⟩ := abc_bound_E4 habc (1 / 36) (by norm_num)
  let X₀ := max 1 (max Y₂ (max Y₄ (max Z₂ Z₄)))
  refine ⟨3 + C₂ + C₄ + Real.sqrt (1 / c), by positivity, X₀,
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro X hX
  have hThreshold : (1 : ℝ) < X ∧ Y₂ < X ∧ Y₄ < X ∧ Z₂ < X ∧ Z₄ < X := by
    simpa only [X₀, max_lt_iff] using hX
  obtain ⟨h1, hY₂, hY₄, hZ₂, hZ₄⟩ := hThreshold
  have hNonneg : 0 ≤ X := zero_le_one.trans h1.le
  have hCount2 := classical_square_prime_value_count X hNonneg (hFin2 X hY₂)
  have hCount4 := classical_fourth_prime_value_count X hNonneg (hFin4 X hY₄)
  have hHigh := classical_higher_prime_value_count hc hLower X
  have hSplit : ((classicalPrimeValueSet X).ncard : ℝ) ≤
      1 + ((classicalPrimePowerValues 2 X).ncard : ℝ) +
        ((classicalPrimePowerValues 4 X).ncard : ℝ) + ((classicalHigherPrimePowerValues X).ncard : ℝ) := by
    exact_mod_cast classical_prime_value_split X
  let R := X ^ ((1 : ℝ) / 2)
  have hR (a : ℝ) (ha : a ≤ 1 / 2) : X ^ a ≤ R := Real.rpow_le_rpow_of_exponent_le h1.le ha
  have hConst : (1 : ℝ) ≤ R := by simpa only [Real.rpow_zero] using hR 0 (by norm_num)
  have hb₂ : (E2 X : ℝ) ≤ C₂ * R := (hE2 X hZ₂).trans
    (mul_le_mul_of_nonneg_left (hR _ (by norm_num)) hC₂.le)
  have hb₄ : (E4 X : ℝ) ≤ C₄ * R := (hE4 X hZ₄).trans
    (mul_le_mul_of_nonneg_left (hR _ (by norm_num)) hC₄.le)
  have hSqrt : Real.sqrt (X / c) = Real.sqrt (1 / c) * R := by
    have hReciprocal : (0 : ℝ) ≤ 1 / c := by positivity
    rw [show X / c = (1 / c) * X by ring, Real.sqrt_mul hReciprocal, Real.sqrt_eq_rpow X]
  rw [hSqrt] at hHigh
  change ((classicalPrimeValueSet X).ncard : ℝ) ≤ (3 + C₂ + C₄ + Real.sqrt (1 / c)) * R
  have hSquare := hCount2.trans (add_le_add (hR (2 / 11) (by norm_num)) hb₂)
  have hFourth := hCount4.trans (add_le_add (hR (1 / 11) (by norm_num)) hb₄)
  calc
    _ ≤ R + (R + C₂ * R) + (R + C₄ * R) + Real.sqrt (1 / c) * R :=
      hSplit.trans (add_le_add (add_le_add (add_le_add hConst hSquare) hFourth) hHigh)
    _ = _ := by ring

end RamanujanTauMissesPrimes

#print axioms RamanujanTauMissesPrimes.classical_prime_value_count_of_lower_bound
