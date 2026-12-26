import Conjectures.TriangleLogSaving.Dy18.Defs

/-!
Finite coefficient estimates for the rough Selberg sieve.
The optimal weight formula, the divisor expansion and the tuple bounds are
from Goldbach.BinaryShiftShortMixedEnergy, adapted from SaladDay,
CofactorTwoLinearSieve, revision 0cca1fc0 and OpenAI, openai/math,
OAI.NumberTheory.EgyptianFractions, revision 3344da59 (Apache-2.0).
-/

namespace TriangleDensity.Thin.SelbergParts

open Finset KcSieveInterior
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open SelbergOptimal SelbergError
open scoped Classical
noncomputable section

private def levels (s : BoundingSieve) (z : ℕ) : Finset ℕ :=
  s.prodPrimes.divisors.filter (fun d => d ≤ z ^ 2)

private def coeff (s : BoundingSieve) (z : ℕ) : ℕ → ℝ :=
  BoundingSieve.lambdaSquared (optimalWeight s z)

variable {N z d : ℕ} {C : ℝ}

/-- The normalized complementary sum bounds each coefficient of the linear form. -/
private theorem linear_le (s : BoundingSieve) (hz : 1 ≤ z) (hd : d ∣ s.prodPrimes) :
    |optimalWeight s z d| ≤ 1 := by
  rw [optimalWeight_formula s z d hd]
  convert abs_normalized_complement_le_one s hz hd using 1
  unfold complementNormalizer
  congr 1
  ring

private theorem linear_total (s : BoundingSieve) (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalWeight s z d|) ≤ (z : ℝ) := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then (1 : ℝ) else 0 := by
      refine sum_le_sum fun d hd => ?_
      by_cases h : d ≤ z
      · rw [ite_eq_left h]
        exact linear_le s hz (Nat.dvd_of_mem_divisors hd)
      · rw [ite_eq_right h, optimalWeight_eq_zero_of_lt s (lt_of_not_ge h), abs_zero]
    _ ≤ _ := by
      rw [sum_boole]
      refine scale_card (Nat.cast_nonneg z) ?_
      intro d hd
      obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
      exact ⟨Nat.pos_of_mem_divisors hdP, Nat.cast_le.mpr hdz⟩

/-- If the least common multiple exceeds the square cutoff, at least one
of the two linear coefficients vanishes. -/
private theorem coeff_zero (s : BoundingSieve) (hd : z ^ 2 < d) : coeff s z d = 0 := by
  unfold coeff BoundingSieve.lambdaSquared
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  by_cases h : d = Nat.lcm a b
  · rw [ite_eq_left h]
    by_cases ha' : a ≤ z
    · have hb' : z < b := by
        by_contra! hle
        have hl := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
          (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd_mul a b)
        exact hd.not_ge (by rw [h, pow_two]; exact hl.trans (Nat.mul_le_mul ha' hle))
      rw [optimalWeight_eq_zero_of_lt s hb', mul_zero]
    · rw [optimalWeight_eq_zero_of_lt s (lt_of_not_ge ha'), zero_mul]
  · rw [ite_eq_right h]

private theorem expand_levels (s : BoundingSieve) (z : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ levels s z, coeff s z d * f d) =
      ∑ d ∈ s.prodPrimes.divisors, coeff s z d * f d := by
  unfold levels
  rw [sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d ≤ z ^ 2
  · exact ite_eq_left h
  · rw [ite_eq_right h, coeff_zero s (lt_of_not_ge h), zero_mul]

/-- The square identity holds for every input, including zero. -/
private theorem poly_square (s : BoundingSieve) (z v : ℕ) :
    sievePoly (levels s z) (coeff s z) v =
      (∑ d ∈ s.prodPrimes.divisors, if d ∣ v then optimalWeight s z d else 0) ^ 2 := by
  let f : ℕ → ℝ := fun d => if d ∣ v then 1 else 0
  calc
    _ = ∑ d ∈ levels s z, coeff s z d * f d := by
      simp only [sievePoly, f, mul_ite, mul_one, mul_zero]
    _ = ∑ d ∈ s.prodPrimes.divisors, coeff s z d * f d := expand_levels s z f
    _ = ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        optimalWeight s z a * optimalWeight s z b * f (Nat.lcm a b) :=
      sum_lambdaSquared_mul s.prodPrimes s.prodPrimes_ne_zero (optimalWeight s z) f
    _ = _ := by
      rw [pow_two, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases ha : a ∣ v <;> by_cases hb : b ∣ v <;> simp [f, Nat.lcm_dvd_iff, ha, hb]

private theorem poly_prime (s : BoundingSieve) (hz : 1 ≤ z) {v : ℕ}
    (hv : v.Prime) (hzv : z < v) :
    sievePoly (levels s z) (coeff s z) v = 1 := by
  have hone : 1 ∈ s.prodPrimes.divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩
  rw [poly_square, sum_eq_single_of_mem 1 hone, ite_eq_left (one_dvd v),
    optimalWeight_one s hz, one_pow]
  intro a _ ha
  split
  · rename_i hav
    have he := ((Nat.dvd_prime hv).mp hav).resolve_left ha
    rw [he, optimalWeight_eq_zero_of_lt s hzv]
  · rfl

private theorem coeff_total (s : BoundingSieve) (hz : 1 ≤ z) :
    (∑ d ∈ levels s z, |coeff s z d|) ≤ (z : ℝ) ^ 2 := by
  let w := optimalWeight s z
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, |coeff s z d| :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, BoundingSieve.lambdaSquared (fun a => |w a|) d :=
      sum_le_sum fun d _ => abs_lambdaSquared_le w d
    _ = (∑ d ∈ s.prodPrimes.divisors, |w d|) ^ 2 := by
      rw [pow_two, sum_mul_sum]
      simpa only [mul_one] using
        sum_lambdaSquared_mul s.prodPrimes s.prodPrimes_ne_zero (fun a => |w a|) (fun _ => 1)
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (linear_total s hz) 2

/-- A divisor of a squarefree number is determined by a subset of its primes. -/
private theorem divisor_card (hd : Squarefree d) : d.divisors.card ≤ 2 ^ d.primeFactors.card := by
  have hs : d.divisors ⊆ d.primeFactors.powerset.image (fun t => ∏ p ∈ t, p) := by
    intro a ha
    have had := Nat.dvd_of_mem_divisors ha
    exact mem_image.mpr ⟨a.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono had
      (Nat.mem_divisors.mp ha).2), Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd had)⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_powerset _))

/-- Discarding the least common multiple constraint gives at most four
choices per prime in the squarefree support. -/
private theorem coeff_tuple (s : BoundingSieve) (hz : 1 ≤ z) (hd : d ∈ s.prodPrimes.divisors) :
    |coeff s z d| ≤ (divisorTupleCount 4 d : ℝ) := by
  have hsq := s.squarefree_of_mem_divisors_prodPrimes hd
  have hw (a : ℕ) (ha : a ∈ d.divisors) : |optimalWeight s z a| ≤ 1 :=
    linear_le s hz ((Nat.dvd_of_mem_divisors ha).trans (Nat.dvd_of_mem_divisors hd))
  calc
    _ ≤ ∑ _a ∈ d.divisors, ∑ _b ∈ d.divisors, (1 : ℝ) := by
      unfold coeff BoundingSieve.lambdaSquared
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
      split
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hw b hb)).trans (hw a ha)
      · rw [abs_zero]
        exact zero_le_one
    _ = (d.divisors.card : ℝ) ^ 2 := by simp [pow_two]
    _ ≤ (((2 : ℕ) ^ d.primeFactors.card : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (divisor_card hsq)) 2
    _ = _ := by
      rw [divisorTupleCount_squarefree 4 d hsq, Nat.cast_pow, Nat.cast_pow,
        show ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem coeff_harmonic (s : BoundingSieve) (hz : 1 ≤ z) (hzN : z ^ 2 ≤ N) :
    (∑ d ∈ levels s z, |coeff s z d| / (d : ℝ)) ≤ (1 + lg N) ^ 4 := by
  have hsub : levels s z ⊆ Icc 1 N := by
    intro d hd
    obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdz.trans hzN⟩
  calc
    _ ≤ ∑ d ∈ levels s z, (divisorTupleCount 4 d : ℝ) / (d : ℝ) :=
      sum_le_sum fun d hd => div_le_div_of_nonneg_right
        (coeff_tuple s hz (mem_filter.mp hd).1) (Nat.cast_nonneg d)
    _ ≤ ∑ d ∈ Icc 1 N, (divisorTupleCount 4 d : ℝ) / (d : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (harmonic N : ℝ) ^ 4 := divisorTuple_harmonic_le 4 N
    _ ≤ _ := pow_le_pow_left₀ (by rw [harmonic, Rat.cast_sum]; positivity)
      (harmonic_le_one_add_log N) 4

private theorem coeff_main (s : BoundingSieve) (hz : 1 ≤ z)
    (hnu : ∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d : ℝ)) :
    (∑ d ∈ levels s z, coeff s z d / (d : ℝ)) = 1 / normalizer s z := by
  calc
    _ = ∑ d ∈ levels s z, coeff s z d * (1 / (d : ℝ)) := by simp only [mul_one_div]
    _ = ∑ d ∈ s.prodPrimes.divisors, coeff s z d * (1 / (d : ℝ)) :=
      expand_levels s z (fun d => 1 / (d : ℝ))
    _ = s.mainSum (coeff s z) := by
      unfold BoundingSieve.mainSum
      refine sum_congr rfl fun d hd => ?_
      rw [hnu d hd]
    _ = _ := mainSum_optimalWeight s hz

/-- Any dimension one sieve with a sufficiently large normalizer supplies
the required polynomial. -/
theorem finite_bound (s : BoundingSieve) (hN : Dyadic N) (hz : 1 ≤ z)
    (hlevel : ((z ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ))
    (hwin : (N : ℝ) ^ (1 / 2 : ℝ) < eta * (N : ℝ))
    (hrough : ∀ p ∈ s.prodPrimes.primeFactors, zz zeta N < (p : ℝ))
    (hnu : ∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d : ℝ))
    (hmain : lg N * V2 zeta N 1 ≤ C * normalizer s z) :
    ∃ (J : Finset ℕ) (c : ℕ → ℝ), SelbergBound C N J c := by
  have hzN : z ^ 2 ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le hN.one_le (show (1 / 20 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    exact Nat.cast_le.mp (hlevel.trans h)
  have hpos := normalizer_pos s hz
  have hmain' := coeff_main s hz hnu
  refine ⟨levels s z, coeff s z, ?_, ?_, ?_, ?_, coeff_harmonic s hz hzN, ?_, ?_⟩
  · intro d hd
    obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
    refine ⟨Nat.pos_of_mem_divisors hdP, (Nat.cast_le.mpr hdz).trans hlevel, ?_⟩
    intro q hq
    exact hrough q (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hdP) s.prodPrimes_ne_zero hq)
  · intro v
    rw [poly_square]
    exact sq_nonneg _
  · intro v hv hvp
    have hzv : z < v := by
      have hsmall := Real.rpow_le_rpow_of_exponent_le hN.one_le
        (show (1 / 20 : ℝ) ≤ 1 / 2 by norm_num)
      have hsq : z ^ 2 < v := Nat.cast_lt.mp
        ((hlevel.trans hsmall).trans_lt (hwin.trans_le (central_lower hv)))
      exact lt_of_le_of_lt (by rw [pow_two]; exact Nat.le_mul_of_pos_right z hz) hsq
    exact (poly_prime s hz hvp hzv).ge
  · rw [Nat.cast_pow] at hlevel
    exact (coeff_total s hz).trans hlevel
  · rw [hmain']
    exact mul_nonneg (mul_nonneg hN.log_pos.le (sieve_product_density N 1).1)
      (div_nonneg zero_le_one hpos.le)
  · rw [hmain', mul_one_div, div_le_iff₀ hpos]
    exact hmain

end
end TriangleDensity.Thin.SelbergParts
