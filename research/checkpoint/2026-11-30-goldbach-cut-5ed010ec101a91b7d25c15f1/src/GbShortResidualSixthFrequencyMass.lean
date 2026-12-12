import GbActualShiftedSixthMoebius

namespace GoldbachShortResidualSixthFrequencyMass

open OAI OAI.ActualEisensteinCubic OAI.ConcreteTraceCRT
open OAI.CompletedGauss (norm_at_least_one)
open scoped BigOperators

local notation "N[" z "]" => (Ideal.absNorm (Ideal.span ({z} : Set O)) : ℝ)

/-- Counting all representatives h = c u⁶, with squared weight N(c)²,
gives the short-residual dual mass after the two undamped column estimates. -/
theorem short_residual_frequency_mass (X R : ℝ) (hR : 1 ≤ R) (hRX : R ≤ X)
    (F : Finset O) (U : O → Finset O)
    (hF : ∀ c ∈ F, c ≠ 0 ∧ N[c] ≤ R)
    (hU : ∀ c ∈ F, ∀ u ∈ U c, u ≠ 0 ∧ N[c * u ^ 6] ≤ X) :
    (∑ c ∈ F, ∑ _u ∈ U c, N[c] ^ 2) ≤ 16384 * X ^ (1 / 6 : ℝ) * R ^ (17 / 6 : ℝ) := by
  have hXp := zero_lt_one.trans_le (hR.trans hRX)
  have hRp := zero_lt_one.trans_le hR
  have hCountF : (F.card : ℝ) ≤ 128 * R :=
    DescentFiberCost.finite_element_count_real F R hR (fun c hc => by
      simpa only [eisEmbedding_norm_sq_eq_absNorm_span] using (hF c hc).2)
  have hEach (c : O) (hc : c ∈ F) :
      (∑ _u ∈ U c, N[c] ^ 2) ≤ 128 * X ^ (1 / 6 : ℝ) * R ^ (11 / 6 : ℝ) := by
    have hNc : 1 ≤ N[c] := norm_at_least_one _
      (Ideal.span_singleton_eq_bot.not.mpr (hF c hc).1)
    have hNcp := zero_lt_one.trans_le hNc
    let Q := (X / N[c]) ^ (1 / 6 : ℝ)
    have hQ : 1 ≤ Q := Real.one_le_rpow ((one_le_div hNcp).mpr ((hF c hc).2.trans hRX)) (by norm_num)
    have huNorm (u : O) (hu : u ∈ U c) : ‖eisEmbedding u‖ ^ 2 ≤ Q := by
      have hProd : N[c * u ^ 6] = N[c] * ‖eisEmbedding u‖ ^ (2 * 6 : ℕ) := by
        rw [← eisEmbedding_norm_sq_eq_absNorm_span, map_mul, map_pow, norm_mul, norm_pow,
          mul_pow, ← eisEmbedding_norm_sq_eq_absNorm_span, ← pow_mul]
      have hP := (hU c hc u hu).2
      rw [hProd] at hP
      have hP' : (‖eisEmbedding u‖ ^ 2) ^ 6 ≤ X / N[c] := by
        rw [← pow_mul]
        exact (le_div_iff₀ hNcp).mpr (by rwa [mul_comm])
      apply (pow_le_pow_iff_left₀ (by positivity) (zero_le_one.trans hQ) (by decide : (6 : ℕ) ≠ 0)).mp
      unfold Q
      rw [← Real.rpow_mul_natCast (div_nonneg hXp.le hNcp.le),
        show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      exact hP'
    have hcU := DescentFiberCost.finite_element_count_real (U c) Q hQ huNorm
    calc
      _ = ((U c).card : ℝ) * N[c] ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (128 * Q) * N[c] ^ 2 := mul_le_mul_of_nonneg_right hcU (sq_nonneg _)
      _ = 128 * X ^ (1 / 6 : ℝ) * N[c] ^ (11 / 6 : ℝ) := by
        unfold Q
        rw [Real.div_rpow hXp.le hNcp.le, ← Real.rpow_natCast]
        rw [show 128 * (X ^ (1 / 6 : ℝ) / N[c] ^ (1 / 6 : ℝ)) * N[c] ^ ((2 : ℕ) : ℝ) =
            128 * X ^ (1 / 6 : ℝ) * (N[c] ^ ((2 : ℕ) : ℝ) / N[c] ^ (1 / 6 : ℝ)) by ring,
          ← Real.rpow_sub hNcp]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNcp.le (hF c hc).2 (by norm_num)) (by positivity)
  calc
    _ ≤ ∑ _c ∈ F, 128 * X ^ (1 / 6 : ℝ) * R ^ (11 / 6 : ℝ) := Finset.sum_le_sum hEach
    _ = (F.card : ℝ) * (128 * X ^ (1 / 6 : ℝ) * R ^ (11 / 6 : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (128 * R) * (128 * X ^ (1 / 6 : ℝ) * R ^ (11 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right hCountF (by positivity)
    _ = _ := by
      rw [show (17 / 6 : ℝ) = 1 + 11 / 6 by norm_num, Real.rpow_add hRp, Real.rpow_one]
      ring

#print axioms short_residual_frequency_mass

end GoldbachShortResidualSixthFrequencyMass
