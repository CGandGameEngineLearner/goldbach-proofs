import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.DisjointUnion

open Real

namespace Arithmetic.ChartVanishingPolynomial

theorem logLtHarmonic (h : ℕ) : (h : ℝ) * log 2 + 1 / 2 < harmonic (2 ^ h) := by
  have hγ := eulerMascheroniConstant_lt_eulerMascheroniSeq' (2 ^ h)
  have hExpBound_9 := one_half_lt_eulerMascheroniConstant
  simp only [eulerMascheroniSeq', pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
    ite_false] at hγ
  push_cast at hγ
  rw [log_pow] at hγ
  linarith

theorem expIdentity_88 (h : ℕ) : (2 : ℝ) ^ h * exp (-((h : ℝ) + 3) * log 2) = 1 / 8 := by
  have hpowImpl : (2 : ℝ) ^ h = exp (h * log 2) := by rw [exp_nat_mul, exp_log two_pos]
  have hLogIdentity_357 : (3 : ℝ) * log 2 = log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  rw [hpowImpl, ← exp_add, show (h : ℝ) * log 2 + -((h : ℝ) + 3) * log 2 = -(3 * log 2) by ring,
    hLogIdentity_357, exp_neg, exp_log (by norm_num)]
  norm_num

theorem expBound_118 : exp (-log 2 / 4) ≤ 0.8409 := by
  have h4 : exp (-log 2 / 4) ^ 4 = 1 / 2 := by
    rw [← exp_nat_mul, show ((4 : ℕ) : ℝ) * (-log 2 / 4) = -log 2 by push_cast; ring, exp_neg,
      exp_log two_pos]
    norm_num
  by_contra! hlt
  have hExpEqGcongr : (0.8409 : ℝ) ^ 4 < exp (-log 2 / 4) ^ 4 := by gcongr
  rw [h4] at hExpEqGcongr
  norm_num at hExpEqGcongr

theorem logBound_72 : -log (1 - exp (-log 2 / 4)) ≤ 3 * log 2 - 0.2143 := by
  have ha := expBound_118
  have hu : (0.1591 : ℝ) ≤ 1 - exp (-log 2 / 4) := by linarith
  have hValuationEqZeroLtIff_2 : 0 < 1 - exp (-log 2 / 4) := by linarith
  have hinv : (8 * (1 - exp (-log 2 / 4)))⁻¹ ≤ (8 * (0.1591 : ℝ))⁻¹ := by gcongr
  have differentiableOnEqExp := log_le_sub_one_of_pos (inv_pos.mpr (by positivity :
    (0 : ℝ) < 8 * (1 - exp (-log 2 / 4))))
  rw [log_inv, log_mul (by norm_num) hValuationEqZeroLtIff_2.ne', show (8 : ℝ) = 2 ^ 3 by norm_num,
    log_pow] at differentiableOnEqExp
  norm_num at hinv differentiableOnEqExp ⊢
  linarith

private theorem addLeMul_32 (t s : ℝ) (ht : 5 ≤ t) (hs : 1.44269 ≤ s) :
    5 / 2 * t + 3 / 2 * s + 2 ≤ 2.32145 * t * s := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ 2.32145 * t - 3 / 2)]

theorem logLogPos_4 : LogCondition_15 := by
  intro h t ht
  have hl : 0 < log 2 := log_pos one_lt_two
  have hHarmonic := log_two_lt_d9
  have ht0Impl : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have hRangeEqHarmonic := logLtHarmonic h
  have differentiableOnEqExp := logBound_72
  set ℓ := log 2
  have hD : -((4 * t * (h + 3) : ℕ) : ℝ) / (4 * t / ℓ) = -((h : ℝ) + 3) * ℓ := by
    field_simp; push_cast; ring
  have hi : -((t : ℕ) : ℝ) / (4 * t / ℓ) = -ℓ / 4 := by field_simp
  have hTi : 4 * (t : ℝ) / ℓ / t = 4 / ℓ := by field_simp
  set s := ℓ⁻¹ with hs
  have hMulEqInvMulCancel : s * ℓ = 1 := inv_mul_cancel₀ hl.ne'
  have hs0 : 1.44269 ≤ s := by
    rw [hs, le_inv_comm₀ (by norm_num) hl]; norm_num at hHarmonic ⊢; linarith
  have hT : 4 * (t : ℝ) / ℓ = 4 * t * s := by rw [hs]; ring
  have spanUniv_33 : 4 * t * h + 2 * t * s ≤ 4 * (t : ℝ) * s * (harmonic (2 ^ h) : ℝ) :=
    calc 4 * t * h + 2 * t * s = 4 * (t : ℝ) * s * (h * ℓ + 1 / 2) := by
          linear_combination (-4 * (t : ℝ) * h) * hMulEqInvMulCancel
      _ ≤ 4 * (t : ℝ) * s * (harmonic (2 ^ h) : ℝ) :=
          mul_le_mul_of_nonneg_left hRangeEqHarmonic.le (by positivity)
  have valuationWithZero_4 : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4))) ≤ 12 * t - 0.8572 * t * s :=
    calc 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4))) ≤ 4 * (t : ℝ) * s * (3 * ℓ - 0.2143) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
      _ = 12 * t - 0.8572 * t * s := by linear_combination (12 * (t : ℝ)) * hMulEqInvMulCancel
  unfold ParWidthFactorialBoundTestData expLog_2
  have h8Impl : ((2 : ℕ) : ℝ) ^ h * exp (-((h : ℝ) + 3) * ℓ) = 1 / 8 := by
    rw [Nat.cast_two]; exact expIdentity_88 h
  rw [hD, hi, hTi, hT, Nat.cast_pow, h8Impl, show 4 / ℓ = 4 * s by ring]
  push_cast
  linarith [addLeMul_32 t s ht0Impl hs0]

end Arithmetic.ChartVanishingPolynomial
