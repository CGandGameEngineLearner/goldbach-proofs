import SexticShortRowEnvelope

namespace GoldbachSexticCompletedRowSplit

open OAI.ActualEisensteinCubic (O)
open scoped Classical BigOperators

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def middlePowers (K U V : ℝ) : Finset Id :=
  (shortPowers K U).filter fun D => V ≤ N[D]

def inverseNormMass (ξ : ℝ) : ℝ := ∑' I : Id, ‖OAI.CubicEisenstein.fullIdealWeight (ξ : ℂ) I‖

theorem inverseNormMass_nonneg (ξ : ℝ) : 0 ≤ inverseNormMass ξ :=
  tsum_nonneg fun _ => norm_nonneg _

theorem inverseNorm_sum_le (ξ : ℝ) (hξ : 1 < ξ) (powers : Finset Id)
    (hP : ∀ I ∈ powers, I ≠ 0) :
    (∑ I ∈ powers, N[I] ^ (-ξ)) ≤ inverseNormMass ξ := by
  have hs := OAI.CubicEisenstein.fullIdealWeight_summable_norm (ξ : ℂ)
    (show 1 < (ξ : ℂ).re by simpa only [Complex.ofReal_re] using hξ)
  refine (Finset.sum_le_sum (fun I hI => ?_)).trans
    (hs.sum_le_tsum powers (fun _ _ => norm_nonneg _))
  have hn : 0 < N[I] := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one _ (hP I hI))
  rw [OAI.CubicEisenstein.fullIdealWeight, ite_eq_right (hP I hI), ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn, Complex.neg_re, Complex.ofReal_re]

/-- Every positive row-scale power at least 1/3 gives an inverse-square
factor in its actual sixth-power ideal. A lower cutoff gives the additional
power of `V`, with any convergent reciprocal mass exponent `ξ > 1`. -/
theorem middlePowers_scale_power_sum_le {K U V p ξ : ℝ} (hK : 1 ≤ K) (hV : 1 ≤ V)
    (hp : 1 / 3 ≤ p) (hξ : 1 < ξ) (hξ₂ : ξ ≤ 2) :
    (∑ D ∈ middlePowers K U V, (K / N[D] ^ 6) ^ p) ≤
      inverseNormMass ξ * V ^ (ξ - 2) * K ^ p := by
  have hK0 := zero_le_one.trans hK
  have hKp : 0 ≤ K ^ p := Real.rpow_nonneg hK0 p
  let P := middlePowers K U V
  have hterm (D : Id) (hD : D ∈ P) : (K / N[D] ^ 6) ^ p ≤
      N[D] ^ (-ξ) * (V ^ (ξ - 2) * K ^ p) := by
    have hND := shortPowers_norm_ge_one (Finset.mem_filter.mp hD).1
    have hND0 := zero_le_one.trans hND
    have hNDp := zero_lt_one.trans_le hND
    have hpow : (N[D] ^ 6) ^ p = N[D] ^ (6 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hND0]
      norm_num
    have hdiv : (K / N[D] ^ 6) ^ p ≤ N[D] ^ (-2 : ℝ) * K ^ p := by
      rw [Real.div_rpow hK0 (pow_nonneg hND0 _), hpow, div_eq_mul_inv, ← Real.rpow_neg hND0, mul_comm (K ^ p)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hND (by linarith only [hp])) hKp
    have hcut : N[D] ^ (ξ - 2) ≤ V ^ (ξ - 2) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hV)
        (Finset.mem_filter.mp hD).2 (sub_nonpos.mpr hξ₂)
    calc
      _ ≤ _ := hdiv
      _ = N[D] ^ (-ξ) * (N[D] ^ (ξ - 2) * K ^ p) := by
        rw [← mul_assoc, ← Real.rpow_add hNDp]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcut hKp)
        (Real.rpow_nonneg hND0 _)
  calc
    _ ≤ ∑ D ∈ P, N[D] ^ (-ξ) * (V ^ (ξ - 2) * K ^ p) := Finset.sum_le_sum hterm
    _ = (∑ D ∈ P, N[D] ^ (-ξ)) * (V ^ (ξ - 2) * K ^ p) := by rw [Finset.sum_mul]
    _ ≤ inverseNormMass ξ * (V ^ (ξ - 2) * K ^ p) :=
      mul_le_mul_of_nonneg_right (inverseNorm_sum_le ξ hξ P
        (fun D hD => shortPowers_ne_zero (Finset.mem_filter.mp hD).1)) (by positivity)
    _ = _ := by ring

/-- For the mixed residual the cutoff at `Z^(1/40)` saves `Z^(-9/400)`. -/
theorem middlePowers_residual_saving {Z K U L : ℝ} (hZ : 1 ≤ Z) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (∑ D ∈ middlePowers K U (Z ^ (1 / 40 : ℝ)),
      (K / N[D] ^ 6) ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) ≤
      inverseNormMass (11 / 10) * Z ^ (-9 / 400 : ℝ) *
        (K ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) := by
  rw [← Finset.sum_mul]
  have h := middlePowers_scale_power_sum_le (K := K) (U := U) (V := Z ^ (1 / 40 : ℝ))
    (p := 1 / 3) (ξ := 11 / 10) hK (Real.one_le_rpow hZ (by norm_num)) le_rfl (by norm_num) (by norm_num)
  have hs : (Z ^ (1 / 40 : ℝ)) ^ (11 / 10 - 2 : ℝ) = Z ^ (-9 / 400 : ℝ) := by
    rw [← Real.rpow_mul (zero_le_one.trans hZ)]
    congr 1
    norm_num
  rw [hs] at h
  exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (zero_le_one.trans hL) (5 / 6 : ℝ))).trans_eq
    (by ring)

def smallPowers (K U V : ℝ) : Finset Id :=
  (shortPowers K U).filter fun D => N[D] < V

theorem shortPowers_sum_split {M : Type*} [AddCommMonoid M] (K U V : ℝ) (a : Id → M) :
    (∑ D ∈ shortPowers K U, a D) =
      (∑ D ∈ smallPowers K U V, a D) + ∑ D ∈ middlePowers K U V, a D := by
  simpa only [smallPowers, middlePowers, not_lt] using
    (Finset.sum_filter_add_sum_filter_not (shortPowers K U) (fun D => N[D] < V) a).symm

theorem one_mem_smallPowers {K U V : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hV : 1 < V) :
    (1 : Id) ∈ smallPowers K U V := by
  have hnorm : Ideal.absNorm (1 : Id) = 1 := by rw [Ideal.one_eq_top, Ideal.absNorm_top]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · apply OAI.ConcretePrimeRowBridge.mem_idealsUpTo.mpr
    rw [hnorm]
    exact ⟨le_rfl, (Nat.le_floor_iff (zero_le_one.trans hU)).2 (by simpa using hU)⟩
  · simpa only [hnorm, Nat.cast_one, one_pow] using hK
  · simpa only [hnorm, Nat.cast_one] using hV

theorem residual_tail_exponent_le {k y r ν η : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hk : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000)
    (hy : y + ν + r ≤ 1) (hη : η ≤ 1 / 600) :
    k / 3 + 5 * y / 6 + η - 9 / 400 ≤ 1 - r + 149 / 1200 := by
  linarith only [hr, hν, hk, hy, hη]

end
end GoldbachSexticCompletedRowSplit

#print axioms GoldbachSexticCompletedRowSplit.middlePowers_residual_saving
#print axioms GoldbachSexticCompletedRowSplit.one_mem_smallPowers
#print axioms GoldbachSexticCompletedRowSplit.residual_tail_exponent_le
