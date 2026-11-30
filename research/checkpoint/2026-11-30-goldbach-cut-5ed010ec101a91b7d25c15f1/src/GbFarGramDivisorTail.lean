import GbFarPoissonScale
import SexticSixthResidualTail

namespace GoldbachFarGramDivisorTail

open OAI.ActualEisensteinCubic GoldbachSexticCompletedRowSplit GoldbachSexticDirectDetector
open scoped BigOperators

local notation "N[" I "]" => (Ideal.absNorm (I : Ideal O) : ℝ)

private theorem inverse_norm_band_le (P : Finset (Ideal O)) {Z ξ s l u : ℝ}
    (hZ : 1 ≤ Z) (hξ : 1 < ξ) (hP : ∀ I ∈ P, I ≠ 0 ∧ Z ^ l ≤ N[I] ∧ N[I] ≤ Z ^ u) :
    (∑ I ∈ P, N[I] ^ (-s)) ≤ inverseNormMass ξ * Z ^ max (l * (ξ - s)) (u * (ξ - s)) := by
  let a := max (l * (ξ - s)) (u * (ξ - s))
  have hZ' := zero_lt_one.trans_le hZ
  have hPoint (I : Ideal O) (hI : I ∈ P) :
      N[I] ^ (-s) ≤ N[I] ^ (-ξ) * Z ^ a := by
    obtain ⟨hI₀, hLow, hHigh⟩ := hP I hI
    have hN := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one I hI₀)
    have hPower : N[I] ^ (ξ - s) ≤ Z ^ a := by
      rcases le_total 0 (ξ - s) with hSign | hSign
      · calc
          _ ≤ (Z ^ u) ^ (ξ - s) := Real.rpow_le_rpow hN.le hHigh hSign
          _ = Z ^ (u * (ξ - s)) := by rw [Real.rpow_mul hZ'.le]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (le_max_right _ _)
      · calc
          _ ≤ (Z ^ l) ^ (ξ - s) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hZ' _) hLow hSign
          _ = Z ^ (l * (ξ - s)) := by rw [Real.rpow_mul hZ'.le]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (le_max_left _ _)
    calc
      _ = N[I] ^ (-ξ) * N[I] ^ (ξ - s) := by rw [← Real.rpow_add hN]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPower (Real.rpow_nonneg hN.le _)
  calc
    _ ≤ ∑ I ∈ P, N[I] ^ (-ξ) * Z ^ a := Finset.sum_le_sum hPoint
    _ = _ * Z ^ a := Finset.sum_mul .. |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (inverseNorm_sum_le _ hξ P (fun I hI => (hP I hI).1)) (by positivity)

set_option maxHeartbeats 1400000 in
/-- Above the narrower common-divisor cutoff, each mixed term in the direct
row detector gains a convergent reciprocal-norm tail. -/
theorem large_divisor_direct_tail (P : Finset (Ideal O)) {Z k ell r : ℝ}
    (hZ : 1 ≤ Z) (hr : 0 ≤ r) (hrow : k + 2 * r ≤ 99901 / 100000)
    (hell : 17 / 20000 ≤ ell) (hcol : ell + r ≤ 1 + 1 / 100000)
    (hP : ∀ I ∈ P, I ≠ 0 ∧ Z ^ (17 / 20000 : ℝ) ≤ N[I] ∧ N[I] ≤ Z ^ ell) :
    (∑ I ∈ P, N[I] ^ (-1 : ℝ) * directDetectorEnvelope (1 / 1000000) (Z ^ k) (Z ^ ell / N[I])) ≤
      (3 * inverseNormMass (1001 / 1000)) * Z ^ (1 - r + 663 / 4000 - 1 / 50000) := by
  let ε : ℝ := 1 / 1000000
  let ξ : ℝ := 1001 / 1000
  let l : ℝ := 17 / 20000
  let A := inverseNormMass ξ
  let K := Z ^ k
  let L := Z ^ ell
  let g := (k + ell) * ε
  let b := 1 - r + 663 / 4000 - 1 / 50000
  have hZ' := zero_lt_one.trans_le hZ
  have hA : 0 ≤ A := inverseNormMass_nonneg ξ
  have hK : 0 < K := Real.rpow_pos_of_pos hZ' _
  have hL : 0 < L := Real.rpow_pos_of_pos hZ' _
  have hSum (s : ℝ) : (∑ I ∈ P, N[I] ^ (-s)) ≤ A * Z ^ max (l * (ξ - s)) (ell * (ξ - s)) :=
    inverse_norm_band_le P hZ (by norm_num [ξ]) hP
  have h1 : (∑ I ∈ P, N[I] ^ (-1 : ℝ)) ≤ A * Z ^ (ell * (ξ - 1)) := by
    refine (hSum 1).trans_eq ?_
    rw [max_eq_right (mul_le_mul_of_nonneg_right hell (by norm_num [ξ]))]
  have h2 : (∑ I ∈ P, N[I] ^ (-2 : ℝ)) ≤ A * Z ^ (l * (ξ - 2)) := by
    refine (hSum 2).trans_eq ?_
    rw [max_eq_left (mul_le_mul_of_nonpos_right hell (by norm_num [ξ]))]
  have h3 : (∑ I ∈ P, N[I] ^ (-(4 / 3) : ℝ)) ≤ A * Z ^ (l * (ξ - 4 / 3)) := by
    refine (hSum (4 / 3)).trans_eq ?_
    rw [max_eq_left (mul_le_mul_of_nonpos_right hell (by norm_num [ξ]))]
  have hPoint (I : Ideal O) (hI : I ∈ P) :
      N[I] ^ (-1 : ℝ) * directDetectorEnvelope ε K (L / N[I]) ≤
        Z ^ g * (K * N[I] ^ (-1 : ℝ) + K ^ (1 / 6 : ℝ) * L * N[I] ^ (-2 : ℝ) +
          K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * N[I] ^ (-(4 / 3) : ℝ)) := by
    have hN1 := OAI.CompletedGauss.norm_at_least_one I (hP I hI).1
    have hN := zero_lt_one.trans_le hN1
    have he : (K * (L / N[I])) ^ ε ≤ Z ^ g := by
      apply (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
        (div_le_self hL.le hN1) hK.le) (by norm_num [ε])).trans_eq
      dsimp only [K, L, g]
      rw [← Real.rpow_add hZ', ← Real.rpow_mul hZ'.le]
    have hr2 : N[I] ^ (-2 : ℝ) = N[I]⁻¹ * N[I]⁻¹ := by
      rw [← Real.rpow_neg_one N[I], ← Real.rpow_add hN]; congr 1; ring
    have hr3 : N[I] ^ (-(4 / 3) : ℝ) = N[I]⁻¹ / N[I] ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one N[I], ← Real.rpow_sub hN]; congr 1; ring
    have hEq : N[I] ^ (-1 : ℝ) * directDetectorEnvelope ε K (L / N[I]) =
        (K * (L / N[I])) ^ ε * (K * N[I] ^ (-1 : ℝ) + K ^ (1 / 6 : ℝ) * L * N[I] ^ (-2 : ℝ) +
          K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * N[I] ^ (-(4 / 3) : ℝ)) := by
      unfold directDetectorEnvelope
      rw [Real.div_rpow hL.le hN.le, Real.rpow_neg_one, hr2, hr3]
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  have e₁ : g + k + ell * (ξ - 1) ≤ b := by
    dsimp only [b, g, ε, ξ]; linarith only [hr, hrow, hcol]
  have e₂ : g + k / 6 + ell + l * (ξ - 2) ≤ b := by
    dsimp only [b, g, ε, ξ, l]; linarith only [hr, hrow, hcol]
  have e₃ : g + 5 * k / 6 + ell / 3 + l * (ξ - 4 / 3) ≤ b := by
    dsimp only [b, g, ε, ξ, l]; linarith only [hr, hrow, hcol]
  change (∑ I ∈ P, N[I] ^ (-1 : ℝ) * directDetectorEnvelope ε K (L / N[I])) ≤ (3 * A) * Z ^ b
  calc
    _ ≤ ∑ I ∈ P, Z ^ g * (K * N[I] ^ (-1 : ℝ) + K ^ (1 / 6 : ℝ) * L * N[I] ^ (-2 : ℝ) +
          K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * N[I] ^ (-(4 / 3) : ℝ)) := Finset.sum_le_sum hPoint
    _ = Z ^ g * (K * (∑ I ∈ P, N[I] ^ (-1 : ℝ)) +
          K ^ (1 / 6 : ℝ) * L * (∑ I ∈ P, N[I] ^ (-2 : ℝ)) +
          K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * (∑ I ∈ P, N[I] ^ (-(4 / 3) : ℝ))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
    _ ≤ Z ^ g * (K * (A * Z ^ (ell * (ξ - 1))) + K ^ (1 / 6 : ℝ) * L * (A * Z ^ (l * (ξ - 2))) +
          K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * (A * Z ^ (l * (ξ - 4 / 3)))) := by gcongr
    _ = A * (Z ^ (g + k + ell * (ξ - 1)) + Z ^ (g + k / 6 + ell + l * (ξ - 2)) +
          Z ^ (g + 5 * k / 6 + ell / 3 + l * (ξ - 4 / 3))) := by
      dsimp only [K, L]
      simp only [← Real.rpow_mul hZ'.le]
      rw [show 5 * k / 6 = k * (5 / 6) by ring, show k / 6 = k * (1 / 6) by ring,
        show ell / 3 = ell * (1 / 3) by ring]
      simp only [Real.rpow_add hZ']
      ring
    _ ≤ A * (Z ^ b + Z ^ b + Z ^ b) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (Real.rpow_le_rpow_of_exponent_le hZ e₁)
        (Real.rpow_le_rpow_of_exponent_le hZ e₂)) (Real.rpow_le_rpow_of_exponent_le hZ e₃)) hA
    _ = _ := by ring

#print axioms large_divisor_direct_tail

/-- The divisor multiplicity bound fits in the slack of the large-divisor detector. -/
theorem weighted_large_divisor_direct_tail (P : Finset (Ideal O)) (weight : Ideal O → ℝ)
    {Z k ell r δ C : ℝ} (hZ : 1 ≤ Z) (hr : 0 ≤ r) (hrow : k + 2 * r ≤ 99901 / 100000)
    (hell : 17 / 20000 ≤ ell) (hcol : ell + r ≤ 1 + 1 / 100000)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 1000000) (hC : 0 ≤ C)
    (hP : ∀ I ∈ P, I ≠ 0 ∧ Z ^ (17 / 20000 : ℝ) ≤ N[I] ∧ N[I] ≤ Z ^ ell)
    (hW : ∀ I ∈ P, weight I ≤ C * N[I] ^ δ) :
    (∑ I ∈ P, weight I * (N[I] ^ (-1 : ℝ) *
        directDetectorEnvelope (1 / 1000000) (Z ^ k) (Z ^ ell / N[I]))) ≤
      (3 * inverseNormMass (1001 / 1000) * C) * Z ^ (1 - r + 663 / 4000) := by
  have hz := zero_lt_one.trans_le hZ
  let f (I : Ideal O) := N[I] ^ (-1 : ℝ) *
    directDetectorEnvelope (1 / 1000000) (Z ^ k) (Z ^ ell / N[I])
  have hTerm (I : Ideal O) : 0 ≤ f I := by
    unfold f
    exact mul_nonneg (by positivity) (directDetectorEnvelope_nonneg (by positivity) (by positivity))
  have hMul (I : Ideal O) (hI : I ∈ P) : weight I ≤ C * Z ^ (ell * δ) := by
    apply (hW I hI).trans
    rw [Real.rpow_mul hz.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hP I hI).2.2 hδ) hC
  have hpow : ell * δ ≤ 1 / 50000 := by
    have he : ell ≤ 2 := by linarith only [hr, hcol]
    have hh := mul_le_mul_of_nonneg_right he hδ
    linarith only [hh, hδ']
  calc
    _ ≤ ∑ I ∈ P, (C * Z ^ (ell * δ)) * f I :=
      Finset.sum_le_sum (fun I hI => mul_le_mul_of_nonneg_right (hMul I hI) (hTerm I))
    _ = (C * Z ^ (ell * δ)) * (∑ I ∈ P, f I) := by rw [Finset.mul_sum]
    _ ≤ (C * Z ^ (ell * δ)) * ((3 * inverseNormMass (1001 / 1000)) *
          Z ^ (1 - r + 663 / 4000 - 1 / 50000)) := mul_le_mul_of_nonneg_left
      (large_divisor_direct_tail P hZ hr hrow hell hcol hP) (by positivity)
    _ = (3 * inverseNormMass (1001 / 1000) * C) *
          Z ^ (ell * δ + (1 - r + 663 / 4000 - 1 / 50000)) := by
      rw [Real.rpow_add hz]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hpow]))
      (by positivity [inverseNormMass_nonneg (1001 / 1000)])

#print axioms weighted_large_divisor_direct_tail

end GoldbachFarGramDivisorTail
