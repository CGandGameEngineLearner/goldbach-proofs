import GbDualResidualBandTransfer
import GbFarPoissonScale

namespace GoldbachDualResidualSectorBound

open OAI.ActualEisensteinCubic GoldbachFarPoissonScale GoldbachDampedMovingL2Scale
open GoldbachDualResidualBandTransfer
open scoped BigOperators ComplexConjugate

local notation "N[" z "]" => (Ideal.absNorm (Ideal.span ({z} : Set O)) : ℝ)

/-- Transfer the two column energies to a weighted dual sum over a residual band. -/
theorem large_residual_sector {Z k y x c t w η r M C : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000) (hy : 249 / 250 ≤ y) (hy' : y ≤ 1)
    (hx : x ≤ 2 * y - k + 1 / 500) (hc : 0 ≤ c) (hcx : c ≤ x)
    (ht : t ≤ 3 / 500) (hw : w ≤ 1 / 100000) (hη : η ≤ 3 / 500) (hr : r ≤ 23 / 10000)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (U : Finset O) (F : O → Finset O)
    (hU : ∀ u ∈ U, ∃ d ∈ F u, Z ^ c / 2 ≤ N[d] ∧ N[d * u ^ 6] ≤ Z ^ x)
    (A B weight : O → O → ℂ)
    (hWeight : ∀ u ∈ U, ∀ d ∈ F u, ‖weight u d‖ ≤ M * Z ^ (k - 2 * y + η)) :
    let σ : ℝ := 1 / 16
    let ε : ℝ := 1 / 1000000
    let u := ((1 + σ) * y - (t + c)) / 6
    let E := dampedSixthEnvelope σ ε (Z ^ (t + c)) (Z ^ w) (Z ^ y) (Z ^ u)
    (∀ u ∈ U, (∑ d ∈ F u, ‖A u d‖ ^ 2) ≤ C * E) →
    (∀ u ∈ U, (∑ d ∈ F u, ‖B u d‖ ^ 2) ≤ C * E) →
    ‖∑ u ∈ U, ∑ d ∈ F u, weight u d * (A u d * conj (B u d))‖ ≤
      1024 * M * C * Z ^ (1 - r + 663 / 4000) := by
  let σ : ℝ := 1 / 16
  let ε : ℝ := 1 / 1000000
  let u := ((1 + σ) * y - (t + c)) / 6
  let E := dampedSixthEnvelope σ ε (Z ^ (t + c)) (Z ^ w) (Z ^ y) (Z ^ u)
  let p := k - 2 * y + (x - c) / 6 + η
  change (∀ u ∈ U, (∑ d ∈ F u, ‖A u d‖ ^ 2) ≤ C * E) →
    (∀ u ∈ U, (∑ d ∈ F u, ‖B u d‖ ^ 2) ≤ C * E) →
    ‖∑ u ∈ U, ∑ d ∈ F u, weight u d * (A u d * conj (B u d))‖ ≤
      1024 * M * C * Z ^ (1 - r + 663 / 4000)
  intro hA hB
  have hz := zero_lt_one.trans_le hZ
  have hE : 0 ≤ E := by
    unfold E
    exact dampedSixthEnvelope_nonneg σ ε _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
  have hCount := large_residual_column_product U F (Z ^ x) (Z ^ c) (M * Z ^ (k - 2 * y + η))
    (C * E) (Real.one_le_rpow hZ hc) (Real.rpow_le_rpow_of_exponent_le hZ hcx) (by positivity)
    (mul_nonneg hC hE) hU A B weight hWeight hA hB
  have hPower : Z ^ (k - 2 * y + η) * (Z ^ x / Z ^ c) ^ (1 / 6 : ℝ) = Z ^ p := by
    rw [← Real.rpow_sub hz, ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
    congr 1
    dsimp only [p]
    ring
  have hBudget : Z ^ p * E ≤ 4 * Z ^ (1 - r + 663 / 4000) :=
    large_residual_energy hZ hk hk' hy hy' hx hcx ht hw hη hr
  calc
    _ ≤ 256 * (M * Z ^ (k - 2 * y + η)) * (Z ^ x / Z ^ c) ^ (1 / 6 : ℝ) * (C * E) := hCount
    _ = (256 * M * C) * (Z ^ p * E) := by
      rw [← hPower]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hBudget (by positivity : 0 ≤ 256 * M * C)).trans_eq (by ring)

/-- The pointwise bounds already suffice on the small residual sector. -/
theorem small_residual_sector {Z k y x a t η r M C₁ C₂ : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000) (hy : 249 / 250 ≤ y) (hy' : y ≤ 1)
    (hx : x ≤ 2 * y - k + 1 / 500) (ha : 0 ≤ a) (ha' : a ≤ 1 / 40) (hax : a ≤ x)
    (ht : t ≤ 3 / 500) (hη : η ≤ 3 / 500) (hr : r ≤ 23 / 10000)
    (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (F : Finset O) (U : O → Finset O)
    (hF : ∀ c ∈ F, c ≠ 0 ∧ N[c] ≤ Z ^ a)
    (hU : ∀ c ∈ F, ∀ u ∈ U c, u ≠ 0 ∧ N[c * u ^ 6] ≤ Z ^ x)
    (A B weight : O → O → ℂ)
    (hWeight : ∀ c ∈ F, ∀ u ∈ U c, ‖weight c u‖ ≤ M * Z ^ (k - 2 * y + η)) :
    let p : ℝ := 71 / 75 + 1 / 1000
    (∀ c ∈ F, ∀ u ∈ U c, ‖A c u‖ ≤ (C₁ * Z ^ (t + p * y)) * N[c]) →
    (∀ c ∈ F, ∀ u ∈ U c, ‖B c u‖ ≤ (C₂ * Z ^ (t + p * y)) * N[c]) →
    ‖∑ c ∈ F, ∑ u ∈ U c, weight c u * (A c u * conj (B c u))‖ ≤
      16384 * M * C₁ * C₂ * Z ^ (1 - r + 663 / 4000) := by
  let p : ℝ := 71 / 75 + 1 / 1000
  let d := k - 2 * y + x / 6 + 17 * a / 6 + 2 * t + 2 * p * y + η
  change (∀ c ∈ F, ∀ u ∈ U c, ‖A c u‖ ≤ (C₁ * Z ^ (t + p * y)) * N[c]) →
    (∀ c ∈ F, ∀ u ∈ U c, ‖B c u‖ ≤ (C₂ * Z ^ (t + p * y)) * N[c]) →
    ‖∑ c ∈ F, ∑ u ∈ U c, weight c u * (A c u * conj (B c u))‖ ≤
      16384 * M * C₁ * C₂ * Z ^ (1 - r + 663 / 4000)
  intro hA hB
  have hz := zero_lt_one.trans_le hZ
  have hCount := small_residual_column_product F U (Z ^ x) (Z ^ a) (M * Z ^ (k - 2 * y + η))
    (C₁ * Z ^ (t + p * y)) (C₂ * Z ^ (t + p * y)) (Real.one_le_rpow hZ ha)
    (Real.rpow_le_rpow_of_exponent_le hZ hax) (by positivity) (by positivity) (by positivity)
    hF hU A B weight hWeight hA hB
  have hPower : Z ^ (k - 2 * y + η) * Z ^ (t + p * y) * Z ^ (t + p * y) *
      (Z ^ x) ^ (1 / 6 : ℝ) * (Z ^ a) ^ (17 / 6 : ℝ) = Z ^ d := by
    rw [← Real.rpow_mul hz.le, ← Real.rpow_mul hz.le]
    repeat rw [← Real.rpow_add hz]
    congr 1
    dsimp only [d]
    ring
  have hBudget : Z ^ d ≤ Z ^ (1 - r + 663 / 4000) := small_residual_energy hZ hk hk' hy hy' hx ha' ht hη hr
  calc
    _ ≤ 16384 * (M * Z ^ (k - 2 * y + η)) * (C₁ * Z ^ (t + p * y)) *
        (C₂ * Z ^ (t + p * y)) * (Z ^ x) ^ (1 / 6 : ℝ) * (Z ^ a) ^ (17 / 6 : ℝ) := hCount
    _ = (16384 * M * C₁ * C₂) * Z ^ d := by
      rw [← hPower]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by positivity)

#print axioms large_residual_sector
#print axioms small_residual_sector

end GoldbachDualResidualSectorBound
