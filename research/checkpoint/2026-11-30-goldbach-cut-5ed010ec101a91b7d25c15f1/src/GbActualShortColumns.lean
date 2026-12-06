import GbActualLargeGramDetector
import GbFarPoissonScale

namespace GoldbachActualShortColumns

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (fixedBadPrimes)
open GoldbachSexticDirectDetector GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open GoldbachActualLargeGramDetector
open scoped BigOperators Classical

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- The exact direct side of the residual test. -/
theorem direct_budget {Z k ell r : ℝ} (hZ : 1 ≤ Z) (hr : 0 ≤ r)
    (hrow : k + 2 * r ≤ 99901 / 100000) (hcol : ell + r ≤ 1 + 1 / 100000)
    (h₂ : k / 6 + ell + 1 / 500000 ≤ 1 - r + 663 / 4000)
    (h₃ : 5 * k / 6 + ell / 3 + 1 / 500000 ≤ 1 - r + 663 / 4000) :
    directDetectorEnvelope (1 / 1000000) (Z ^ k) (Z ^ ell) ≤ 3 * Z ^ (1 - r + 663 / 4000) := by
  have hz := zero_lt_one.trans_le hZ
  let e := (k + ell) * (1 / 1000000 : ℝ)
  let b := 1 - r + 663 / 4000
  have he : e ≤ 1 / 500000 := by dsimp [e]; linarith only [hr, hrow, hcol]
  have h1 : e + k ≤ b := by dsimp [b]; linarith only [hr, hrow, he]
  have h2 : e + (k * (1 / 6) + ell) ≤ b := by dsimp [b]; linarith only [he, h₂]
  have h3 : e + (k * (5 / 6) + ell * (1 / 3)) ≤ b := by dsimp [b]; linarith only [he, h₃]
  have hExp : directDetectorEnvelope (1 / 1000000) (Z ^ k) (Z ^ ell) =
      Z ^ (e + k) + Z ^ (e + (k * (1 / 6) + ell)) + Z ^ (e + (k * (5 / 6) + ell * (1 / 3))) := by
    unfold directDetectorEnvelope
    simp only [← Real.rpow_add hz, ← Real.rpow_mul hz.le, mul_add]
    rfl
  rw [hExp]
  exact (add_le_add (add_le_add (Real.rpow_le_rpow_of_exponent_le hZ h1)
    (Real.rpow_le_rpow_of_exponent_le hZ h2)) (Real.rpow_le_rpow_of_exponent_le hZ h3)).trans_eq (by ring)

/-- The uniform direct detector on the unweighted actual normalized row
operator, with the exact squarefree coefficients on that row. -/
theorem normalized_direct_disk_of_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (_hbad : fixedBadPrimes ⊆ S)
      (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m f : O) (W : ℝ → ℂ) (b X M K E : ℝ),
        0 < X → 1 ≤ b * X → 1 ≤ K → 0 ≤ M → (∀ t, ‖W t‖ ≤ M) →
        directDetectorEnvelope (1 / 1000000) K (b * X) ≤ E →
        let cols := outsideColumns S D b X
        let coef := outsideCoefficient S Ψ m f W X
        energy (disk K) cols (fun _ => 1) coef / X ≤ C * b * M ^ 2 * E := by
  obtain ⟨C, hC, hOp⟩ := actual_gcd_tail_detector_exists (1 / 1000000) (by norm_num)
  refine ⟨128 * C, by positivity, ?_⟩
  intro S D hbad Ψ hΨ m f W b X M K E hX hBX hK hM hWM hE
  let cols := outsideColumns S D b X
  let coef := outsideCoefficient S Ψ m f W X
  have hb : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans_le hBX) hX.le
  have hN : N[(1 : Id)] = 1 := by simp [Ideal.one_eq_top, Ideal.absNorm_top]
  have hRes : residualCols cols 1 = cols := by
    ext I
    rw [mem_residualCols cols 1 I (by simp : (1 : Id) ≠ 0), one_mul]
  have h := residual_detector_bound hC.le hOp S D hbad Ψ hΨ m f W b X K M 1 hBX hK
    (by norm_num) hWM (fun _ => 1) (fun _ _ => le_rfl) (1 : Id) (by simp) (hN.symm ▸ hBX)
  change (∑ z ∈ disk K, 1 * ‖∑ I ∈ residualCols cols 1, coef (1 * I) * idealRowHom z I‖ ^ 2) ≤ _ at h
  rw [hRes, hN, div_one] at h
  simp only [one_mul] at h
  change energy (disk K) cols (fun _ => 1) coef / X ≤ (128 * C) * b * M ^ 2 * E
  apply (div_le_iff₀ hX).mpr
  calc
    _ ≤ (128 * C) * (b * X) * M ^ 2 * directDetectorEnvelope (1 / 1000000) K (b * X) := by
      simpa only [energy, one_mul] using h
    _ ≤ (128 * C) * (b * X) * M ^ 2 * E := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

#print axioms direct_budget
#print axioms normalized_direct_disk_of_budget

end GoldbachActualShortColumns
