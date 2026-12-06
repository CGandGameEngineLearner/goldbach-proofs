import GbProjectedColumnShiftFree
import GbRelaxedInverseCommonPower

namespace GoldbachProjectedLargeDualBand

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CompletedHeight
open OAI.EisensteinEPrimaryPhase (Coord odd)
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator)
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes supported_primaryGenerator_ne_zero)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.FourierBridge (logPhase_norm)
open GoldbachActualDualGaussRaySaving GoldbachSexticDirectDetector GoldbachFarPoissonScale
open GoldbachRelaxedPoissonScales
open GoldbachActualLargeGramDetector GoldbachDualResidualBandTransfer
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => (Ideal.span ({z} : Set O))

/-- The broad secondary divisor sector of the actual projected columns.
The exponent d already allows the full number of ideals in its shell. -/
theorem projected_relaxed_shift_free_secondary_band :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q)
      (D : ℕ) (W₁ W₂ : ℝ → ℂ) (θ₁ θ₂ b M B T : ℝ),
      0 ≤ M → 0 ≤ B → 0 ≤ T →
      Function.support W₁ ⊆ Set.Iic b → Function.support W₂ ⊆ Set.Iic b →
      (∀ s, ‖W₁ s‖ ≤ M) → (∀ s, ‖W₂ s‖ ≤ M) →
      ∀ (Z k y g e ν x c w d η r : ℝ),
      1 ≤ Z → 0 ≤ k → 0 ≤ r → k + 2 * r ≤ 991 / 1000 →
      y + g + ν + r ≤ 1 → 0 ≤ g → g ≤ 3 / 100 → 0 ≤ e → e ≤ g →
      0 ≤ ν → x ≤ 2 * y - k + e + 1 / 500 → 0 ≤ c → c ≤ x →
      w ≤ 1 / 100000 → b ≤ Z ^ w →
      8 / 125 ≤ d → 0 ≤ w + y - d → η ≤ 7 / 2000 →
      ∀ (U : Finset O) (F : O → Finset O),
      (∀ u ∈ U, ∃ z ∈ F u, Z ^ c / 2 ≤ N[J[z]] ∧ N[J[z * u ^ 6]] ≤ Z ^ x) →
      (∀ u ∈ U, ∀ z ∈ F u, z ≠ 0 ∧ N[J[z]] ≤ Z ^ c) →
      ∀ P₁ P₂ : O → ProjectedProfile,
      (∀ u ∈ U, ∀ v, odd v → ‖(P₁ u).phase v‖ ≤ B) →
      (∀ u ∈ U, ∀ v, odd v → ‖(P₂ u).phase v‖ ≤ B) →
      ∀ weight : O → O → ℂ,
      (∀ u ∈ U, ∀ z ∈ F u, ‖weight u z‖ ≤ T * Z ^ (k - e - 2 * y - g + d + η)) →
      ‖∑ u ∈ U, ∑ z ∈ F u, weight u z *
        (projectedColumn χ D W₁ θ₁ (Z ^ (y-d)) (P₁ u) z *
          conj (projectedColumn χ D W₂ θ₂ (Z ^ (y-d)) (P₂ u) z))‖ ≤
        C * T * B ^ 2 * M ^ 2 * Z ^ (1 - r + 2999 / 20000 - g) := by
  let ε : ℝ := 1 / 1000000
  obtain ⟨C,hC,hOp⟩ := actual_gcd_tail_detector_exists ε (by norm_num [ε])
  refine ⟨393216 * C, by positivity, ?_⟩
  intro q χ D W₁ W₂ θ₁ θ₂ b M B T hM hB hT hWs₁ hWs₂ hMW₁ hMW₂
    Z k y g e ν x c w d η r hZ hk hr hrow hcol hg hg' he he' hν hx hc hcx hw hb
    hd hl hη U F hU hF P₁ P₂ hP₁ hP₂ weight hWeight
  let Y := Z ^ (y-d)
  let L := Z ^ (w+y-d)
  let R := Z ^ c
  let E := directDetectorEnvelope ε R L
  let E' := 512 * C * B ^ 2 * M ^ 2 * E * L
  let p := k - e - 2*y - g + d + η
  have hz := zero_lt_one.trans_le hZ
  have hY : 0 < Y := by positivity
  have hR : 1 ≤ R := Real.one_le_rpow hZ hc
  have hL : 1 ≤ L := Real.one_le_rpow hZ hl
  have hBY : b * Y ≤ L := by
    calc
      _ ≤ Z ^ w * Y := mul_le_mul_of_nonneg_right hb hY.le
      _ = L := by
        unfold Y L
        rw [← Real.rpow_add hz]
        congr 1
        ring
  have hE := directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hR) (zero_le_one.trans hL)
  have hE' : 0 ≤ E' := by
    unfold E'
    positivity
  let A (u z : O) := projectedColumn χ D W₁ θ₁ Y (P₁ u) z
  let B' (u z : O) := projectedColumn χ D W₂ θ₂ Y (P₂ u) z
  have hEnergy₁ (u : O) (hu : u ∈ U) : (∑ z ∈ F u, ‖A u z‖ ^ 2) ≤ E' :=
    projected_column_direct_bound_shift_free χ (by norm_num [ε]) hC.le hOp W₁ θ₁ b Y L R B M hY hR hL hBY
      hB hM hWs₁ hMW₁ D (P₁ u) (hP₁ u hu) (F u) (hF u hu)
  have hEnergy₂ (u : O) (hu : u ∈ U) : (∑ z ∈ F u, ‖B' u z‖ ^ 2) ≤ E' :=
    projected_column_direct_bound_shift_free χ (by norm_num [ε]) hC.le hOp W₂ θ₂ b Y L R B M hY hR hL hBY
      hB hM hWs₂ hMW₂ D (P₂ u) (hP₂ u hu) (F u) (hF u hu)
  have hcount := large_residual_column_product U F (Z^x) R (T * Z ^ p) E' hR
    (Real.rpow_le_rpow_of_exponent_le hZ hcx) (by positivity) hE' hU A B' weight hWeight hEnergy₁ hEnergy₂
  have hPower : Z ^ p * (Z^x / R) ^ (1 / 6 : ℝ) = Z ^ (p + (x-c)/6) := by
    dsimp only [R]
    rw [← Real.rpow_sub hz, ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
    congr 1
    ring
  have hBudget : Z ^ (p + (x-c)/6) * E * L ≤ 3 * Z ^ (1-r+2999/20000-g) := by
    have hEq : p + (x-c)/6 = k - e - 2*y - g + (x-c)/6 + d + η := by unfold p; ring
    rw [hEq]
    exact relaxed_broad_inverse_common_power hZ hr hν hrow hk hcol hg hg' he he' hd hx hcx hw hη
  calc
    _ ≤ 256 * (T * Z ^ p) * (Z^x / R) ^ (1 / 6 : ℝ) * E' := hcount
    _ = (131072 * C * T * B ^ 2 * M ^ 2) * (Z ^ (p + (x-c)/6) * E * L) := by
      dsimp only [E']
      rw [← hPower]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hBudget (by positivity)).trans_eq (by ring)

end

end GoldbachProjectedLargeDualBand

#print axioms GoldbachProjectedLargeDualBand.projected_relaxed_shift_free_secondary_band


