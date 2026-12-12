import GbSmoothedRowMajorant
import GbActualLargeGramTail

namespace GoldbachActualHalfDiskReceiver

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (fixedBadPrimes)
open OAI.SecondPassArithmetic (firstFrequencyDisk)
open GoldbachSexticDirectDetector GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open GoldbachActualFarGramPoissonArithmetic GoldbachActualLargeGramDetector
open GoldbachSmoothedRowMajorant
open scoped BigOperators Classical SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

noncomputable def smallCommonDual (Φ : 𝓢(ℝ, ℂ)) (Z K : ℝ) (cols : Finset Id) (c : Id → ℂ) : ℂ :=
  ∑ G ∈ (gcdIndices cols).filter (fun G => N[G] < Z ^ (17 / 20000 : ℝ)),
    ∑ p ∈ residualPairs cols G, (c (G * p.1) * star (c (G * p.2))) * dualPairKernel Φ K G p.1 p.2

set_option maxHeartbeats 1400000 in
/-- The finite weighted Gram receives the remaining small-common-factor
Poisson bound. The diagonal and the large-common-factor part have already
been accounted for at the normalized row scale. -/
theorem normalized_weighted_energy_of_smallCommonDual :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
      (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m f : O) (W : ℝ → ℂ) (b X M Z k ell r : ℝ),
      0 < X → 1 ≤ Z → 0 ≤ k → 0 ≤ r → k + 2 * r ≤ 99901 / 100000 →
      17 / 20000 ≤ ell → ell + r ≤ 1 + 1 / 100000 → b * X = Z ^ ell →
      0 ≤ M → (∀ t, ‖W t‖ ≤ M) →
      ∀ (v : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (Cw B : ℝ), 0 ≤ Cw →
      (∀ t, Φ t = (v t : ℂ)) → Function.support Φ ⊆ Set.Iic 1 →
      (∀ t, 0 ≤ v t ∧ v t ≤ Cw) →
      let cols := outsideColumns S D b X
      let coef := outsideCoefficient S Ψ m f W X
      let K := Z ^ k
      ‖smallCommonDual Φ Z K cols coef‖ / X ≤ B →
      energy (disk K) cols (radialWeight v K) coef / X ≤
        C * Cw * b * M ^ 2 * Z ^ (1 - r + 663 / 4000) + B := by
  obtain ⟨C₁, hC₁, hLarge⟩ := actual_large_gcd_tail_budget
  refine ⟨16384 + C₁, by positivity, ?_⟩
  intro S D hbad Ψ hΨ m f W b X M Z k ell r hX hZ hk hr hrow hell hcol hYX
    hM hWM v Φ Cw B hCw hΦ hCut hv
  let cols := outsideColumns S D b X
  let coef := outsideCoefficient S Ψ m f W X
  let K := Z ^ k
  let w := radialWeight v K
  let E := Z ^ (1 - r + 663 / 4000)
  change ‖smallCommonDual Φ Z K cols coef‖ / X ≤ B →
    energy (disk K) cols w coef / X ≤ (16384 + C₁) * Cw * b * M ^ 2 * E + B
  intro hSmall
  have hK : 1 ≤ K := Real.one_le_rpow hZ hk
  have hBX : 1 ≤ b * X := hYX ▸ Real.one_le_rpow hZ (by linarith only [hell])
  have hb : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans_le hBX) hX.le
  have hW (z : O) : 0 ≤ w z ∧ w z ≤ Cw := hv _
  have hCard : ((disk K).card : ℝ) ≤ 128 * K := OAI.SixthPowerAverage.averagingRows_card K hK
  have hMass : (∑ z ∈ disk K, w z) ≤ 128 * K * Cw := by
    calc
      _ ≤ ∑ _z ∈ disk K, Cw := Finset.sum_le_sum (fun z _ => (hW z).2)
      _ = ((disk K).card : ℝ) * Cw := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hCw
  have hCoef : (∑ I ∈ cols, ‖coef I‖ ^ 2) ≤ 128 * (b * X) * M ^ 2 := by
    simpa only [outsideColumnCap, max_eq_right hBX] using
      outsideCoefficient_mass_le S D hbad Ψ hΨ m f W b X M hM hWM
  have hKE : K ≤ E := Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hr, hrow])
  have hDiag : diagonal (disk K) cols w coef / X ≤ 16384 * Cw * b * M ^ 2 * E := by
    apply (div_le_iff₀ hX).mpr
    calc
      _ ≤ (128 * K * Cw) * ∑ I ∈ cols, ‖coef I‖ ^ 2 :=
        diagonal_le _ _ _ _ (fun z _ => (hW z).1) _ hMass
      _ ≤ (128 * E * Cw) * (128 * (b * X) * M ^ 2) := by
        gcongr
      _ = _ := by ring
  let groups := (gcdIndices cols).filter (fun G => Z ^ (17 / 20000 : ℝ) ≤ N[G])
  let raw (G : Id) := ∑ p ∈ residualPairs cols G, pairContribution (disk K) w coef (G * p.1, G * p.2)
  have hLarge₁ : (∑ G ∈ groups, ‖raw G‖) / X ≤ C₁ * Cw * b * M ^ 2 * E :=
    hLarge S D hbad Ψ hΨ m f W b X M Cw Z k ell r hX hZ hk hr hrow hell hcol hYX
      hM hCw hWM w (fun z _ => hW z)
  have hRaw : (∑ G ∈ groups, raw G).re / X ≤ C₁ * Cw * b * M ^ 2 * E :=
    (div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans (norm_sum_le _ _)) hX.le).trans hLarge₁
  have hS : (smallCommonDual Φ Z K cols coef).re / X ≤ B :=
    (div_le_div_of_nonneg_right (Complex.re_le_norm _) hX.le).trans hSmall
  have hSplit : energy (disk K) cols w coef =
      diagonal (disk K) cols w coef + (smallCommonDual Φ Z K cols coef).re + (∑ G ∈ groups, raw G).re := by
    simpa only [smallCommonDual, not_lt] using
      weighted_outside_energy_eq_diagonal_add_split S D hbad Ψ m f W b X K
        (zero_lt_one.trans_le hK) v Φ hΦ hCut (fun G => N[G] < Z ^ (17 / 20000 : ℝ))
  rw [hSplit, add_div, add_div]
  calc
    _ ≤ (16384 * Cw * b * M ^ 2 * E + B) + C₁ * Cw * b * M ^ 2 * E :=
      add_le_add (add_le_add hDiag hS) hRaw
    _ = _ := by ring

#print axioms normalized_weighted_energy_of_smallCommonDual

end GoldbachActualHalfDiskReceiver
