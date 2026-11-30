import GbUniformGaussEnergy
import GbSexticCompletedDirect

namespace GoldbachGaussEnergyPowerScales

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (norm_at_least_one primaryGenerator squarefreeGaussCoefficient)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachSexticBandKernel (gaussAmplitude)
open GoldbachDampedMovingL2Scale GoldbachUniformGaussEnergy GoldbachSexticDirectDetector GoldbachSexticCompletedDirect
open scoped Classical BigOperators ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

private theorem damped_envelope_mono_upper_support {σ ε K b b' Y U : ℝ} (hε : 0 ≤ ε)
    (hK : 1 ≤ K) (hBY : 1 ≤ b * Y) (hY : 0 ≤ Y) (hb : b ≤ b') :
    dampedSixthEnvelope σ ε K b Y U ≤ dampedSixthEnvelope σ ε K b' Y U := by
  have hp : b * Y ≤ b' * Y := mul_le_mul_of_nonneg_right hb hY
  have hp₀ : 0 ≤ b * Y := zero_le_one.trans hBY
  have hpower : 0 ≤ 1 + 2 * ε := by linarith only [hε]
  unfold dampedSixthEnvelope
  apply add_le_add (le_refl _)
  apply div_le_div_of_nonneg_right _ (sq_nonneg U)
  exact mul_le_mul (directDetectorEnvelope_mono_column hε hK hBY hp)
    (Real.rpow_le_rpow hp₀ hp hpower) (Real.rpow_nonneg hp₀ _)
    (directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hK) (hp₀.trans hp))

set_option maxHeartbeats 1100000 in
/-- A block may use smaller actual shifts than the cap allowed for all
blocks. Enlarging its residual norm cap to compensate leaves exactly the
same detector envelope and sixth-power radius for every block. -/
theorem actual_gauss_energy_power_scales (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (σ ε η : ℝ) (hσ : 1 / 20 < σ) (hσ' : σ ≤ 1 / 4)
    (hε : 0 < ε) (hη : 0 < η) (hη' : η < 1 / 4) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W → ∃ C : ℝ, 0 < C ∧
      ∀ (θ Z y t c w : ℝ), 1 ≤ Z → 0 ≤ y → 0 ≤ c → b ≤ Z ^ w →
      ∀ (s : O), s ≠ 0 → L * N[J[s]] ≤ Z ^ t →
      ∀ (D : ℕ), b * Z ^ y ≤ D → ∀ T : Finset O,
      (∀ d ∈ T, d ≠ 0 ∧ N[J[d]] ≤ Z ^ c ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[d]).count P < 6) →
      ∀ (M : Id), M ≠ 0 → ∀ (right : Bool) (G : Coord → ℂ) (B : ℝ),
      0 < B → (∀ r, odd r → ‖G r‖ ≤ B) →
      let u := ((1 + σ) * y - (t + c)) / 6
      (∑ d ∈ T, ‖∑ I ∈ outsideSquarefreeIdeals (primeSupport M ∪ reflectionExcludedPrimes q) D,
        squarefreeGaussCoefficient I * gaussAmplitude right I * χ I.absNorm * idealRowHom (s * d) I *
          G (residue (primaryGenerator I)) * normTwistedSource W θ (N[I] / Z ^ y)‖ ^ 2) ≤
        C * (1 + ‖θ‖) ^ degree * (B ^ 2 *
          dampedSixthEnvelope σ ε (Z ^ (t + c)) (Z ^ w) (Z ^ y) (Z ^ u) * N[M] ^ (2 * η)) := by
  obtain ⟨L, hL, degree, hBound⟩ := actual_gauss_energy_polynomial_height q χ a b ha hb σ ε η hσ hσ' hε hη hη'
  refine ⟨L, hL, degree, ?_⟩
  intro W hs hW
  obtain ⟨C, hC, h⟩ := hBound W hs hW
  refine ⟨C, hC, ?_⟩
  intro θ Z y t c w hZ hy hc hw s hS hShift D hD T hT M hM right G B hB hG
  let P := L * N[J[s]]
  let K := Z ^ (t + c) / P
  let u := ((1 + σ) * y - (t + c)) / 6
  have hz := zero_lt_one.trans_le hZ
  have hY1 : 1 ≤ Z ^ y := Real.one_le_rpow hZ hy
  have hZc : 1 ≤ Z ^ c := Real.one_le_rpow hZ hc
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hL
    (norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr hS))
  have hPp := zero_lt_one.trans_le hP
  have hPK : P * K = Z ^ (t + c) := by
    dsimp only [K]
    rw [mul_comm P, div_mul_cancel₀ _ hPp.ne']
  have hK : Z ^ c ≤ K := by
    apply (le_div_iff₀ hPp).mpr
    rw [Real.rpow_add hz]
    exact (mul_le_mul_of_nonneg_left hShift (zero_le_one.trans hZc)).trans_eq (mul_comm ..)
  have hRadius : Z ^ (t + c) * (Z ^ u) ^ 6 = (Z ^ y) ^ (1 + σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le, ← Real.rpow_add hz, ← Real.rpow_mul hz.le]
    congr 1
    dsimp only [u]
    push_cast
    ring
  have hSize : 1 ≤ Z ^ (t + c) := hPK ▸ one_le_mul_of_one_le_of_one_le hP (hZc.trans hK)
  let i : GaussEnergyIndex b σ L := ⟨s, hS, D, Z ^ y, zero_lt_one.trans_le hY1, hD, Z ^ u,
    Real.rpow_pos_of_pos hz _, K, hZc.trans hK, by change P * K * (Z ^ u) ^ 6 ≤ _; rw [hPK, hRadius],
    T, (fun d hd => ⟨(hT d hd).1, (hT d hd).2.1.trans hK, (hT d hd).2.2⟩), M, hM, right, G, B, hB, hG⟩
  have hEnv := damped_envelope_mono_upper_support (σ := σ) (U := Z ^ u) hε.le hSize
    (one_le_mul_of_one_le_of_one_le hb hY1) (zero_le_one.trans hY1) hw
  have hW := h θ i
  change _ ≤ C * (1 + ‖θ‖) ^ degree *
    (B ^ 2 * dampedSixthEnvelope σ ε (P * K) b (Z ^ y) (Z ^ u) * N[M] ^ (2 * η)) at hW
  rw [hPK] at hW
  exact hW.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEnv (sq_nonneg B))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity))

#print axioms actual_gauss_energy_power_scales

end GoldbachGaussEnergyPowerScales
