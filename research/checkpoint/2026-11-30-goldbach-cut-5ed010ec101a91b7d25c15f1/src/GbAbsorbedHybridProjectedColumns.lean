import GbProjectedLargeDualBand
import GbHybridProjectedTerminalBudget
import GbAbsorbedConjugatedGaussEnergy

namespace GoldbachAbsorbedHybridProjectedColumns

open GoldbachProjectedLargeDualBand GoldbachHybridProjectedTerminalBudget
open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachConjugatedGaussEnergy GoldbachActualDualGaussRaySaving
open GoldbachDampedMovingL2Scale GoldbachDualResidualBandTransfer GoldbachFarPoissonScale
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

set_option maxHeartbeats 1700000 in
/-- The projected original dual columns give the large-sixth-free-residual
estimate. The allowed mask growth shares the same exponent budget as the
Poisson prefactor, including when the two projections have different masks. -/
theorem projected_dual_band_of_absorbed_envelope (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b μ σ ε : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hμ : 0 < μ) (hμ' : μ < 1 / 4)
    (hσ : 1 / 20 < σ) (hσ' : σ ≤ 1 / 4) (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W₁ W₂ : ℝ → ℂ,
      Function.support W₁ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₁ →
      Function.support W₂ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₂ → ∃ C : ℝ, 0 < C ∧
      ∀ (Z y x c t w s δ o M B θ₁ θ₂ : ℝ), 1 ≤ Z → 0 ≤ y → 0 ≤ c → c ≤ x → b ≤ Z ^ w →
      (Z ^ (s + (x - c) / 6 + δ) * dampedSixthEnvelope σ ε
        (Z ^ c) (Z ^ w) (Z ^ y) (Z ^ (((1 + σ) * y - (t + c)) / 6)) ≤ 4 * Z ^ o) →
      0 ≤ M → 0 < B → ∀ (D : ℕ), b * Z ^ y ≤ D → ∀ (U : Finset O) (F : O → Finset O),
      (∀ u ∈ U, ∃ d ∈ F u, Z ^ c / 2 ≤ N[J[d]] ∧ N[J[d * u ^ 6]] ≤ Z ^ x) →
      (∀ u ∈ U, ∀ d ∈ F u, d ≠ 0 ∧ N[J[d]] ≤ Z ^ c ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[d]).count P < 6) →
      ∀ P₁ P₂ : O → ProjectedProfile,
      (∀ u ∈ U, L * N[J[(P₁ u).shift]] ≤ Z ^ t ∧ N[(P₁ u).mask] ^ (2 * μ) ≤ Z ^ δ ∧
        ∀ v, odd v → ‖(P₁ u).phase v‖ ≤ B) →
      (∀ u ∈ U, L * N[J[(P₂ u).shift]] ≤ Z ^ t ∧ N[(P₂ u).mask] ^ (2 * μ) ≤ Z ^ δ ∧
        ∀ v, odd v → ‖(P₂ u).phase v‖ ≤ B) →
      ∀ weight : O → O → ℂ,
      (∀ u ∈ U, ∀ d ∈ F u, ‖weight u d‖ ≤ M * Z ^ s) →
      ‖∑ u ∈ U, ∑ d ∈ F u, weight u d *
        (projectedColumn χ D W₁ θ₁ (Z ^ y) (P₁ u) d *
          conj (projectedColumn χ D W₂ θ₂ (Z ^ y) (P₂ u) d))‖ ≤
        C * M * B ^ 2 * ((1 + ‖θ₁‖) ^ degree * (1 + ‖θ₂‖) ^ degree) * Z ^ o := by
  obtain ⟨L, hL, degree, h⟩ := GoldbachAbsorbedConjugatedGaussEnergy.conjugated_gauss_absorbed_energy_power_scales q χ a b ha hb σ ε μ
    hσ hσ' hε hμ hμ'
  refine ⟨L, hL, degree, ?_⟩
  intro W₁ W₂ hs₁ hW₁ hs₂ hW₂
  obtain ⟨C₁, hC₁, h₁⟩ := h W₁ hs₁ hW₁
  obtain ⟨C₂, hC₂, h₂⟩ := h W₂ hs₂ hW₂
  refine ⟨1024 * (C₁ + C₂), by positivity, ?_⟩
  intro Z y x c t w s δ o M B θ₁ θ₂ hZ hy hc hcx hbZ hPower hM hB D hD
    U F hU hF P₁ P₂ hP₁ hP₂ weight hWeight
  let p (θ : ℝ) := (1 + ‖θ‖) ^ degree
  let C' := (C₁ + C₂) * B ^ 2 * (p θ₁ * p θ₂)
  let H := Z ^ δ
  let Hc : ℂ := (Real.sqrt H : ℂ)
  let A (u d : O) := projectedColumn χ D W₁ θ₁ (Z ^ y) (P₁ u) d
  let B' (u d : O) := projectedColumn χ D W₂ θ₂ (Z ^ y) (P₂ u) d
  let E := dampedSixthEnvelope σ ε (Z ^ c) (Z ^ w) (Z ^ y)
    (Z ^ (((1 + σ) * y - (t + c)) / 6))
  have hz := zero_lt_one.trans_le hZ
  have hH : 0 < H := Real.rpow_pos_of_pos hz _
  have hHc : Hc ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hH).ne'
  have hE : 0 ≤ E := by
    exact dampedSixthEnvelope_nonneg σ ε _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
  have hC' : 0 ≤ C' := by unfold C' p; positivity
  have hθ (θ : ℝ) : 1 ≤ p θ := one_le_pow₀ (by linarith only [norm_nonneg θ])
  have hScale (Q : O → O → ℂ) (u : O) :
      (∑ d ∈ F u, ‖Q u d‖ ^ 2) ≤ C' * E * H → (∑ d ∈ F u, ‖Q u d / Hc‖ ^ 2) ≤ C' * E := by
    intro hQ
    simp only [norm_div, Hc, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg H), div_pow,
      Real.sq_sqrt hH.le]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hH).mpr hQ
  have hEnergy₁ (u : O) (hu : u ∈ U) : (∑ d ∈ F u, ‖A u d / Hc‖ ^ 2) ≤ C' * E := by
    apply hScale
    obtain ⟨hshift, hmask, hphase⟩ := hP₁ u hu
    have hThis := h₁ θ₁ Z y t c w hZ hy hc hbZ (P₁ u).shift (P₁ u).shift_ne_zero
      hshift D hD (F u) (hF u hu) (P₁ u).mask (P₁ u).mask_ne_zero (P₁ u).right (P₁ u).phase B hB hphase
    have hMain : C₁ * p θ₁ ≤ (C₁ + C₂) * (p θ₁ * p θ₂) := by
      have hp₁ := zero_le_one.trans (hθ θ₁)
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) hp₁).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp₁ (hθ θ₂)) (by positivity))
    exact hThis.trans (show C₁ * p θ₁ * (B ^ 2 * E * N[(P₁ u).mask] ^ (2 * μ)) ≤ C' * E * H from
      calc
        _ = (C₁ * p θ₁) * (B ^ 2 * E) * N[(P₁ u).mask] ^ (2 * μ) := by ring
        _ ≤ ((C₁ + C₂) * (p θ₁ * p θ₂)) * (B ^ 2 * E) * H := mul_le_mul
          (mul_le_mul_of_nonneg_right hMain (by positivity)) hmask (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = _ := by unfold C'; ring)
  have hEnergy₂ (u : O) (hu : u ∈ U) : (∑ d ∈ F u, ‖B' u d / Hc‖ ^ 2) ≤ C' * E := by
    apply hScale
    obtain ⟨hshift, hmask, hphase⟩ := hP₂ u hu
    have hThis := h₂ θ₂ Z y t c w hZ hy hc hbZ (P₂ u).shift (P₂ u).shift_ne_zero
      hshift D hD (F u) (hF u hu) (P₂ u).mask (P₂ u).mask_ne_zero (P₂ u).right (P₂ u).phase B hB hphase
    have hMain : C₂ * p θ₂ ≤ (C₁ + C₂) * (p θ₁ * p θ₂) := by
      have hp₂ := zero_le_one.trans (hθ θ₂)
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hp₂).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp₂ (hθ θ₁)) (by positivity))
    exact hThis.trans (show C₂ * p θ₂ * (B ^ 2 * E * N[(P₂ u).mask] ^ (2 * μ)) ≤ C' * E * H from
      calc
        _ = (C₂ * p θ₂) * (B ^ 2 * E) * N[(P₂ u).mask] ^ (2 * μ) := by ring
        _ ≤ ((C₁ + C₂) * (p θ₁ * p θ₂)) * (B ^ 2 * E) * H := mul_le_mul
          (mul_le_mul_of_nonneg_right hMain (by positivity)) hmask (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = _ := by unfold C'; ring)
  have hWeight' (u : O) (hu : u ∈ U) (d : O) (hd : d ∈ F u) :
      ‖(H : ℂ) * weight u d‖ ≤ M * Z ^ (s + δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hH.le]
    apply (mul_le_mul_of_nonneg_left (hWeight u hu d hd) hH.le).trans_eq
    dsimp only [H]
    rw [mul_left_comm, ← Real.rpow_add hz]
    congr 1
    ring
  have hStar : conj Hc = Hc := Complex.conj_ofReal _
  have hSquare : Hc * Hc = (H : ℂ) := by rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hH.le]
  have hCancel (u d : O) : (H : ℂ) * weight u d * ((A u d / Hc) * conj (B' u d / Hc)) =
      weight u d * (A u d * conj (B' u d)) := by
    rw [map_div₀, hStar, ← hSquare]
    field_simp [hHc]
  have hBound := large_residual_column_product U F (Z ^ x) (Z ^ c) (M * Z ^ (s + δ)) (C' * E)
    (Real.one_le_rpow hZ hc) (Real.rpow_le_rpow_of_exponent_le hZ hcx) (by positivity)
    (mul_nonneg hC' hE) hU
    (fun u d => A u d / Hc) (fun u d => B' u d / Hc) (fun u d => (H : ℂ) * weight u d) hWeight' hEnergy₁ hEnergy₂
  simp_rw [hCancel] at hBound
  have hScalePower : Z ^ (s + δ) * (Z ^ x / Z ^ c) ^ (1 / 6 : ℝ) = Z ^ (s + (x - c) / 6 + δ) := by
    rw [← Real.rpow_sub hz, ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
    congr 1
    ring
  apply hBound.trans
  calc
    _ = 256 * M * C' * ((Z ^ (s + δ) * (Z ^ x / Z ^ c) ^ (1 / 6 : ℝ)) * E) := by ring
    _ = 256 * M * C' * (Z ^ (s + (x - c) / 6 + δ) * E) := by rw [hScalePower]
    _ ≤ 256 * M * C' * (4 * Z ^ o) := mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = _ := by unfold C' p; ring

#print axioms projected_dual_band_of_absorbed_envelope

end GoldbachAbsorbedHybridProjectedColumns

