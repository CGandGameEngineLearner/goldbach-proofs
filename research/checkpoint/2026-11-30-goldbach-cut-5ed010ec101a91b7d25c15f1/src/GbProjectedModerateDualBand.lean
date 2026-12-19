import GbProjectedLargeDualBand

namespace GoldbachProjectedModerateDualBand

open OAI.ActualEisensteinCubic OAI.EisensteinEPrimaryPhase
open GoldbachProjectedLargeDualBand GoldbachFarPoissonScale
open scoped Classical BigOperators ComplexConjugate ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

/-- Large sixth-free residuals after a moderate divisor restriction. The
column scales use `y - j`, while the Poisson prefactor and cutoff retain the
original column scale `y`. -/
theorem projected_moderate_dual_band (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b μ : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hμ : 0 < μ) (hμ' : μ < 1 / 4) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W₁ W₂ : ℝ → ℂ,
      Function.support W₁ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₁ →
      Function.support W₂ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₂ → ∃ C : ℝ, 0 < C ∧
      ∀ (Z k y j x c t w η δ r M B θ₁ θ₂ : ℝ), 1 ≤ Z →
      497 / 500 ≤ k → k ≤ 99901 / 100000 → 199 / 200 ≤ y → y ≤ 1 →
      0 ≤ j → j ≤ 3 / 100 → x ≤ 2 * y - k + 3 / 1000 → 0 ≤ c → c ≤ x → t ≤ 7 / 2000 →
      w ≤ 1 / 100000 → b ≤ Z ^ w → η + δ ≤ 1 / 200 → r ≤ 23 / 10000 →
      0 ≤ M → 0 < B → ∀ (D : ℕ), b * Z ^ (y - j) ≤ D → ∀ (U : Finset O) (F : O → Finset O),
      (∀ u ∈ U, ∃ d ∈ F u, Z ^ c / 2 ≤ N[J[d]] ∧ N[J[d * u ^ 6]] ≤ Z ^ x) →
      (∀ u ∈ U, ∀ d ∈ F u, d ≠ 0 ∧ N[J[d]] ≤ Z ^ c ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[d]).count P < 6) →
      ∀ P₁ P₂ : O → ProjectedProfile,
      (∀ u ∈ U, L * N[J[(P₁ u).shift]] ≤ Z ^ t ∧ N[(P₁ u).mask] ^ (2 * μ) ≤ Z ^ δ ∧
        ∀ v, odd v → ‖(P₁ u).phase v‖ ≤ B) →
      (∀ u ∈ U, L * N[J[(P₂ u).shift]] ≤ Z ^ t ∧ N[(P₂ u).mask] ^ (2 * μ) ≤ Z ^ δ ∧
        ∀ v, odd v → ‖(P₂ u).phase v‖ ≤ B) →
      ∀ weight : O → O → ℂ,
      (∀ u ∈ U, ∀ d ∈ F u, ‖weight u d‖ ≤ M * Z ^ (k - 2 * y + j + η)) →
      ‖∑ u ∈ U, ∑ d ∈ F u, weight u d *
        (projectedColumn χ D W₁ θ₁ (Z ^ (y - j)) (P₁ u) d *
          conj (projectedColumn χ D W₂ θ₂ (Z ^ (y - j)) (P₂ u) d))‖ ≤
        C * M * B ^ 2 * ((1 + ‖θ₁‖) ^ degree * (1 + ‖θ₂‖) ^ degree) * Z ^ (1 - r + 663 / 4000) := by
  obtain ⟨L, hL, degree, h⟩ := projected_large_dual_band_of_power_bound q χ a b μ ha hb hμ hμ'
  refine ⟨L, hL, degree, ?_⟩
  intro W₁ W₂ hs₁ hW₁ hs₂ hW₂
  obtain ⟨C, hC, hh⟩ := h W₁ W₂ hs₁ hW₁ hs₂ hW₂
  refine ⟨C, hC, ?_⟩
  intro Z k y j x c t w η δ r M B θ₁ θ₂ hZ hk hk' hy hy' hj hj' hx hc hcx ht hw hbZ hη hr
  have hPower := moderate_common_divisor_energy (η := η + δ) hZ hk hk' hy hy' hj hj' hx hcx ht hw hη hr
  rw [show k - 2 * y + j + (x - c) / 6 + (η + δ) = (k - 2 * y + j + η) + (x - c) / 6 + δ by ring] at hPower
  exact hh Z (y - j) x c t w (k - 2 * y + j + η) δ (1 - r + 663 / 4000) M B θ₁ θ₂
    hZ (by linarith only [hy, hj']) hc hcx hbZ hPower

#print axioms projected_moderate_dual_band

/-- Fixed secondary keys retain their inverse ideal norm and a separate
power margin for the finite outer summation. -/
theorem projected_moderate_key_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b μ : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hμ : 0 < μ) (hμ' : μ < 1 / 4) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W₁ W₂ : ℝ → ℂ,
      Function.support W₁ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₁ →
      Function.support W₂ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₂ → ∃ C : ℝ, 0 < C ∧
      ∀ (Z k y j x c t w δ r M B θ₁ θ₂ : ℝ), 1 ≤ Z →
      497 / 500 ≤ k → k ≤ 99901 / 100000 → 199 / 200 ≤ y → y ≤ 1 →
      0 ≤ j → j ≤ 3 / 100 → x ≤ 2 * y - k + 3 / 1000 → 0 ≤ c → c ≤ x → t ≤ 7 / 2000 →
      w ≤ 1 / 100000 → b ≤ Z ^ w → δ ≤ 1 / 400 → r ≤ 23 / 10000 →
      0 ≤ M → 0 < B → ∀ (D : ℕ), b * Z ^ (y - j) ≤ D → ∀ (U : Finset O) (F : O → Finset O),
      (∀ u ∈ U, ∃ d ∈ F u, Z ^ c / 2 ≤ N[J[d]] ∧ N[J[d * u ^ 6]] ≤ Z ^ x) →
      (∀ u ∈ U, ∀ d ∈ F u, d ≠ 0 ∧ N[J[d]] ≤ Z ^ c ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[d]).count P < 6) →
      ∀ P₁ P₂ : O → ProjectedProfile,
      (∀ u ∈ U, L * N[J[(P₁ u).shift]] ≤ Z ^ t ∧ N[(P₁ u).mask] ^ (2 * μ) ≤ Z ^ δ ∧
        ∀ v, odd v → ‖(P₁ u).phase v‖ ≤ B) →
      (∀ u ∈ U, L * N[J[(P₂ u).shift]] ≤ Z ^ t ∧ N[(P₂ u).mask] ^ (2 * μ) ≤ Z ^ δ ∧
        ∀ v, odd v → ‖(P₂ u).phase v‖ ≤ B) →
      ∀ weight : O → O → ℂ,
      (∀ u ∈ U, ∀ d ∈ F u, ‖weight u d‖ ≤ M * Z ^ (k - 2 * y)) →
      ‖∑ u ∈ U, ∑ d ∈ F u, weight u d *
        (projectedColumn χ D W₁ θ₁ (Z ^ (y - j)) (P₁ u) d *
          conj (projectedColumn χ D W₂ θ₂ (Z ^ (y - j)) (P₂ u) d))‖ ≤
        C * M * B ^ 2 * ((1 + ‖θ₁‖) ^ degree * (1 + ‖θ₂‖) ^ degree) *
          (Z ^ (1 - r + 663 / 4000) / (Z ^ j * Z ^ (1 / 400 : ℝ))) := by
  obtain ⟨L, hL, degree, h⟩ := projected_moderate_dual_band q χ a b μ ha hb hμ hμ'
  refine ⟨L, hL, degree, ?_⟩
  intro W₁ W₂ hs₁ hW₁ hs₂ hW₂
  obtain ⟨C, hC, hh⟩ := h W₁ W₂ hs₁ hW₁ hs₂ hW₂
  refine ⟨C, hC, ?_⟩
  intro Z k y j x c t w δ r M B θ₁ θ₂ hZ hk hk' hy hy' hj hj' hx hc hcx ht hw hbZ hδ hr hM hB
    D hD U F hU hF P₁ P₂ hP₁ hP₂ weight hW
  let P := Z ^ j * Z ^ (1 / 400 : ℝ)
  have hz := zero_lt_one.trans_le hZ
  have hp : 0 < P := mul_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hz _)
  have hWeight (u : O) (hu : u ∈ U) (d : O) (hd : d ∈ F u) :
      ‖weight u d‖ ≤ M / P * Z ^ (k - 2 * y + j + 1 / 400) := by
    refine (hW u hu d hd).trans_eq ?_
    rw [show Z ^ (k - 2 * y + j + 1 / 400) = Z ^ (k - 2 * y) * P by
      simp only [Real.rpow_add hz, P, mul_assoc]]
    field_simp [hp.ne']
  have hBound := hh Z k y j x c t w (1 / 400) δ r (M / P) B θ₁ θ₂
    hZ hk hk' hy hy' hj hj' hx hc hcx ht hw hbZ (by linarith only [hδ]) hr (div_nonneg hM hp.le) hB
    D hD U F hU hF P₁ P₂ hP₁ hP₂ weight hWeight
  exact hBound.trans_eq (by change _ = C * M * B ^ 2 * _ * (_ / P); ring)

#print axioms projected_moderate_key_bound

end GoldbachProjectedModerateDualBand
