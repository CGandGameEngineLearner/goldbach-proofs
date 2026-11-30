import GbRelaxedActualModerateKey
import GbRelaxedActualBroadKey

namespace GoldbachRelaxedActualAllKeys

open OAI OAI.ActualEisensteinCubic OAI.EisensteinEPrimaryPhase OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (Supported)
open GoldbachActualSixthProjectionMask GoldbachProjectedRayNormColumns
open GoldbachActualModerateProjectedKeys GoldbachRelaxedActualModerateKey GoldbachRelaxedActualBroadKey
open GoldbachProjectedLargeDualBand GoldbachProjectedCommonDivisor
open GoldbachPoissonColumnWindowNormalization
open UniqueFactorizationMonoid (normalizedFactors)
open scoped Classical BigOperators ComplexConjugate ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

set_option maxHeartbeats 1600000 in
/-- Both moderate and broad secondary bands retain the reciprocal common-ideal factor. -/
theorem actual_relaxed_all_projected_keys (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W₁ W₂ : ℝ → ℂ,
      Function.support W₁ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₁ →
      Function.support W₂ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₂ →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Z k y x c w ν g e j r M θ₁ θ₂ : ℝ), 1 < Z →
      7 / 8 ≤ k → 0 ≤ r → k + 2 * r ≤ 991 / 1000 →
      7 / 8 ≤ y → y + g + ν + r ≤ 1 →
      0 ≤ ν → ν ≤ 7 / 100 → 0 ≤ g → g ≤ 3 / 100 → 0 ≤ e → e ≤ g →
      0 ≤ j → x ≤ 2 * y - k + e + 1 / 500 → 0 ≤ c → c ≤ x →
      w ≤ 1 / 100000 → b ≤ Z ^ w → 0 ≤ M → L ≤ Z ^ (1 / 4000 : ℝ) →
      ∀ (D : ℕ), b * Z ^ y ≤ D → ∀ (G Q : Id) (hQ : Supported Q),
      N[G] ≤ Z ^ g → N[Q] = Z ^ j →
      ∀ (s f v l : O), l ≠ 0 → N[J[v]] * N[J[l]] = N[G] →
      N[J[f]] ≤ Z ^ ν → N[J[s]] ≤ Z ^ (3 / 50 : ℝ) →
      ∀ (U : Finset O) (F : O → Finset O),
      (∀ u ∈ U, ∃ d ∈ F u, Z ^ c / 2 ≤ N[J[d]] ∧ N[J[d * u ^ 6]] ≤ Z ^ x) →
      (∀ u ∈ U, ∀ d ∈ F u, d ≠ 0 ∧ N[J[d]] ≤ Z ^ c ∧ ∀ P : Id, (normalizedFactors J[d]).count P < 6) →
      ∀ P₁ P₂ : O → ProjectedProfile,
      (∀ u ∈ U, (P₁ u).shift = f ^ 2 * l * v ^ 2 ∧ (P₁ u).mask = actualProjectionMask G s u ∧
        ∀ v, odd v → ‖(P₁ u).phase v‖ ≤ 1) →
      (∀ u ∈ U, (P₂ u).shift = f ^ 2 * l * v ^ 2 ∧ (P₂ u).mask = actualProjectionMask G s u ∧
        ∀ v, odd v → ‖(P₂ u).phase v‖ ≤ 1) →
      ∀ (r₁ r₂ : Coord) (A : O → O → ℂ), (∀ u ∈ U, ∀ d ∈ F u, ‖A u d‖ ≤ M) →
      ‖∑ u ∈ U, ∑ d ∈ F u, actualKeyWeight χ Q (f ^ 2 * l * v ^ 2)
        (Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y)) A u d *
        (projectedColumn χ D (reciprocalSqrtWindow W₁) θ₁ (Z ^ y / N[Q])
            (removeCommon hQ.1 (rayProject (P₁ u) r₁)) d *
          conj (projectedColumn χ D (reciprocalSqrtWindow W₂) θ₂ (Z ^ y / N[Q])
            (removeCommon hQ.1 (rayProject (P₂ u) r₂)) d))‖ ≤
        C * M * ((1 + ‖θ₁‖) ^ degree * (1 + ‖θ₂‖) ^ degree) *
          (Z ^ (1 - r + 2999 / 20000) / (N[Q] * Z ^ (1 / 400 : ℝ) * Z ^ g)) := by
  obtain ⟨L, hL, degree, hModerate⟩ := actual_relaxed_moderate_projected_key q χ a b ha hb
  refine ⟨L, hL, degree, ?_⟩
  intro W₁ W₂ hs₁ hW₁ hs₂ hW₂
  obtain ⟨C₁, hC₁, hM₁⟩ := hModerate W₁ W₂ hs₁ hW₁ hs₂ hW₂
  obtain ⟨C₂, hC₂, hM₂⟩ := actual_relaxed_broad_projected_key χ a b ha W₁ W₂ hs₁ hW₁ hs₂ hW₂
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro Z k y x c w ν g e j r M θ₁ θ₂ hZ hk hr hrow hy hcol hν hν' hg hg' he heg
    hj hx hc hcx hw hbZ hM hLZ D hD G Q hQ hG hQZ s f v l hl hDiv hf hs U F hU hF
    P₁ P₂ hP₁ hP₂ r₁ r₂ A hA
  by_cases hj' : j ≤ 13 / 200
  · have hD' : b * Z ^ (y - j) ≤ D :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hZ.le (sub_le_self _ hj)) (zero_le_one.trans hb)).trans hD
    have h := hM₁ Z k y x c w ν g e j r M θ₁ θ₂ hZ.le hk hrow hy hcol
      hν hν' hg hg' he heg hj hj' hx hc hcx hw hbZ hr hM hLZ
      D hD' G Q hQ hG hQZ s f v l hl hDiv hf hs U F hU hF P₁ P₂ hP₁ hP₂ r₁ r₂ A hA
    refine h.trans ?_
    gcongr
    exact le_add_of_nonneg_right hC₂.le
  · have h := hM₂ Z k y x c w ν g e j r M θ₁ θ₂ hZ (by linarith only [hk]) hr hrow hcol hν hg hg'
      he heg (by linarith only [lt_of_not_ge hj']) hx hc hcx hw hbZ hM D G Q hQ hG hQZ
      f v l hl hDiv hf U F hU (fun u hu d hd => ⟨(hF u hu d hd).1, (hF u hu d hd).2.1⟩)
      P₁ P₂ (fun u hu => ⟨(hP₁ u hu).1, (hP₁ u hu).2.2⟩)
      (fun u hu => ⟨(hP₂ u hu).1, (hP₂ u hu).2.2⟩) r₁ r₂ A hA
    refine h.trans ?_
    have h₁ : (1 : ℝ) ≤ (1 + ‖θ₁‖) ^ degree :=
      one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have h₂ : (1 : ℝ) ≤ (1 + ‖θ₂‖) ^ degree :=
      one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have h₁₂ := one_le_mul_of_one_le_of_one_le h₁ h₂
    calc
      _ ≤ ((C₁ + C₂) * M) *
          (Z ^ (1 - r + 2999 / 20000) / (N[Q] * Z ^ (1 / 400 : ℝ) * Z ^ g)) := by
        gcongr
        exact le_add_of_nonneg_left hC₁.le
      _ ≤ _ := by
        conv_lhs => rw [← mul_one ((C₁ + C₂) * M)]
        gcongr

#print axioms actual_relaxed_all_projected_keys

end GoldbachRelaxedActualAllKeys
