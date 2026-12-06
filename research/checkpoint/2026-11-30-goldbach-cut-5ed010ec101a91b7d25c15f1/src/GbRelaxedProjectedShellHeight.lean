import GbProjectedPrefixOuterBounds
import GbRelaxedActualAllKeys

namespace GoldbachRelaxedProjectedShellHeight

open OAI OAI.ActualEisensteinCubic OAI.EisensteinEPrimaryPhase OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (Supported)
open GoldbachActualSixthProjectionMask GoldbachProjectedRayNormColumns
open GoldbachActualModerateProjectedKeys GoldbachRelaxedActualAllKeys
open GoldbachProjectedLargeDualBand GoldbachProjectedCommonDivisor
open GoldbachPoissonColumnWindowNormalization
open GoldbachProjectedPrefixOuterBounds GoldbachIntegratedFourierBudget
open UniqueFactorizationMonoid (normalizedFactors)
open scoped Classical BigOperators ComplexConjugate ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

set_option maxHeartbeats 1600000 in
/-- The ray sum over one physical divisor and residual shell has a common
integrable envelope, with the original height twist retained. -/
theorem relaxed_shell_projected_height_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W₁ W₂ : ℝ → ℂ,
      Function.support W₁ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₁ →
      Function.support W₂ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₂ →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Z k y x c w ν g e j r M θ η : ℝ), 1 < Z →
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
      ∀ A : Coord → Coord → O → O → ℂ,
      (∀ r₁ r₂ u, u ∈ U → ∀ d ∈ F u, ‖A r₁ r₂ u d‖ ≤ M * heightDensity (2 * degree) η) →
      ‖∑ r₁ : Coord, ∑ r₂ : Coord, ∑ u ∈ U, ∑ d ∈ F u,
        actualKeyWeight χ Q (f ^ 2 * l * v ^ 2)
          (Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y)) (A r₁ r₂) u d *
        (projectedColumn χ D (reciprocalSqrtWindow W₁) (-η + θ) (Z ^ y / N[Q])
            (removeCommon hQ.1 (rayProject (P₁ u) r₁)) d *
          conj (projectedColumn χ D (reciprocalSqrtWindow W₂) (η + θ) (Z ^ y / N[Q])
            (removeCommon hQ.1 (rayProject (P₂ u) r₂)) d))‖ ≤
        ((C * M * (1 + ‖θ‖) ^ (2 * degree) * Z ^ (1 - r + 2999 / 20000)) /
          (Z ^ (1 / 400 : ℝ) * Z ^ g * N[Q])) *
            ((1 + ‖η‖) ^ (2 * degree) * heightDensity (2 * degree) η) := by
  obtain ⟨L, hL, degree, hKey⟩ := actual_relaxed_all_projected_keys q χ a b ha hb
  refine ⟨L, hL, degree, ?_⟩
  intro W₁ W₂ hs₁ hW₁ hs₂ hW₂
  obtain ⟨C, hC, hKeyW⟩ := hKey W₁ W₂ hs₁ hW₁ hs₂ hW₂
  let R : ℝ := (Fintype.card Coord : ℝ) * Fintype.card Coord
  refine ⟨(R + 1) * C, by positivity, ?_⟩
  intro Z k y x c w ν g e j r M θ η hZ hk hr hrow hy hcol hν hν' hg hg' he heg
    hj hx hc hcx hw hbZ hM hLZ D hD G Q hQ hG hQZ s f v l hl hDiv hf hs U F hU hF
    P₁ P₂ hP₁ hP₂ A hA
  let p := Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y)
  let E := Z ^ (1 - r + 2999 / 20000) / (N[Q] * Z ^ (1 / 400 : ℝ) * Z ^ g)
  let value (r₁ r₂ : Coord) : ℂ :=
    ∑ u ∈ U, ∑ d ∈ F u, actualKeyWeight χ Q (f ^ 2 * l * v ^ 2) p (A r₁ r₂) u d *
      (projectedColumn χ D (reciprocalSqrtWindow W₁) (-η + θ) (Z ^ y / N[Q])
          (removeCommon hQ.1 (rayProject (P₁ u) r₁)) d *
        conj (projectedColumn χ D (reciprocalSqrtWindow W₂) (η + θ) (Z ^ y / N[Q])
          (removeCommon hQ.1 (rayProject (P₂ u) r₂)) d))
  have hRaw (r₁ r₂ : Coord) :
      ‖value r₁ r₂‖ ≤ (C * M * E) * heightDensity (2 * degree) η *
        ((1 + ‖-η + θ‖) ^ degree * (1 + ‖η + θ‖) ^ degree) :=
    (hKeyW Z k y x c w ν g e j r (M * heightDensity (2 * degree) η) (-η + θ) (η + θ)
      hZ hk hr hrow hy hcol hν hν' hg hg' he heg hj hx hc hcx hw hbZ
      (mul_nonneg hM (heightDensity_nonneg _ _)) hLZ D hD G Q hQ hG hQZ s f v l hl hDiv hf hs U F hU hF
      P₁ P₂ hP₁ hP₂ r₁ r₂ _ (hA r₁ r₂)).trans_eq (by unfold E; ring)
  let H := (1 + ‖η‖) ^ (2 * degree) * heightDensity (2 * degree) η
  let K := (1 + ‖θ‖) ^ (2 * degree)
  have hSum : ‖∑ r₁ : Coord, ∑ r₂ : Coord, value r₁ r₂‖ ≤
      (R * (C * M * E) * K) * H := by
    have h := ray_pair_height_sum (Finset.univ : Finset Coord) (Finset.univ : Finset Coord)
      value (C * M * E) θ η degree (by positivity) (fun u _ v _ => hRaw u v)
    simpa only [R, H, K, Finset.card_univ] using h
  change ‖∑ r₁ : Coord, ∑ r₂ : Coord, value r₁ r₂‖ ≤ _
  refine hSum.trans ?_
  calc
    _ ≤ ((R + 1) * (C * M * E) * K) * H := by
      have hH : 0 ≤ H := mul_nonneg (by positivity) (heightDensity_nonneg _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)) hH
    _ = _ := by unfold E H K; ring

#print axioms relaxed_shell_projected_height_bound

end GoldbachRelaxedProjectedShellHeight
