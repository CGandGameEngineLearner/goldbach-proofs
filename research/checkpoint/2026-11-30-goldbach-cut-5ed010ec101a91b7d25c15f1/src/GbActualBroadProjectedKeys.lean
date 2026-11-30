import GbActualModerateProjectedKeys
import GbProjectedBroadDualBound

namespace GoldbachActualBroadProjectedKeys

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CompletedHeight
open OAI.EisensteinEPrimaryPhase (Coord odd)
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes)
open OAI.CompletedGauss (norm_at_least_one)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachActualProjectedKeyScales GoldbachProjectedRayNormColumns
open GoldbachActualModerateProjectedKeys GoldbachProjectedLargeDualBand GoldbachProjectedCommonDivisor
open GoldbachPoissonColumnWindowNormalization
open scoped Classical BigOperators ComplexConjugate ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

private theorem projectedColumn_zero_of_short_window {q : ℕ} (χ : DirichletCharacter ℂ q)
    (D : ℕ) (W : ℝ → ℂ) {θ Y b : ℝ} (hY : 0 < Y) (hshort : b * Y < 1)
    (hs : Function.support W ⊆ Set.Iic b) (P : ProjectedProfile) (z : O) :
    projectedColumn χ D W θ Y P z = 0 := by
  unfold projectedColumn
  apply Finset.sum_eq_zero
  intro I hI
  have hbad : fixedBadPrimes ⊆ primeSupport P.mask ∪ reflectionExcludedPrimes q :=
    (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
  have hN := norm_at_least_one I (outsideSquarefree_admissible _ _ hbad I hI).1
  have hzero : normTwistedSource W θ (N[I] / Y) = 0 := by
    by_contra hn
    have h := ((normTwistedSource_support W θ).trans hs) hn
    exact (not_le_of_gt (hshort.trans_le hN)) ((div_le_iff₀ hY).mp h)
  rw [hzero, mul_zero]

set_option maxHeartbeats 1600000 in
/-- Broad secondary keys preserve the physical coefficient and carry the exact
reciprocal norm needed when summing over secondary ideals. -/
theorem actual_broad_projected_key {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (W₁ W₂ : ℝ → ℂ)
    (hs₁ : Function.support W₁ ⊆ Set.Icc a b) (hW₁ : ContDiff ℝ ∞ W₁)
    (hs₂ : Function.support W₂ ⊆ Set.Icc a b) (hW₂ : ContDiff ℝ ∞ W₂) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Z k y x c w ν g e j r M θ₁ θ₂ : ℝ), 1 < Z →
    497 / 500 ≤ k → 0 ≤ r → k + 2 * r ≤ 99901 / 100000 → y + g + ν + r ≤ 1 →
    0 ≤ ν → ν ≤ 77 / 100000 → 0 ≤ g → g ≤ 17 / 20000 → 0 ≤ e → e ≤ g →
    1 / 40 ≤ j → x ≤ 2 * y - k + e + 1 / 500 → 0 ≤ c → c ≤ x →
    w ≤ 1 / 100000 → b ≤ Z ^ w → 0 ≤ M →
    ∀ (D : ℕ) (G Q : Id) (hQ : Supported Q), N[G] ≤ Z ^ g → N[Q] = Z ^ j →
    ∀ (f v l : O), l ≠ 0 → N[J[v]] * N[J[l]] = N[G] → N[J[f]] ≤ Z ^ ν →
    ∀ (U : Finset O) (F : O → Finset O),
    (∀ u ∈ U, ∃ d ∈ F u, Z ^ c / 2 ≤ N[J[d]] ∧ N[J[d * u ^ 6]] ≤ Z ^ x) →
    (∀ u ∈ U, ∀ d ∈ F u, d ≠ 0 ∧ N[J[d]] ≤ Z ^ c) →
    ∀ P₁ P₂ : O → ProjectedProfile,
    (∀ u ∈ U, (P₁ u).shift = f ^ 2 * l * v ^ 2 ∧ ∀ v, odd v → ‖(P₁ u).phase v‖ ≤ 1) →
    (∀ u ∈ U, (P₂ u).shift = f ^ 2 * l * v ^ 2 ∧ ∀ v, odd v → ‖(P₂ u).phase v‖ ≤ 1) →
    ∀ (r₁ r₂ : Coord) (A : O → O → ℂ), (∀ u ∈ U, ∀ d ∈ F u, ‖A u d‖ ≤ M) →
    ‖∑ u ∈ U, ∑ d ∈ F u, actualKeyWeight χ Q (f ^ 2 * l * v ^ 2)
      (Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y)) A u d *
      (projectedColumn χ D (reciprocalSqrtWindow W₁) θ₁ (Z ^ y / N[Q])
          (removeCommon hQ.1 (rayProject (P₁ u) r₁)) d *
        conj (projectedColumn χ D (reciprocalSqrtWindow W₂) θ₂ (Z ^ y / N[Q])
          (removeCommon hQ.1 (rayProject (P₂ u) r₂)) d))‖ ≤
      C * M * (Z ^ (1 - r + 663 / 4000) / (N[Q] * Z ^ (1 / 400 : ℝ))) := by
  obtain ⟨C, hC, hBand⟩ := projected_broad_secondary_divisor_band
  let V₁ := reciprocalSqrtWindow W₁
  let V₂ := reciprocalSqrtWindow W₂
  have hV₁ : Function.support V₁ ⊆ Set.Icc a b := (support_reciprocal_sqrt_window W₁).trans hs₁
  have hV₂ : Function.support V₂ ⊆ Set.Icc a b := (support_reciprocal_sqrt_window W₂).trans hs₂
  have hc₁ := (reciprocal_sqrt_window_smooth W₁ a b ha hs₁ hW₁).continuous
  have hc₂ := (reciprocal_sqrt_window_smooth W₂ a b ha hs₂ hW₂).continuous
  have hC₁ : HasCompactSupport V₁ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hV₁
  have hC₂ : HasCompactSupport V₂ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hV₂
  obtain ⟨B₁, hB₁⟩ := hC₁.exists_bound_of_continuous hc₁
  obtain ⟨B₂, hB₂⟩ := hC₂.exists_bound_of_continuous hc₂
  let B := max 1 (max B₁ B₂)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBW₁ (z : ℝ) : ‖V₁ z‖ ≤ B := (hB₁ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBW₂ (z : ℝ) : ‖V₂ z‖ ≤ B := (hB₂ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS₁ := hV₁.trans Set.Icc_subset_Iic_self
  have hS₂ := hV₂.trans Set.Icc_subset_Iic_self
  refine ⟨4 * C * B ^ 2, by positivity, ?_⟩
  intro Z k y x c w ν g e j r M θ₁ θ₂ hZ' hk hr hrow hcol hν hν' hg hg' he heg
    hj hx hc hcx hw hb hM D G Q hQ hG hQj f v l hl hDiv hf U F hU hF
    P₁ P₂ hP₁ hP₂ r₁ r₂ A hA
  have hZ := hZ'.le
  have hz := zero_lt_one.trans_le hZ
  have hY : Z ^ y / N[Q] = Z ^ (y - j) := by rw [hQj, Real.rpow_sub hz]
  simp only [hY]
  by_cases hlen : 0 ≤ w + y - j
  · let t := 2 * ν + 2 * g + 1 / 4000
    let T := M / (Z ^ (j + 1 / 400))
    let p := Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y)
    have ht : N[J[f ^ 2 * l * v ^ 2]] ≤ Z ^ t := by
      simpa only [one_mul] using actual_shift_key_cap Z 1 ν g hZ
        (Real.one_le_rpow hZ (by norm_num)) G f l v hl hDiv hf hG
    have hProfile (P : O → ProjectedProfile) (r' : Coord)
        (hP : ∀ u ∈ U, (P u).shift = f ^ 2 * l * v ^ 2 ∧ ∀ v, odd v → ‖(P u).phase v‖ ≤ 1)
        (u : O) (hu : u ∈ U) :
        N[J[(removeCommon hQ.1 (rayProject (P u) r')).shift]] ≤ Z ^ t ∧
          ∀ v, odd v → ‖(removeCommon hQ.1 (rayProject (P u) r')).phase v‖ ≤ 2 := by
      refine ⟨?_, norm_actual_key_phase_le hQ _ _ (hP u hu).2⟩
      change N[J[(P u).shift]] ≤ Z ^ t
      simpa only [(hP u hu).1] using ht
    have hWeight (u : O) (hu : u ∈ U) (d : O) (hd : d ∈ F u) :
        ‖actualKeyWeight χ Q (f ^ 2 * l * v ^ 2) p A u d‖ ≤
          T * Z ^ (k - e - 2 * y - g + j + 1 / 400) := by
      calc
        _ ≤ p * ‖A u d‖ := norm_actual_key_weight_le χ Q _ p (by dsimp [p]; positivity) A u d
        _ ≤ p * M := mul_le_mul_of_nonneg_left (hA u hu d hd) (by dsimp [p]; positivity)
        _ = _ := by
          have hpow : Z ^ (k - e - 2 * y - g + j + 1 / 400) / Z ^ (j + 1 / 400) =
              Z ^ (k - e - 2 * y - g) := by
            rw [← Real.rpow_sub hz]
            congr 1
            ring
          dsimp only [p, T]
          rw [actual_key_prefactor_eq hz, div_mul_eq_mul_div, mul_div_assoc, hpow, mul_comm M]
    have h := hBand χ D V₁ V₂ θ₁ θ₂ b B 2 T hB.le (by norm_num) (by dsimp [T]; positivity)
      hS₁ hS₂ hBW₁ hBW₂ Z k y g e ν x c t w j (1 / 400) r hZ hk hr hrow hcol hg hg'
      he heg hν hν' hx hc hcx le_rfl hw hb hj hlen (by norm_num) U F hU hF
      _ _ (hProfile P₁ r₁ hP₁) (hProfile P₂ r₂ hP₂) _ hWeight
    have hDen : N[Q] * Z ^ (1 / 400 : ℝ) = Z ^ (j + 1 / 400) := by
      rw [hQj, Real.rpow_add hz]
    rw [hDen]
    exact h.trans_eq (by dsimp only [T]; ring)
  · have hshort : b * Z ^ (y - j) < 1 := by
      calc
        _ ≤ Z ^ w * Z ^ (y - j) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = Z ^ (w + y - j) := by
          rw [← Real.rpow_add hz]
          congr 1
          ring
        _ < Z ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hZ' (lt_of_not_ge hlen)
        _ = _ := Real.rpow_zero _
    have hzero (u d : O) :
        projectedColumn χ D V₁ θ₁ (Z ^ (y - j)) (removeCommon hQ.1 (rayProject (P₁ u) r₁)) d = 0 :=
      projectedColumn_zero_of_short_window χ D V₁ (by positivity) hshort hS₁ _ _
    let A₁ (u d : O) := projectedColumn χ D V₁ θ₁ (Z ^ (y - j))
      (removeCommon hQ.1 (rayProject (P₁ u) r₁)) d
    let A₂ (u d : O) := projectedColumn χ D V₂ θ₂ (Z ^ (y - j))
      (removeCommon hQ.1 (rayProject (P₂ u) r₂)) d
    let T (u d : O) := actualKeyWeight χ Q (f ^ 2 * l * v ^ 2)
      (Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y)) A u d
    have hsum : (∑ u ∈ U, ∑ d ∈ F u, T u d * (A₁ u d * conj (A₂ u d))) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro d hd
      have ha0 : A₁ u d = 0 := hzero u d
      rw [ha0, zero_mul, mul_zero]
    change ‖∑ u ∈ U, ∑ d ∈ F u, T u d * (A₁ u d * conj (A₂ u d))‖ ≤ _
    rw [hsum, norm_zero]
    positivity

#print axioms actual_broad_projected_key

end GoldbachActualBroadProjectedKeys
