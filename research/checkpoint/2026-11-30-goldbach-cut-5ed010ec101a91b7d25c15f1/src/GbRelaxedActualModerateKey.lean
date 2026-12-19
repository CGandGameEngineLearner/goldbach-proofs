import GbActualModerateProjectedKeys
import GbAbsorbedHybridProjectedColumns
import GbRelaxedInverseCommonPower

namespace GoldbachRelaxedActualModerateKey

open OAI OAI.ActualEisensteinCubic OAI.EisensteinEPrimaryPhase OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.CompletedGauss (norm_at_least_one)
open GoldbachActualSixthProjectionMask GoldbachActualProjectedKeyScales GoldbachProjectedRayNormColumns
open GoldbachProjectedModerateDualBand GoldbachProjectedLargeDualBand GoldbachProjectedCommonDivisor
open GoldbachPoissonColumnWindowNormalization
open UniqueFactorizationMonoid (moebius normalizedFactors)
open scoped Classical BigOperators ComplexConjugate ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)


open GoldbachActualModerateProjectedKeys GoldbachAbsorbedHybridProjectedColumns GoldbachRelaxedPoissonScales
private theorem relaxed_sixth_root_key_cap {Z x : ℝ} (hZ : 1 ≤ Z) (hx : x ≤ 6 / 5)
    {d u : O} (hd : d ≠ 0) (hh : N[J[d * u ^ 6]] ≤ Z ^ x) : N[J[u]] ≤ Z ^ (1 / 5 : ℝ) := by
  have hd1 := norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr hd)
  have hProd : N[J[d]] * N[J[u]] ^ 6 = N[J[d * u ^ 6]] := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, map_mul, map_pow,
      Nat.cast_mul, Nat.cast_pow]
  have hle : N[J[u]] ^ 6 ≤ Z ^ x := (le_mul_of_one_le_left (by positivity) hd1).trans (hProd.trans_le hh)
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity : 0 ≤ Z ^ (1 / 5 : ℝ))
    (by decide : (6 : ℕ) ≠ 0)).mp
  rw [← Real.rpow_natCast (Z ^ (1 / 5 : ℝ)), ← Real.rpow_mul (zero_le_one.trans hZ)]
  exact hle.trans (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num; linarith only [hx]))

private theorem relaxed_projected_mask_key_cap {Z g : ℝ} (hZ : 1 ≤ Z) (hg : g ≤ 3 / 100)
    (G Q : Id) (s u : O) (hG : N[G] ≤ Z ^ g) (hQ : N[Q] ≤ Z ^ (13 / 200 : ℝ))
    (hs : N[J[s]] ≤ Z ^ (3 / 50 : ℝ)) (hu : N[J[u]] ≤ Z ^ (1 / 5 : ℝ)) :
    N[Q * actualProjectionMask G s u] ^ (2 * (1 / 5000 : ℝ)) ≤ Z ^ (3 / 20000 : ℝ) := by
  have hz := zero_lt_one.trans_le hZ
  have hP : N[Q * actualProjectionMask G s u] ≤ Z ^ (3 / 8 : ℝ) := by
    rw [map_mul, Nat.cast_mul, norm_actualProjectionMask]
    calc
      _ ≤ Z ^ (13 / 200 : ℝ) * (Z ^ g * Z ^ (3 / 50 : ℝ) * Z ^ (1 / 5 : ℝ)) := by gcongr
      _ = Z ^ (13 / 200 + (g + 3 / 50 + 1 / 5)) := by rw [← Real.rpow_add hz, ← Real.rpow_add hz, ← Real.rpow_add hz]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hg])
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hP (by norm_num)).trans
  rw [← Real.rpow_mul hz.le]
  exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)

set_option maxHeartbeats 1600000 in
/-- A moderate secondary key applies to the actual column profiles, with the
original Poisson prefactor and its secondary Gauss factors intact. -/
theorem actual_relaxed_moderate_projected_key (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W₁ W₂ : ℝ → ℂ,
      Function.support W₁ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₁ →
      Function.support W₂ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₂ →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Z k y x c w ν g e j r M θ₁ θ₂ : ℝ), 1 ≤ Z →
      7 / 8 ≤ k → k + 2 * r ≤ 991 / 1000 → 7 / 8 ≤ y → y + g + ν + r ≤ 1 →
      0 ≤ ν → ν ≤ 7 / 100 → 0 ≤ g → g ≤ 3 / 100 → 0 ≤ e → e ≤ g →
      0 ≤ j → j ≤ 13 / 200 → x ≤ 2 * y - k + e + 1 / 500 → 0 ≤ c → c ≤ x →
      w ≤ 1 / 100000 → b ≤ Z ^ w → 0 ≤ r → 0 ≤ M → L ≤ Z ^ (1 / 4000 : ℝ) →
      ∀ (D : ℕ), b * Z ^ (y - j) ≤ D → ∀ (G Q : Id) (hQ : Supported Q),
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
  obtain ⟨L, hL, degree, hBand⟩ := projected_dual_band_of_absorbed_envelope q χ a b (1 / 5000) (9 / 50) (1 / 1000000) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨L, hL, degree, ?_⟩
  intro W₁ W₂ hs₁ hW₁ hs₂ hW₂
  obtain ⟨C, hC, hBW⟩ := hBand _ _ ((support_reciprocal_sqrt_window W₁).trans hs₁)
    (reciprocal_sqrt_window_smooth W₁ a b ha hs₁ hW₁) ((support_reciprocal_sqrt_window W₂).trans hs₂)
    (reciprocal_sqrt_window_smooth W₂ a b ha hs₂ hW₂)
  refine ⟨4 * C, by positivity, ?_⟩
  intro Z k y x c w ν g e j r M θ₁ θ₂ hZ hk hk' hy hy' hν hν' hg hg' he heg hj hj' hx hc hcx hw hbZ hr hM hLZ
    D hD G Q hQ hG hQZ s f v l hl hDiv hf hs U F hU hF P₁ P₂ hP₁ hP₂ r₁ r₂ A hA
  let t := 2 * ν + 2 * g + 1 / 4000
  let p := Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y)
  have hz := zero_lt_one.trans_le hZ
  have hx' : x ≤ 6 / 5 := by linarith only [hx, hy', hr, hν, hg, heg, hk]
  have hQcap : N[Q] ≤ Z ^ (13 / 200 : ℝ) := hQZ ▸ Real.rpow_le_rpow_of_exponent_le hZ hj'
  have hShift := actual_shift_key_cap Z L ν g hZ hLZ G f l v hl hDiv hf hG
  let M' := M / (Z ^ (j + 1 / 400))
  let weightExponent := k - e - 2 * y - g + j + 1 / 400
  have hProfile (P : O → ProjectedProfile) (r' : Coord)
      (hP : ∀ u ∈ U, (P u).shift = f ^ 2 * l * v ^ 2 ∧ (P u).mask = actualProjectionMask G s u ∧
        ∀ v, odd v → ‖(P u).phase v‖ ≤ 1) (u : O) (hu : u ∈ U) :
      L * N[J[(removeCommon hQ.1 (rayProject (P u) r')).shift]] ≤ Z ^ t ∧
        N[(removeCommon hQ.1 (rayProject (P u) r')).mask] ^ (2 * (1 / 5000 : ℝ)) ≤ Z ^ (3 / 20000 : ℝ) ∧
        ∀ v, odd v → ‖(removeCommon hQ.1 (rayProject (P u) r')).phase v‖ ≤ 2 := by
    obtain ⟨hd, hdF, _, hdH⟩ := hU u hu
    obtain ⟨htP, hmP, hφ⟩ := hP u hu
    refine ⟨?_, ?_, norm_actual_key_phase_le hQ (P u) r' hφ⟩
    · change L * N[J[(P u).shift]] ≤ Z ^ t
      rw [htP]
      exact hShift
    · change N[Q * (P u).mask] ^ (2 * (1 / 5000 : ℝ)) ≤ Z ^ (3 / 20000 : ℝ)
      rw [hmP]
      exact relaxed_projected_mask_key_cap hZ hg' G Q s u hG hQcap hs
        (relaxed_sixth_root_key_cap hZ hx' (hF u hu hd hdF).1 hdH)
  have hWeight (u : O) (hu : u ∈ U) (d : O) (hd : d ∈ F u) :
      ‖actualKeyWeight χ Q (f ^ 2 * l * v ^ 2) p A u d‖ ≤ M' * Z ^ weightExponent := by
    calc
      _ ≤ p * ‖A u d‖ := norm_actual_key_weight_le χ Q _ p (by dsimp [p]; positivity) A u d
      _ ≤ p * M := mul_le_mul_of_nonneg_left (hA u hu d hd) (by dsimp [p]; positivity)
      _ = _ := by
        have hpow : Z ^ weightExponent / Z ^ (j + 1 / 400) = Z ^ (k - e - 2 * y - g) := by
          rw [← Real.rpow_sub hz]
          congr 1
          dsimp only [weightExponent]
          ring
        dsimp only [p, M']
        rw [actual_key_prefactor_eq hz, div_mul_eq_mul_div, mul_div_assoc, hpow, mul_comm M]
  have hP := relaxed_moderate_inverse_common_power (Z := Z) (r := r)
    (t := t) (w := w) (s := weightExponent) (δ := 3 / 20000)
    hZ hr hν hν' hk' hk hy' hg hg' he heg hj hj' hx hcx le_rfl hw
    (by dsimp only [weightExponent]; linarith)
  have h := hBW Z (y - j) x c t w weightExponent (3 / 20000) (1 - r + 2999 / 20000 - g) M' 2 θ₁ θ₂
    hZ (by linarith only [hy,hj']) hc hcx hbZ hP (by dsimp [M']; positivity) (by norm_num)
    D hD U F hU hF _ _ (hProfile P₁ r₁ hP₁) (hProfile P₂ r₂ hP₂) _ hWeight
  have hY : Z ^ y / N[Q] = Z ^ (y - j) := by rw [hQZ, Real.rpow_sub hz]
  have hDen : N[Q] * Z ^ (1 / 400 : ℝ) = Z ^ (j + 1 / 400) := by rw [hQZ, Real.rpow_add hz]
  rw [hY, hDen]
  exact h.trans_eq (by dsimp only [M']; rw [Real.rpow_sub hz]; ring)

#print axioms actual_relaxed_moderate_projected_key

end GoldbachRelaxedActualModerateKey

