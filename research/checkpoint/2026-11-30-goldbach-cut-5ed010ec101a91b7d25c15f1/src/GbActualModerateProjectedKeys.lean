import GbActualProjectedKeyScales
import GbProjectedModerateDualBand

namespace GoldbachActualModerateProjectedKeys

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

noncomputable def secondaryFactor {q : ℕ} (χ : DirichletCharacter ℂ q) (Q : Id) (t d : O) : ℂ :=
  (moebius Q : ℂ) * star (χ Q.absNorm) * star (idealRowHom (t * d) Q)

theorem norm_secondary_factor_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (Q : Id) (t d : O) :
    ‖secondaryFactor χ Q t d‖ ≤ 1 := by
  unfold secondaryFactor
  simp only [norm_mul, norm_star]
  exact (mul_le_mul ((mul_le_mul (OAI.QuadraticInitialBound.norm_ideal_moebius_le_one Q)
    (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    (idealRowHom_norm _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

noncomputable def actualKeyProfile (G : Id) (hG : G ≠ 0) (s : O) (hs : s ≠ 0)
    (t : O) (ht : t ≠ 0) (u : O) (hu : u ≠ 0) (side : Bool) (phase : Coord → ℂ) : ProjectedProfile :=
  ⟨t, ht, actualProjectionMask G s u, actualProjectionMask_ne_zero hG hs hu, side, phase⟩

noncomputable def actualKeyWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (Q : Id) (t : O)
    (prefactor : ℝ) (A : O → O → ℂ) (u d : O) : ℂ :=
  (prefactor : ℂ) * A u d * secondaryFactor χ Q t d * conj (secondaryFactor χ Q t d)

theorem norm_actual_key_weight_le {q : ℕ} (χ : DirichletCharacter ℂ q) (Q : Id) (t : O)
    (prefactor : ℝ) (hp : 0 ≤ prefactor) (A : O → O → ℂ) (u d : O) :
    ‖actualKeyWeight χ Q t prefactor A u d‖ ≤ prefactor * ‖A u d‖ := by
  have h := norm_secondary_factor_le_one χ Q t d
  unfold actualKeyWeight
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, Complex.norm_conj]
  calc
    _ ≤ prefactor * ‖A u d‖ * 1 * 1 := by gcongr
    _ = _ := by rw [mul_one, mul_one]

theorem actual_key_prefactor_eq {Z k y g e : ℝ} (hZ : 0 < Z) :
    Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y) = Z ^ (k - e - 2 * y - g) := by
  rw [← Real.rpow_add hZ, ← Real.rpow_add hZ, ← Real.rpow_sub hZ]
  congr 1
  ring

theorem norm_actual_key_phase_le {Q : Id} (hQ : Supported Q) (P : ProjectedProfile)
    (r : Coord) (hP : ∀ s, odd s → ‖P.phase s‖ ≤ 1) (s : Coord) (hs : odd s) :
    ‖(removeCommon hQ.1 (rayProject P r)).phase s‖ ≤ 2 := by
  change ‖removedCommonPhase Q (rayProject P r) s‖ ≤ 2
  simpa only [mul_one] using norm_removed_common_phase_le Q hQ (rayProject P r) 1
    (rayProject_phase_le P r 1 zero_le_one hP) s hs

set_option maxHeartbeats 1600000 in
/-- A moderate secondary key applies to the actual column profiles, with the
original Poisson prefactor and its secondary Gauss factors intact. -/
theorem actual_moderate_projected_key (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W₁ W₂ : ℝ → ℂ,
      Function.support W₁ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₁ →
      Function.support W₂ ⊆ Set.Icc a b → ContDiff ℝ ∞ W₂ →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Z k y x c w ν g e j r M θ₁ θ₂ : ℝ), 1 ≤ Z →
      497 / 500 ≤ k → k ≤ 99901 / 100000 → 199 / 200 ≤ y → y ≤ 1 →
      0 ≤ ν → ν ≤ 77 / 100000 → 0 ≤ g → g ≤ 17 / 20000 → 0 ≤ e →
      0 ≤ j → j ≤ 3 / 100 → x ≤ 2 * y - k + 3 / 1000 → 0 ≤ c → c ≤ x →
      w ≤ 1 / 100000 → b ≤ Z ^ w → r ≤ 23 / 10000 → 0 ≤ M → L ≤ Z ^ (1 / 4000 : ℝ) →
      ∀ (D : ℕ), b * Z ^ (y - j) ≤ D → ∀ (G Q : Id) (hQ : Supported Q),
      N[G] ≤ Z ^ g → N[Q] = Z ^ j →
      ∀ (s f v l : O), l ≠ 0 → N[J[v]] * N[J[l]] = N[G] →
      N[J[f]] ≤ Z ^ ν → N[J[s]] ≤ Z ^ (1 / 100 : ℝ) →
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
          (Z ^ (1 - r + 663 / 4000) / (N[Q] * Z ^ (1 / 400 : ℝ))) := by
  obtain ⟨L, hL, degree, hBand⟩ := projected_moderate_key_bound q χ a b (1 / 5000) ha hb (by norm_num) (by norm_num)
  refine ⟨L, hL, degree, ?_⟩
  intro W₁ W₂ hs₁ hW₁ hs₂ hW₂
  obtain ⟨C, hC, hBW⟩ := hBand _ _ ((support_reciprocal_sqrt_window W₁).trans hs₁)
    (reciprocal_sqrt_window_smooth W₁ a b ha hs₁ hW₁) ((support_reciprocal_sqrt_window W₂).trans hs₂)
    (reciprocal_sqrt_window_smooth W₂ a b ha hs₂ hW₂)
  refine ⟨4 * C, by positivity, ?_⟩
  intro Z k y x c w ν g e j r M θ₁ θ₂ hZ hk hk' hy hy' hν hν' hg hg' he hj hj' hx hc hcx hw hbZ hr hM hLZ
    D hD G Q hQ hG hQZ s f v l hl hDiv hf hs U F hU hF P₁ P₂ hP₁ hP₂ r₁ r₂ A hA
  let t := 2 * ν + 2 * g + 1 / 4000
  let p := Z ^ k / (Z ^ e * Z ^ (y + g) * Z ^ y)
  have hz := zero_lt_one.trans_le hZ
  have ht : t ≤ 7 / 2000 := by unfold t; linarith only [hν', hg']
  have hx' : x ≤ 1009 / 1000 := by linarith only [hx, hy', hk]
  have hQcap : N[Q] ≤ Z ^ (2 : ℝ) := hQZ ▸ Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hj'])
  have hShift := actual_shift_key_cap Z L ν g hZ hLZ G f l v hl hDiv hf hG
  have hp : p ≤ Z ^ (k - 2 * y) := by
    dsimp only [p]
    rw [actual_key_prefactor_eq hz]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hg, he])
  have hProfile (P : O → ProjectedProfile) (r' : Coord)
      (hP : ∀ u ∈ U, (P u).shift = f ^ 2 * l * v ^ 2 ∧ (P u).mask = actualProjectionMask G s u ∧
        ∀ v, odd v → ‖(P u).phase v‖ ≤ 1) (u : O) (hu : u ∈ U) :
      L * N[J[(removeCommon hQ.1 (rayProject (P u) r')).shift]] ≤ Z ^ t ∧
        N[(removeCommon hQ.1 (rayProject (P u) r')).mask] ^ (2 * (1 / 5000 : ℝ)) ≤ Z ^ (1 / 400 : ℝ) ∧
        ∀ v, odd v → ‖(removeCommon hQ.1 (rayProject (P u) r')).phase v‖ ≤ 2 := by
    obtain ⟨hd, hdF, _, hdH⟩ := hU u hu
    obtain ⟨htP, hmP, hφ⟩ := hP u hu
    refine ⟨?_, ?_, norm_actual_key_phase_le hQ (P u) r' hφ⟩
    · change L * N[J[(P u).shift]] ≤ Z ^ t
      rw [htP]
      exact hShift
    · change N[Q * (P u).mask] ^ (2 * (1 / 5000 : ℝ)) ≤ Z ^ (1 / 400 : ℝ)
      rw [hmP]
      exact actual_projected_mask_key_cap hZ hg' G Q s u hG hQcap hs
        (actual_sixth_root_key_cap hZ hx' (hF u hu hd hdF).1 hdH)
  have hWeight (u : O) (hu : u ∈ U) (d : O) (hd : d ∈ F u) :
      ‖actualKeyWeight χ Q (f ^ 2 * l * v ^ 2) p A u d‖ ≤ M * Z ^ (k - 2 * y) :=
    (norm_actual_key_weight_le χ Q _ p (by unfold p; positivity) A u d).trans
      ((mul_le_mul hp (hA u hu d hd) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
  have h := hBW Z k y j x c t w (1 / 400) r M 2 θ₁ θ₂ hZ hk hk' hy hy' hj hj' hx hc hcx ht hw hbZ le_rfl hr hM
    (by norm_num) D hD U F hU hF _ _ (hProfile P₁ r₁ hP₁) (hProfile P₂ r₂ hP₂) _ hWeight
  rw [hQZ, ← Real.rpow_sub hz]
  exact h.trans_eq (by ring)

#print axioms actual_moderate_projected_key

end GoldbachActualModerateProjectedKeys
