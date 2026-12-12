import GbLongDiskInterface

namespace GoldbachSmallSigmaDiskInterface

open OAI OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass OAI.CubicEisenstein
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk normHeightTwist normHeightTwist_norm_le
  rowMajorant radialFromLog radialFromLog_support)
open OAI.CanonicalQuadraticSieve (columnDyadicLength idealRange mem_idealRange Admissible fixedBadPrimes)
open OAI.CompletedGauss (completedT shortCubeRange mem_shortCubeRange norm_at_least_one)
open GoldbachSexticFixedLabelWidth GoldbachSexticCompletedDirect GoldbachSexticDirectDetector
open GoldbachSexticFullCubeInverse
open GoldbachLongDiskInterface (cubeLogFactor cubeLogFactor_mono one_le_cubeLogFactor)
open scoped Classical BigOperators ContDiff SchwartzMap

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "N[" I "]" => (Ideal.absNorm (I : Ideal Eis) : ℝ)

theorem direct_envelope_power_of_balance {Z k ell r : ℝ} (hZ : 1 ≤ Z) (hr : 0 ≤ r)
    (hrow : k + 2*r ≤ 99901 / 100000) (hcol : ell+r ≤ 100001 / 100000)
    (hbalance : k/6+ell+r ≤ 116574 / 100000) :
    directDetectorEnvelope (1 / 1000000) (Z^k) (Z^ell) ≤ 3*Z^(1-r+663 / 4000) := by
  have hz := zero_lt_one.trans_le hZ
  let err := (k+ell) * (1 / 1000000)
  have hErr : err ≤ 1 / 500000 := by
    dsimp [err]
    linarith only [hrow, hcol, hr]
  have h₁ : err+k ≤ 1-r+663 / 4000 := by linarith only [hErr, hrow, hr]
  have h₂ : err + (k*(1/6) + ell) ≤ 1-r+663 / 4000 := by linarith only [hErr, hbalance]
  have h₃ : err + (k*(5/6) + ell*(1/3)) ≤ 1-r+663 / 4000 := by
    linarith only [hErr, hrow, hbalance, hr]
  have he₁ := Real.rpow_le_rpow_of_exponent_le hZ h₁
  have he₂ := Real.rpow_le_rpow_of_exponent_le hZ h₂
  have he₃ := Real.rpow_le_rpow_of_exponent_le hZ h₃
  calc
    directDetectorEnvelope (1 / 1000000) (Z^k) (Z^ell) =
        Z^(err+k) + Z^(err+(k*(1/6)+ell)) + Z^(err+(k*(5/6)+ell*(1/3))) := by
      rw [directDetectorEnvelope, ← Real.rpow_add hz k ell, ← Real.rpow_mul hz.le]
      change Z^err * _ = _
      simp only [Real.rpow_add hz, Real.rpow_mul hz.le k, Real.rpow_mul hz.le ell, mul_add]
    _ ≤ _ := by linarith only [he₁,he₂,he₃]

/-- The scales left after applying the direct detector under the retained row cap. -/
def HasResidualDiskBudget (q : ℕ) (χ : DirichletCharacter ℂ q) (a b : ℝ) : Prop :=
    ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∀ M Dm : ℝ, 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
        ∀ (D : ℕ) (θ Z k X Y r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r → 0 ≤ ν →
          0 < Y → Y ≤ X → 0 < X →
          b ≤ Z ^ (1 / 100000 : ℝ) → b * X ≤ D →
          k + 2 * r ≤ 99901 / 100000 → X ≤ Z ^ (1 - ν - r) →
          116573 / 100000 < k / 6 + Real.logb Z Y + r →
          ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
          ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
          ∀ f : idealRange (Z ^ ν),
            (∑ z ∈ (firstFrequencyDisk (Z ^ k)).erase 0, ‖completedT
              (rowTwist (normHeightTwist Ψ θ) (m * excludedGenerator (reflectionExcludedPrimes q))
                (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W Y‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000) * (cubeLogFactor (b * X)) ^ 2

theorem completedT_retained_scales_of_residualDiskBudget (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hLong : HasResidualDiskBudget q χ a b) :
    ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∀ M Dm : ℝ, 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
        ∀ (D : ℕ) (θ Z k X Y r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r → 0 ≤ ν →
          0 < Y → Y ≤ X → 0 < X →
          b ≤ Z ^ (1 / 100000 : ℝ) → b * X ≤ D →
          k + 2 * r ≤ 99901 / 100000 → X ≤ Z ^ (1 - ν - r) →
          ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
          ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
          ∀ f : idealRange (Z ^ ν),
            (∑ z ∈ (firstFrequencyDisk (Z ^ k)).erase 0, ‖completedT
              (rowTwist (normHeightTwist Ψ θ) (m * excludedGenerator (reflectionExcludedPrimes q))
                (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W Y‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000) * (cubeLogFactor (b * X)) ^ 2 := by
  let S := reflectionExcludedPrimes q
  let hbS := reflectionExcludedPrimes_bad q
  obtain ⟨Cl, hCl, hdirect⟩ := completedT_disk_energy_of_actual_detector (1 / 1000000) (by norm_num)
  obtain ⟨degree, hreflection⟩ := hLong
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨Cr, hCr, hreflect⟩ := hreflection W hsW hW M Dm hM hWM hDm
  let C := 3 * Cl * b * M ^ 2 + Cr
  have hb0 := zero_le_one.trans hb
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro D θ Z k X Y r ν hZ hk hr hν hY hYX hX hbZ hD hK hcol Ψ hΨ m hm hmcap f
  let y := Real.logb Z Y
  let ell := Real.logb Z (outsideColumnCap b Y)
  have hz := zero_lt_one.trans hZ
  have hyScale : Z ^ y = Y := Real.rpow_logb hz (ne_of_gt hZ) hY
  have hL : 1 ≤ outsideColumnCap b Y := le_max_left _ _
  have hLpos := zero_lt_one.trans_le hL
  have hLpow : Z ^ ell = outsideColumnCap b Y := Real.rpow_logb hz (ne_of_gt hZ) hLpos
  have hlogb : Real.logb Z b ≤ 1 / 100000 := by
    have hh := Real.logb_le_logb_of_le hZ (zero_lt_one.trans_le hb) hbZ
    rwa [Real.logb_rpow hz (ne_of_gt hZ)] at hh
  have hnorm Ψ' (hΨ' : ∀ t, ‖Ψ' t‖ ≤ 1) (t : Eis) :
      ‖normHeightTwist Ψ' θ t‖ ≤ 1 := (normHeightTwist_norm_le Ψ' θ t).trans (hΨ' t)
  have hΨ₀ := hΨ.norm_le (initialBase_norm χ)
  have hWc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsW
  have hlog := cubeLogFactor_mono (mul_nonneg hb0 hY.le) (mul_le_mul_of_nonneg_left hYX hb0)
  have hheight : 1 ≤ (1 + ‖θ‖) ^ degree := one_le_pow₀ (by linarith [norm_nonneg θ])
  have hycol : y + ν + r ≤ 1 := by
    have h := Real.logb_le_logb_of_le hZ hY (hYX.trans hcol)
    rw [Real.logb_rpow hz (ne_of_gt hZ)] at h
    linarith only [h]
  by_cases hshort : k / 6 + y + r ≤ 116573 / 100000
  · have hell : ell + r ≤ 100001 / 100000 ∧ k / 6 + ell + r ≤ 116574 / 100000 := by
      by_cases hbY : 1 ≤ b * Y
      · change Real.logb Z (max 1 (b * Y)) + r ≤ 100001 / 100000 ∧
          k / 6 + Real.logb Z (max 1 (b * Y)) + r ≤ 116574 / 100000
        rw [max_eq_right hbY, Real.logb_mul (zero_lt_one.trans_le hb).ne' hY.ne']
        exact ⟨by linarith only [hycol, hν, hlogb], by linarith only [hshort, hlogb]⟩
      · change Real.logb Z (max 1 (b * Y)) + r ≤ 100001 / 100000 ∧
          k / 6 + Real.logb Z (max 1 (b * Y)) + r ≤ 116574 / 100000
        rw [max_eq_left (le_of_not_ge hbY), Real.logb_one]
        exact ⟨by linarith only [hk, hK], by linarith only [hk, hK]⟩
    have hen := direct_envelope_power_of_balance hZ.le hr hK hell.1 hell.2
    rw [hLpow] at hen
    have hd := hdirect S D hbS (reflectionExcludedPrimes_prime q) (normHeightTwist Ψ θ)
      (hnorm Ψ hΨ₀) m (OAI.ConcretePrimeRowBridge.idealGenerator f.val) W hWc b Y (Z ^ k) M
      hb0 hY (Real.one_le_rpow hZ.le hk) hM (fun s hs => (hsW hs).2)
      ((mul_le_mul_of_nonneg_left hYX hb0).trans hD) hWM
    apply hd.trans
    change Cl * b * M ^ 2 * directDetectorEnvelope _ _ _ * (cubeLogFactor (b * Y)) ^ 2 ≤ _
    have hcc : 3 * Cl * b * M ^ 2 ≤ C := by dsimp only [C]; linarith only [hCr]
    calc
      _ ≤ (3 * Cl * b * M ^ 2) * Z ^ (1 - r + 663 / 4000) * (cubeLogFactor (b * Y)) ^ 2 := by
        calc
          _ ≤ Cl * b * M ^ 2 * (3 * Z ^ (1 - r + 663 / 4000)) * (cubeLogFactor (b * Y)) ^ 2 := by
            gcongr
          _ = _ := by ring
      _ ≤ C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000) * (cubeLogFactor (b * X)) ^ 2 := by
        have hc' := hcc.trans (le_mul_of_one_le_right hC.le hheight)
        gcongr
        exact zero_le_one.trans (one_le_cubeLogFactor (b * Y))
  · have he := hreflect D θ Z k X Y r ν hZ hk hr hν hY hYX hX hbZ hD hK hcol
      (lt_of_not_ge hshort) Ψ hΨ m hm hmcap f
    have hcc : Cr ≤ C := by dsimp only [C]; exact le_add_of_nonneg_left (by positivity)
    exact he.trans (by gcongr)

theorem residual_scale_constraints {k y r ν : ℝ} (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hrow : k + 2*r ≤ 99901 / 100000) (hcol : y + ν + r ≤ 1)
    (hres : 116573 / 100000 < k/6 + y + r) :
    99922/100000 < y+r ∧ 99438/100000 < k ∧ r+3*ν < 2315/1000000 ∧ ν < 772/1000000 := by
  exact ⟨by linarith only [hr,hrow,hres], by linarith only [hν,hcol,hres],
    by linarith only [hrow,hcol,hres], by linarith only [hr,hrow,hcol,hres]⟩

#print axioms completedT_retained_scales_of_residualDiskBudget
#print axioms residual_scale_constraints

end GoldbachSmallSigmaDiskInterface
