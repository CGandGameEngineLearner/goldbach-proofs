import GbSexticCompletedDirect
import OAI.NumberTheory.DirichletL.Cusp.StaticReflectionPhases
import GbSexticFullCubeInverse
import GbSexticFixedLabelWidth

namespace GoldbachLongDiskInterface

open OAI OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass OAI.CubicEisenstein
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk normHeightTwist normHeightTwist_norm_le
  rowMajorant radialFromLog radialFromLog_support)
open OAI.CanonicalQuadraticSieve (columnDyadicLength idealRange mem_idealRange Admissible fixedBadPrimes)
open OAI.CompletedGauss (completedT shortCubeRange mem_shortCubeRange norm_at_least_one)
open GoldbachSexticFixedLabelWidth GoldbachSexticCompletedDirect GoldbachSexticDirectDetector
open GoldbachSexticFullCubeInverse
open scoped Classical BigOperators ContDiff SchwartzMap

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "N[" I "]" => (Ideal.absNorm (I : Ideal Eis) : ℝ)

noncomputable def cubeLogFactor (x : ℝ) : ℝ :=
  256 * (columnDyadicLength (x + 1) + 1 : ℝ)

theorem one_le_cubeLogFactor (x : ℝ) : 1 ≤ cubeLogFactor x := by
  unfold cubeLogFactor
  have hn : (0 : ℝ) ≤ columnDyadicLength (x + 1) := Nat.cast_nonneg _
  linarith

theorem cubeLogFactor_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cubeLogFactor x ≤ cubeLogFactor y := by
  have hlog := Real.log_le_log (show 0 < x + 1 by linarith) (show x + 1 ≤ y + 1 by linarith)
  have hlen : columnDyadicLength (x + 1) ≤ columnDyadicLength (y + 1) := by
    unfold columnDyadicLength
    exact Nat.ceil_mono (div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num)))
  unfold cubeLogFactor
  gcongr

theorem short_direct_envelope_power {Z k ell r : ℝ} (hZ : 1 ≤ Z) (hr : 0 ≤ r)
    (hK : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000) (hshort : ell + r ≤ 943 / 1000) :
    directDetectorEnvelope (1 / 5000) (Z ^ k) (Z ^ ell) ≤ 3 * Z ^ (1 - r + 1 / 10) := by
  have hz := zero_lt_one.trans_le hZ
  have hη : (k + ell) * (1 / 5000) ≤ 1 / 1000 := by linarith only [hr, hK, hshort]
  obtain ⟨h1, h2, h3⟩ := short_column_direct_budget hr hK hshort hη
  unfold directDetectorEnvelope
  simp only [← Real.rpow_add hz, ← Real.rpow_mul hz.le, mul_add]
  have p1 := Real.rpow_le_rpow_of_exponent_le hZ h1
  have p2 := Real.rpow_le_rpow_of_exponent_le hZ h2
  have p3 := Real.rpow_le_rpow_of_exponent_le hZ h3
  rw [show (k + ell) * (1 / 5000) + k = k + (k + ell) * (1 / 5000) by ring,
    show (k + ell) * (1 / 5000) + (k * (1 / 6) + ell) = k / 6 + ell + (k + ell) * (1 / 5000) by ring,
    show (k + ell) * (1 / 5000) + (k * (5 / 6) + ell * (1 / 3)) =
      5 * k / 6 + ell / 3 + (k + ell) * (1 / 5000) by ring]
  linarith only [p1, p2, p3]

/-- The only reflection input needed when the available short-scale estimate is retained. -/
def HasLongDiskBudget (q : ℕ) (χ : DirichletCharacter ℂ q) (a b : ℝ) : Prop :=
    ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∀ M Dm : ℝ, 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
        ∀ (D : ℕ) (θ Z k X Y r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r →
          0 < Y → Y ≤ X → 0 < X →
          b ≤ Z ^ (3 / 1000 : ℝ) → b * X ≤ D →
          k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000 → X ≤ Z ^ (1 - ν - r) →
          47 / 50 < Real.logb Z Y + r →
          ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
          ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
          ∀ f : idealRange (Z ^ ν),
            (∑ z ∈ (firstFrequencyDisk (Z ^ k)).erase 0, ‖completedT
              (rowTwist (normHeightTwist Ψ θ) (m * excludedGenerator (reflectionExcludedPrimes q))
                (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W Y‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * X)) ^ 2

theorem completedT_all_actual_scales_of_longDiskBudget (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hLong : HasLongDiskBudget q χ a b) :
    ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∀ M Dm : ℝ, 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
        ∀ (D : ℕ) (θ Z k X Y r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r →
          0 < Y → Y ≤ X → 0 < X →
          b ≤ Z ^ (3 / 1000 : ℝ) → b * X ≤ D →
          k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000 → X ≤ Z ^ (1 - ν - r) →
          ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
          ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
          ∀ f : idealRange (Z ^ ν),
            (∑ z ∈ (firstFrequencyDisk (Z ^ k)).erase 0, ‖completedT
              (rowTwist (normHeightTwist Ψ θ) (m * excludedGenerator (reflectionExcludedPrimes q))
                (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W Y‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * X)) ^ 2 := by
  let S := reflectionExcludedPrimes q
  let hbS := reflectionExcludedPrimes_bad q
  obtain ⟨Cl, hCl, hdirect⟩ := completedT_disk_energy_of_actual_detector (1 / 5000) (by norm_num)
  obtain ⟨degree, hreflection⟩ := hLong
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨Cr, hCr, hreflect⟩ := hreflection W hsW hW M Dm hM hWM hDm
  let C := 3 * Cl * b * M ^ 2 + Cr
  have hb0 := zero_le_one.trans hb
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro D θ Z k X Y r ν hZ hk hr hY hYX hX hbZ hD hK hcol Ψ hΨ m hm hmcap f
  let y := Real.logb Z Y
  let ell := Real.logb Z (outsideColumnCap b Y)
  have hz := zero_lt_one.trans hZ
  have hyScale : Z ^ y = Y := Real.rpow_logb hz (ne_of_gt hZ) hY
  have hL : 1 ≤ outsideColumnCap b Y := le_max_left _ _
  have hLpos := zero_lt_one.trans_le hL
  have hLpow : Z ^ ell = outsideColumnCap b Y := Real.rpow_logb hz (ne_of_gt hZ) hLpos
  have hlogb : Real.logb Z b ≤ 3 / 1000 := by
    have hh := Real.logb_le_logb_of_le hZ (zero_lt_one.trans_le hb) hbZ
    rwa [Real.logb_rpow hz (ne_of_gt hZ)] at hh
  have hnorm Ψ' (hΨ' : ∀ t, ‖Ψ' t‖ ≤ 1) (t : Eis) :
      ‖normHeightTwist Ψ' θ t‖ ≤ 1 := (normHeightTwist_norm_le Ψ' θ t).trans (hΨ' t)
  have hΨ₀ := hΨ.norm_le (initialBase_norm χ)
  have hWc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsW
  have hlog := cubeLogFactor_mono (mul_nonneg hb0 hY.le) (mul_le_mul_of_nonneg_left hYX hb0)
  have hheight : 1 ≤ (1 + ‖θ‖) ^ degree := one_le_pow₀ (by linarith [norm_nonneg θ])
  by_cases hshort : y + r ≤ 47 / 50
  · have hell : ell + r ≤ 943 / 1000 := by
      by_cases hbY : 1 ≤ b * Y
      · change Real.logb Z (max 1 (b * Y)) + r ≤ 943 / 1000
        rw [max_eq_right hbY, Real.logb_mul (zero_lt_one.trans_le hb).ne' hY.ne']
        linarith only [hshort, hlogb]
      · change Real.logb Z (max 1 (b * Y)) + r ≤ 943 / 1000
        rw [max_eq_left (le_of_not_ge hbY), Real.logb_one, zero_add]
        linarith only [hk, hK]
    have hen := short_direct_envelope_power hZ.le hr hK hell
    rw [hLpow] at hen
    have hd := hdirect S D hbS (reflectionExcludedPrimes_prime q) (normHeightTwist Ψ θ)
      (hnorm Ψ hΨ₀) m (OAI.ConcretePrimeRowBridge.idealGenerator f.val) W hWc b Y (Z ^ k) M
      hb0 hY (Real.one_le_rpow hZ.le hk) hM (fun s hs => (hsW hs).2)
      ((mul_le_mul_of_nonneg_left hYX hb0).trans hD) hWM
    apply hd.trans
    change Cl * b * M ^ 2 * directDetectorEnvelope _ _ _ * (cubeLogFactor (b * Y)) ^ 2 ≤ _
    have hcc : 3 * Cl * b * M ^ 2 ≤ C := by dsimp only [C]; linarith only [hCr]
    calc
      _ ≤ (3 * Cl * b * M ^ 2) * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * Y)) ^ 2 := by
        calc
          _ ≤ Cl * b * M ^ 2 * (3 * Z ^ (1 - r + 1 / 10)) * (cubeLogFactor (b * Y)) ^ 2 := by
            gcongr
          _ = _ := by ring
      _ ≤ C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * X)) ^ 2 := by
        have hc' := hcc.trans (le_mul_of_one_le_right hC.le hheight)
        gcongr
        exact zero_le_one.trans (one_le_cubeLogFactor (b * Y))
  · have he := hreflect D θ Z k X Y r ν hZ hk hr hY hYX hX hbZ hD hK hcol
      (lt_of_not_ge hshort) Ψ hΨ m hm hmcap f
    have hcc : Cr ≤ C := by dsimp only [C]; exact le_add_of_nonneg_left (by positivity)
    exact he.trans (by gcongr)

/-- The interface is exactly the restriction of the all-scale estimate to the uncovered scales. -/
theorem longDiskBudget_of_all_actual_scales (q : ℕ) (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (hScale :
    ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∀ M Dm : ℝ, 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
        ∀ (D : ℕ) (θ Z k X Y r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r →
          0 < Y → Y ≤ X → 0 < X →
          b ≤ Z ^ (3 / 1000 : ℝ) → b * X ≤ D →
          k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000 → X ≤ Z ^ (1 - ν - r) →
          ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
          ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
          ∀ f : idealRange (Z ^ ν),
            (∑ z ∈ (firstFrequencyDisk (Z ^ k)).erase 0, ‖completedT
              (rowTwist (normHeightTwist Ψ θ) (m * excludedGenerator (reflectionExcludedPrimes q))
                (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W Y‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * X)) ^ 2) :
    HasLongDiskBudget q χ a b := by
  obtain ⟨degree, hdegree⟩ := hScale
  refine ⟨degree, ?_⟩
  intro W hWs hW M Dm hM hWM hDm
  obtain ⟨C, hC, hc⟩ := hdegree W hWs hW M Dm hM hWM hDm
  refine ⟨C, hC, ?_⟩
  intro D θ Z k X Y r ν hZ hk hr hY hYX hX hbZ hD hK hcol _ Ψ hΨ m hm hmcap f
  exact hc D θ Z k X Y r ν hZ hk hr hY hYX hX hbZ hD hK hcol Ψ hΨ m hm hmcap f

#print axioms completedT_all_actual_scales_of_longDiskBudget
#print axioms longDiskBudget_of_all_actual_scales

end GoldbachLongDiskInterface
