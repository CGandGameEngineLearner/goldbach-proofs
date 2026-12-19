import GbSexticHybridCompletedScales

namespace GoldbachHybridDirectRowRegion

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CanonicalQuadraticSieve (idealRange)
open OAI.CompletedGauss (completedT)
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk normHeightTwist normHeightTwist_norm_le)
open GoldbachSexticCompletedDirect GoldbachSexticDirectDetector GoldbachSexticHybridCompletedScales
open scoped Classical BigOperators ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

theorem direct_envelope_on_relaxed_region {Z k y ell r : ℝ} (hZ : 1 ≤ Z)
    (hy : y + r ≤ 1) (hr : 0 ≤ r)
    (hrow : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000)
    (hell : ell ≤ y + 3 / 1000)
    (hmix : k / 6 + y + r ≤ 137 / 125)
    (hdual : 5 * k / 6 + y / 3 + r ≤ 549 / 500) :
    directDetectorEnvelope (1 / 5000) (Z ^ k) (Z ^ ell) ≤ 3 * Z ^ (1 - r + 1 / 10) := by
  have hz := zero_lt_one.trans_le hZ
  have hε : (k + ell) * (1 / 5000 : ℝ) ≤ 1 / 1000 := by
    linarith only [hy, hr, hrow, hell]
  have h₁ : (k + ell) * (1 / 5000 : ℝ) + k ≤ 1 - r + 1 / 10 := by
    linarith only [hε, hrow, hr]
  have h₂ : (k + ell) * (1 / 5000 : ℝ) + (k * (1 / 6) + ell) ≤ 1 - r + 1 / 10 := by
    linarith only [hε, hell, hmix]
  have h₃ : (k + ell) * (1 / 5000 : ℝ) + (k * (5 / 6) + ell * (1 / 3)) ≤ 1 - r + 1 / 10 := by
    linarith only [hε, hell, hdual]
  unfold directDetectorEnvelope
  simp only [mul_add, ← Real.rpow_add hz, ← Real.rpow_mul hz.le]
  have hP₁ := Real.rpow_le_rpow_of_exponent_le hZ h₁
  have hP₂ := Real.rpow_le_rpow_of_exponent_le hZ h₂
  have hP₃ := Real.rpow_le_rpow_of_exponent_le hZ h₃
  have hm₂ : Z ^ ((k + ell) * (1 / 5000 : ℝ) + k * (1 / 6 : ℝ) + ell) ≤
      Z ^ (1 - r + 1 / 10) :=
    Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [h₂])
  have hm₃ : Z ^ ((k + ell) * (1 / 5000 : ℝ) + k * (5 / 6 : ℝ) + ell * (1 / 3 : ℝ)) ≤
      Z ^ (1 - r + 1 / 10) :=
    Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [h₃])
  linarith only [hP₁, hP₂, hP₃, hm₂, hm₃]

theorem direct_region_of_column_row_or_label {k y r ν : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hcol : y + ν + r ≤ 1)
    (hrow : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000)
    (h : y + r ≤ 47 / 50 ∨ ν ≥ 3 / 50 ∨ r ≥ 6 / 25 ∨ k ≤ 72 / 125) :
    k / 6 + y + r ≤ 137 / 125 ∧ 5 * k / 6 + y / 3 + r ≤ 549 / 500 := by
  rcases h with hs | hν' | hr' | hk
  · constructor <;> linarith only [hr, hrow, hs]
  · constructor <;> linarith only [hr, hrow, hcol, hν']
  · constructor <;> linarith only [hrow, hcol, hν, hr']
  · constructor
    · linarith only [hν, hcol, hk]
    · linarith only [hν, hcol, hrow, hk]

set_option maxHeartbeats 1600000 in
theorem completedT_direct_on_relaxed_region (q : ℕ) (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (hb : 1 ≤ b) (W : ℝ → ℂ) (hsW : Function.support W ⊆ Set.Icc a b)
    (M : ℝ) (hM : 0 ≤ M) (hWM : ∀ s, ‖W s‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (θ Z k y r ν : ℝ), 1 < Z →
      0 ≤ k → 0 ≤ y → 0 ≤ r →
      k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000 → y + r ≤ 1 →
      b ≤ Z ^ (3 / 1000 : ℝ) → b * Z ^ y ≤ D →
      k / 6 + y + r ≤ 137 / 125 → 5 * k / 6 + y / 3 + r ≤ 549 / 500 →
      ∀ (T : Finset O), (∀ z ∈ T, z ≠ 0 ∧ N[J[z]] ≤ Z ^ k) →
      ∀ (Ψ : O →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
      ∀ (m : O) (f : idealRange (Z ^ ν)),
        (∑ z ∈ T, ‖completedT
          (rowTwist (normHeightTwist Ψ θ) (m * excludedGenerator (reflectionExcludedPrimes q))
            (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W (Z ^ y)‖ ^ 2) ≤
          C * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * Z ^ y)) ^ 2 := by
  let S := reflectionExcludedPrimes q
  obtain ⟨C, hC, h⟩ := completedT_disk_energy_of_actual_detector (1 / 5000) (by norm_num)
  refine ⟨3 * C * b * M ^ 2 + 1, by positivity, ?_⟩
  intro D θ Z k y r ν hZ hk hy hr hrow hcol hbZ hD hmix hdual T hT Ψ hΨ m f
  let Y := Z ^ y
  let K := Z ^ k
  have hz := zero_lt_one.trans hZ
  have hbpos := zero_lt_one.trans_le hb
  have hY : 0 < Y := Real.rpow_pos_of_pos hz _
  have hK : 1 ≤ K := Real.one_le_rpow hZ.le hk
  have hBY : 1 ≤ b * Y := one_le_mul_of_one_le_of_one_le hb (Real.one_le_rpow hZ.le hy)
  let ell := Real.logb Z (b * Y)
  have hEll : Z ^ ell = b * Y := Real.rpow_logb hz hZ.ne' (mul_pos hbpos hY)
  have hbLog : Real.logb Z b ≤ 3 / 1000 := by
    have hh := Real.logb_le_logb_of_le hZ hbpos hbZ
    rwa [Real.logb_rpow hz hZ.ne'] at hh
  have hEll' : ell ≤ y + 3 / 1000 := by
    dsimp only [ell, Y]
    rw [Real.logb_mul hbpos.ne' (Real.rpow_pos_of_pos hz y).ne', Real.logb_rpow hz hZ.ne']
    linarith only [hbLog]
  have hBudget := direct_envelope_on_relaxed_region hZ.le hcol hr hrow hEll' hmix hdual
  rw [hEll] at hBudget
  have hmask (z : O) : ‖normHeightTwist Ψ θ z‖ ≤ 1 :=
    (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
  have hWc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsW
  have hFull := h S D (reflectionExcludedPrimes_bad q) (reflectionExcludedPrimes_prime q)
    _ hmask m (OAI.ConcretePrimeRowBridge.idealGenerator f.val) W hWc b Y K M hbpos.le hY hK hM
      (fun x hx => (hsW hx).2) hD hWM
  rw [show outsideColumnCap b Y = b * Y from max_eq_right hBY] at hFull
  have hSub : T ⊆ (firstFrequencyDisk K).erase 0 := by
    intro z hzT
    obtain ⟨hz₀, hzK⟩ := hT z hzT
    refine Finset.mem_erase.mpr ⟨hz₀, (mem_firstFrequencyDisk _ _).mpr ?_⟩
    rwa [eisEmbedding_norm_sq_eq_absNorm_span]
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hFull
    _ ≤ (3 * C * b * M ^ 2) * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * Y)) ^ 2 := by
      change C * b * M ^ 2 * directDetectorEnvelope (1 / 5000) K (b * Y) *
        (cubeLogFactor (b * Y)) ^ 2 ≤ _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBudget (by positivity))
        (sq_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hz.le _))
          (sq_nonneg _)

def requires_long_column_estimate (k y r : ℝ) : Prop :=
  137 / 125 < k / 6 + y + r ∨ 549 / 500 < 5 * k / 6 + y / 3 + r

theorem bounds_of_requires_long_column_estimate {k y r ν : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hcol : y + ν + r ≤ 1)
    (hrow : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000)
    (h : requires_long_column_estimate k y r) :
    47 / 50 < y + r ∧ ν < 3 / 50 ∧ r < 6 / 25 ∧ 72 / 125 < k := by
  by_contra hout
  have h' : y + r ≤ 47 / 50 ∨ ν ≥ 3 / 50 ∨ r ≥ 6 / 25 ∨ k ≤ 72 / 125 := by
    simpa only [not_and_or, not_lt] using hout
  obtain ⟨hmix, hdual⟩ := direct_region_of_column_row_or_label hr hν hcol hrow h'
  exact h.elim (not_lt_of_ge hmix) (not_lt_of_ge hdual)

def HasHybridLongEnergyOn {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (region : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ degree : ℕ, ∀ W : ℝ → ℂ,
    Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
    ∀ M Dm : ℝ, 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → 0 < Dm →
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : ℕ) (θ Z k y r ν : ℝ), 1 < Z →
      0 ≤ k → 0 ≤ y → 0 ≤ r → 0 ≤ ν →
      k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000 → y + ν + r ≤ 1 →
      b ≤ Z ^ (3 / 1000 : ℝ) → b * Z ^ y ≤ D →
      region k y r →
      ∀ (T : Finset O), (∀ z ∈ T, z ≠ 0 ∧ N[J[z]] ≤ Z ^ k) →
      ∀ (Ψ : O →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
      ∀ (m : O), m ≠ 0 → N[J[m]] ≤ Dm * Z ^ r →
      ∀ f : idealRange (Z ^ ν),
        (∑ z ∈ T, ‖completedT
          (rowTwist (normHeightTwist Ψ θ) (m * excludedGenerator (reflectionExcludedPrimes q))
            (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W (Z ^ y)‖ ^ 2) ≤
          C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * Z ^ y)) ^ 2

set_option maxHeartbeats 900000 in
theorem hybrid_long_energy_of_critical {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (hb : 1 ≤ b) (hCritical : HasHybridLongEnergyOn χ a b requires_long_column_estimate) :
    HasHybridLongEnergyOn χ a b (fun _ _ _ => True) := by
  obtain ⟨degree, hCritical⟩ := hCritical
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨C₁, hC₁, hDirect⟩ := completedT_direct_on_relaxed_region q χ a b hb W hsW M hM hWM
  obtain ⟨C₂, hC₂, hCritical⟩ := hCritical W hsW hW M Dm hM hWM hDm
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro D θ Z k y r ν hZ hk hy hr hν hrow hcol hbZ hD _ T hT Ψ hΨ m hm hmc f
  let E := Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * Z ^ y)) ^ 2
  let P := (1 + ‖θ‖) ^ degree
  have hE : 0 ≤ E := by positivity
  have hP : 1 ≤ P := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  by_cases hmix : k / 6 + y + r ≤ 137 / 125
  · by_cases hdual : 5 * k / 6 + y / 3 + r ≤ 549 / 500
    · have h := hDirect D θ Z k y r ν hZ hk hy hr hrow (by linarith only [hcol, hν])
        hbZ hD hmix hdual T hT Ψ hΨ m f
      refine h.trans ?_
      calc
        _ = C₁ * E := by unfold E; ring
        _ ≤ ((C₁ + C₂) * P) * E :=
          mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_right hC₂.le).trans (le_mul_of_one_le_right (by positivity) hP)) hE
        _ = _ := by unfold P E; ring
    · refine (hCritical D θ Z k y r ν hZ hk hy hr hν hrow hcol hbZ hD
        (Or.inr (lt_of_not_ge hdual)) T hT Ψ hΨ m hm hmc f).trans ?_
      gcongr
      exact le_add_of_nonneg_left hC₁.le
  · refine (hCritical D θ Z k y r ν hZ hk hy hr hν hrow hcol hbZ hD
      (Or.inl (lt_of_not_ge hmix)) T hT Ψ hΨ m hm hmc f).trans ?_
    gcongr
    exact le_add_of_nonneg_left hC₁.le

#print axioms direct_envelope_on_relaxed_region
#print axioms direct_region_of_column_row_or_label
#print axioms completedT_direct_on_relaxed_region
#print axioms bounds_of_requires_long_column_estimate
#print axioms hybrid_long_energy_of_critical

end GoldbachHybridDirectRowRegion
