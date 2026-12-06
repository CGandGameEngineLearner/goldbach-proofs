import GbLongBoundHalfDisk
import GbRelaxedEnergyBridge
import GbUnitRowLargeCompletedCubes

namespace GoldbachLongBoundCompleted

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CanonicalQuadraticSieve (idealRange)
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk normHeightTwist normHeightTwist_norm_le)
open OAI.ConcretePrimeRowBridge (idealGenerator)
open OAI.CompletedGauss (completedT)
open GoldbachSexticFixedLabelWidth GoldbachSexticCompletedRowSplit GoldbachUnitRowLongRefinement
open GoldbachLongBoundHalfDisk GoldbachRelaxedEnergyBridge GoldbachSmoothedRowMajorant
open GoldbachLongDiskInterface (cubeLogFactor)
open scoped Classical BigOperators ContDiff SchwartzMap

/-- Doubling the physical row cap can be absorbed into the reference scale.
The conductor and label bounds keep exactly the same values. -/
private theorem amplified_disk_scales (Z k r ν A : ℝ) (hZ : 1 < Z) (hA : 4 ≤ A)
    (hk : 0 ≤ k) (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hRow : k + 2 * r ≤ 991 / 1000) :
    ∃ k' r' ν' : ℝ, 0 ≤ k' ∧ 0 ≤ r' ∧ 0 ≤ ν' ∧
      (A * Z) ^ k' = 2 * Z ^ k ∧ (A * Z) ^ r' = Z ^ r ∧ (A * Z) ^ ν' = Z ^ ν ∧
      k' + 2 * r' ≤ 991 / 1000 ∧
      Z ^ (1 - ν - r) ≤ (A * Z) ^ (1 - ν' - r') ∧
      (A * Z) ^ (1 - r' + 3 / 20) =
        A ^ (1 + 3 / 20 : ℝ) * Z ^ (1 - r + 3 / 20) := by
  let B : ℝ := A * Z
  have hz := zero_lt_one.trans hZ
  have hA1 : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 4).trans hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hBZ : Z ≤ B := le_mul_of_one_le_left hz.le hA1
  have hB : 1 < B := hZ.trans_le hBZ
  have hb := zero_lt_one.trans hB
  let k' := Real.logb B (2 * Z ^ k)
  let r' := Real.logb B (Z ^ r)
  let ν' := Real.logb B (Z ^ ν)
  have hk' : B ^ k' = 2 * Z ^ k := Real.rpow_logb hb hB.ne' (by positivity)
  have hr' : B ^ r' = Z ^ r := Real.rpow_logb hb hB.ne' (by positivity)
  have hν' : B ^ ν' = Z ^ ν := Real.rpow_logb hb hB.ne' (by positivity)
  have hK1 : 1 ≤ 2 * Z ^ k := by linarith only [Real.one_le_rpow hZ.le hk]
  refine ⟨k', r', ν', Real.logb_nonneg hB hK1, Real.logb_nonneg hB (Real.one_le_rpow hZ.le hr),
    Real.logb_nonneg hB (Real.one_le_rpow hZ.le hν), hk', hr', hν', ?_, ?_, ?_⟩
  · change k' + 2 * r' ≤ 991 / 1000
    apply (Real.rpow_le_rpow_left_iff hB).mp
    have hSq (v a : ℝ) (hv : 0 ≤ v) : v ^ (2 * a) = (v ^ a) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
      congr 1
      push_cast
      ring
    have hFour : 2 ≤ A ^ (991 / 1000 : ℝ) := by
      calc
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
        _ ≤ (4 : ℝ) ^ (991 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hA (by norm_num)
    calc
      _ = (2 : ℝ) * Z ^ (k + 2 * r) := by
        rw [Real.rpow_add hb, hSq B r' hb.le, hk', hr', Real.rpow_add hz, hSq Z r hz.le]
        ring
      _ ≤ 2 * Z ^ (991 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ.le hRow) (by norm_num)
      _ ≤ A ^ (991 / 1000 : ℝ) * Z ^ (991 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hFour (by positivity)
      _ = _ := (Real.mul_rpow hA0 hz.le).symm
  · change _ ≤ B ^ (1 - ν' - r')
    rw [Real.rpow_sub hz, Real.rpow_sub hz, Real.rpow_one,
      Real.rpow_sub hb, Real.rpow_sub hb, Real.rpow_one, hν', hr']
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hBZ
      (by positivity)) (by positivity)
  · change B ^ (1 - r' + 3 / 20) = _
    rw [show (1 - r' + 3 / 20 : ℝ) = (1 + 3 / 20) - r' by ring,
      Real.rpow_sub hb, hr', show (1 - r + 3 / 20 : ℝ) = (1 + 3 / 20) - r by ring,
      Real.rpow_sub hz]
    dsimp only [B]
    rw [Real.mul_rpow hA0 hz.le]
    ring

/-- The normalized half-disk bound controls every active column cube and
    hence the actual completed row. -/
theorem relaxed_long_energy_of_half_disk {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hb : 1 ≤ b) (hHalf : HasRelaxedNormalizedDiskBound χ a b 2) :
    HasRelaxedLongEnergy χ a b := by
  obtain ⟨degree, hHalf⟩ := hHalf
  let A := 4 * b ^ (100000 : ℝ)
  have hb0 := zero_le_one.trans hb
  have hA : 4 ≤ A := le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hb (by norm_num))
  have hA1 : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 4).trans hA
  have hA0 := zero_le_one.trans hA1
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨C, hC, hRow⟩ := hHalf W hsW hW M Dm hM hWM hDm
  let C' := C * A ^ (1 + 3 / 20 : ℝ)
  refine ⟨C', by unfold C'; positivity, ?_⟩
  intro D θ Z k y r ν hZ hk _hy hr hν hrow hcol _hbZ hD _hlong T hRows Ψ hΨ m hm hmCap f
  let Y := Z ^ y
  let S := reflectionExcludedPrimes q
  let hbad := reflectionExcludedPrimes_bad q
  let l := idealGenerator f.val
  let Ψ' := normHeightTwist Ψ θ
  let R := (firstFrequencyDisk (Z ^ k)).erase 0
  let Q := activeCompletedCubes b Y
  let E := C' * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 3 / 20)
  have hz := zero_lt_one.trans hZ
  have hY : 0 < Y := Real.rpow_pos_of_pos hz _
  have hAZ : A ≤ A * Z := le_mul_of_one_le_right hA0 hZ.le
  have hZ' : 1 < A * Z := hZ.trans_le (le_mul_of_one_le_left hz.le hA1)
  have hbSmall : b ≤ (A * Z) ^ (1 / 100000 : ℝ) := by
    calc
      _ = (b ^ (100000 : ℝ)) ^ (1 / 100000 : ℝ) := by
        rw [← Real.rpow_mul hb0, show (100000 : ℝ) * (1 / 100000) = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans hAZ) (by norm_num)
  have hcol' : Y ≤ Z ^ (1 - ν - r) :=
    Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith only [hcol])
  obtain ⟨k', r', ν', hk', hr', hν', hKP, hRP, hNP, hRowP, hColP, hScale⟩ :=
    amplified_disk_scales Z k r ν A hZ hA hk hr hν hrow
  let f' : idealRange ((A * Z) ^ ν') := ⟨f.val, by rw [hNP]; exact f.property⟩
  have hΨ' (z : O) : ‖Ψ' z‖ ≤ 1 :=
    (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
  have hComp : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsW
  have hEvery (J : Ideal O) (hJ : J ∈ Q) :
      (∑ z ∈ R, ‖normalizedCubeRow S D hbad Ψ' m l z W Y J‖ ^ 2) ≤ E := by
    have hJY := activeCubeScale_le hY.le hJ
    have h := hRow D θ (A * Z) k' (cubeScale Y J) r' ν' hZ' hk' hr' hν'
      (activeCubeScale_pos hY hJ) (Finset.mem_filter.mp hJ).2 hbSmall
      ((mul_le_mul_of_nonneg_left hJY hb0).trans hD) hRowP (hJY.trans (hcol'.trans hColP))
      Ψ hΨ m hm (by rwa [hRP]) f'
    dsimp only at h
    rw [hKP, show 2 * Z ^ k / 2 = Z ^ k by ring, hScale] at h
    calc
      _ ≤ C * (1 + ‖θ‖) ^ degree * (A ^ (1 + 3 / 20 : ℝ) * Z ^ (1 - r + 3 / 20)) := by
        simpa only [normalizedCubeRow] using h
      _ = E := by unfold E C'; ring
  have hCompleted : (∑ z ∈ R, ‖completedT (rowTwist Ψ' (m * excludedGenerator S) l z) W Y‖ ^ 2) ≤
      E * (cubeLogFactor (b * Y)) ^ 2 := by
    simp_rw [completedT_eq_active_cube_sum S D hbad (reflectionExcludedPrimes_prime q)
      Ψ' m l _ W hComp b Y hb0 hY (fun t ht => (hsW ht).2) hD]
    exact completed_cube_subsum_energy_le R S D hbad Ψ' hΨ' m l W b Y E (by unfold E C'; positivity)
      Q (fun _ h => h) hEvery
  have hSub : T ⊆ R := by
    intro z hzT
    obtain ⟨hz0, hnorm⟩ := hRows z hzT
    refine Finset.mem_erase.mpr ⟨hz0, (mem_firstFrequencyDisk _ _).mpr ?_⟩
    rwa [eisEmbedding_norm_sq_eq_absNorm_span]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)).trans hCompleted

/-- Only the small-common Poisson contribution is needed to obtain the
    relaxed long-column energy for the actual coefficients. -/
theorem relaxed_long_energy_of_small_common_dual {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hb : 1 ≤ b)
    (hDual : ∀ Φ : 𝓢(ℝ, ℂ), Function.support Φ ⊆ Set.Iic 1 →
      HasRelaxedSmallCommonDualBudget Φ χ a b) : HasRelaxedLongEnergy χ a b := by
  obtain ⟨v, Φ, Cw, hCw, hΦ, hCut, hv, hvOne⟩ := exists_half_disk_majorant
  exact relaxed_long_energy_of_half_disk χ a b hb
    (half_disk_of_relaxed_small_common_dual χ a b hb v Φ Cw hCw.le hΦ hCut hv hvOne (hDual Φ hCut))

#print axioms relaxed_long_energy_of_small_common_dual

end GoldbachLongBoundCompleted
