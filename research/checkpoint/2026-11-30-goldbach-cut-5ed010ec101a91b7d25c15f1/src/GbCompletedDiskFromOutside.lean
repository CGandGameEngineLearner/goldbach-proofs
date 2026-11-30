import GbNormalizedOutsideDisk
import GbUnitRowLargeCompletedCubes

namespace GoldbachCompletedDiskFromOutside

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CanonicalQuadraticSieve (idealRange)
open OAI.SecondPassArithmetic (firstFrequencyDisk normHeightTwist normHeightTwist_norm_le)
open OAI.ConcretePrimeRowBridge (idealGenerator)
open OAI.CompletedGauss (completedT cubeWeight)
open GoldbachSexticFixedLabelWidth GoldbachSexticCompletedRowSplit GoldbachUnitRowLongRefinement
open GoldbachNormalizedOutsideDisk GoldbachDoubleDiskScales
open GoldbachLongDiskInterface (cubeLogFactor cubeLogFactor_mono one_le_cubeLogFactor)
open scoped Classical BigOperators ContDiff

local notation "N[" I "]" => (Ideal.absNorm (I : Ideal O) : ℝ)

/-- Doubling the cutoff in the radial weight recovers the original full disk,
with the original conductor and label norms. -/
theorem full_disk_of_half_disk {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hHalf : HasNormalizedOutsideDiskBound χ a b 2) : HasNormalizedOutsideDiskBound χ a b 1 := by
  obtain ⟨degree, hH⟩ := hHalf
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨C, hC, hHalfW⟩ := hH W hsW hW M Dm hM hWM hDm
  let L := (4 : ℝ) ^ (1 + 663 / 4000 : ℝ)
  refine ⟨C * L, by unfold L; positivity, ?_⟩
  intro D θ Z k X r ν hZ hk hr hν hX hBX hbZ hD hrow hcol Ψ hΨ m hm hmCap f
  obtain ⟨k', r', ν', hk', hr', hν', hKP, hRP, hNP, hRowP, hColP, hScale⟩ :=
    double_disk_scales Z k r ν hZ hk hr hν hrow
  have hZP : 1 < 4 * Z := by linarith only [hZ]
  have hBP : b ≤ (4 * Z) ^ (1 / 100000 : ℝ) :=
    hbZ.trans (Real.rpow_le_rpow (le_trans zero_le_one hZ.le) (by linarith only [hZ]) (by norm_num))
  let f' : idealRange ((4 * Z) ^ ν') := ⟨f.val, by rw [hNP]; exact f.property⟩
  have h := hHalfW D θ (4 * Z) k' X r' ν' hZP hk' hr' hν' hX hBX hBP hD hRowP
    (hcol.trans hColP) Ψ hΨ m hm (by rwa [hRP]) f'
  dsimp only at h ⊢
  rw [hKP, hScale] at h
  rw [show 2 * Z ^ k / 2 = Z ^ k by ring] at h
  rw [div_one]
  exact h.trans_eq (by unfold L; ring)

/-- A uniform actual normalized row bound transfers to all completed cube
fibres through the original inverse-norm Cauchy estimate. -/
theorem completed_disk_of_normalized_outside {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hb : 1 ≤ b) (hDisk : HasNormalizedOutsideDiskBound χ a b 1) :
    ∃ degree : ℕ, ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∀ M Dm : ℝ, 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
        ∀ (D : ℕ) (θ Z k X Y r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r → 0 ≤ ν →
          0 < Y → Y ≤ X → 0 < X → b ≤ Z ^ (1 / 100000 : ℝ) → b * X ≤ D →
          k + 2 * r ≤ 99901 / 100000 → X ≤ Z ^ (1 - ν - r) →
          ∀ (Ψ : O →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
          ∀ m : O, m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
          ∀ f : idealRange (Z ^ ν),
            let S := reflectionExcludedPrimes q
            let l := idealGenerator f.val
            let Ψ' := normHeightTwist Ψ θ
            (∑ z ∈ (firstFrequencyDisk (Z ^ k)).erase 0,
              ‖completedT (rowTwist Ψ' (m * excludedGenerator S) l z) W Y‖ ^ 2) ≤
              C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000) * (cubeLogFactor (b * X)) ^ 2 := by
  obtain ⟨degree, hRow⟩ := hDisk
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨C, hC, hRow⟩ := hRow W hsW hW M Dm hM hWM hDm
  refine ⟨C, hC, ?_⟩
  intro D θ Z k X Y r ν hZ hk hr hν hY hYX _hX hbZ hD hrow hcol Ψ hΨ m hm hmCap f
  let S := reflectionExcludedPrimes q
  let hbad := reflectionExcludedPrimes_bad q
  let l := idealGenerator f.val
  let Ψ' := normHeightTwist Ψ θ
  let R := (firstFrequencyDisk (Z ^ k)).erase 0
  let Q := activeCompletedCubes b Y
  let E := C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000)
  have hb0 := zero_le_one.trans hb
  have hΨ' (z : O) : ‖Ψ' z‖ ≤ 1 :=
    (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
  have hComp : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsW
  have hYcap : b * Y ≤ D := (mul_le_mul_of_nonneg_left hYX hb0).trans hD
  have hEvery (J : Ideal O) (hJ : J ∈ Q) :
      (∑ z ∈ R, ‖normalizedCubeRow S D hbad Ψ' m l z W Y J‖ ^ 2) ≤ E := by
    have hJY := activeCubeScale_le hY.le hJ
    have h := hRow D θ Z k (cubeScale Y J) r ν hZ hk hr hν (activeCubeScale_pos hY hJ)
      (Finset.mem_filter.mp hJ).2 hbZ ((mul_le_mul_of_nonneg_left hJY hb0).trans hYcap)
      hrow (hJY.trans (hYX.trans hcol)) Ψ hΨ m hm hmCap f
    simpa only [normalizedCubeRow, div_one] using h
  change (∑ z ∈ R, ‖completedT (rowTwist Ψ' (m * excludedGenerator S) l z) W Y‖ ^ 2) ≤
    E * (cubeLogFactor (b * X)) ^ 2
  simp_rw [completedT_eq_active_cube_sum S D hbad (reflectionExcludedPrimes_prime q)
    Ψ' m l _ W hComp b Y hb0 hY (fun t ht => (hsW ht).2) hYcap]
  apply (completed_cube_subsum_energy_le R S D hbad Ψ' hΨ' m l W b Y E (by positivity)
    Q (fun _ h => h) hEvery).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (zero_le_one.trans (one_le_cubeLogFactor _))
    (cubeLogFactor_mono (mul_nonneg hb0 hY.le) (mul_le_mul_of_nonneg_left hYX hb0)) _

#print axioms full_disk_of_half_disk
#print axioms completed_disk_of_normalized_outside

end GoldbachCompletedDiskFromOutside
