import GbLongDiskInterface

namespace GoldbachUnitRowLongRefinement

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CubicEisenstein hiding O
open OAI.CanonicalQuadraticSieve (fixedBadPrimes columnDyadicLength finite_inverse_norm_sum ideal_reciprocal_cauchy)
open OAI.CompletedGauss hiding O
open OAI.SecondPassArithmetic (firstFrequencyDisk)
open GoldbachSexticCompletedRowSplit GoldbachSexticDirectDetector GoldbachSexticCompletedDirect
open GoldbachSexticActualBootstrap (actual_uniform_transposed_endpoint)
open GoldbachLongDiskInterface (cubeLogFactor short_direct_envelope_power)
open scoped Classical BigOperators

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- The Cauchy bound for a subset of the exact completed cube sum. -/
theorem completed_cube_subsum_energy_le
    (rows : Finset O) (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (Ψ : O →* ℂ) (hΨ : ∀ x, ‖Ψ x‖ ≤ 1) (m f : O)
    (W : ℝ → ℂ) (b Y E : ℝ) (hE : 0 ≤ E)
    (Q : Finset Id) (hSub : Q ⊆ activeCompletedCubes b Y)
    (hCube : ∀ J ∈ Q, (∑ z ∈ rows, ‖normalizedCubeRow S D hbad Ψ m f z W Y J‖ ^ 2) ≤ E) :
    (∑ z ∈ rows, ‖∑ J ∈ Q, cubeWeight (rowTwist Ψ (m * excludedGenerator S) f z) J *
      normalizedCubeRow S D hbad Ψ m f z W Y J‖ ^ 2) ≤
      E * (cubeLogFactor (b * Y)) ^ 2 := by
  let w (J : Id) := 1 / N[J]
  let A := ∑ J ∈ Q, w J
  let Φ (z : O) := rowTwist Ψ (m * excludedGenerator S) f z
  let v (z : O) (J : Id) := normalizedCubeRow S D hbad Ψ m f z W Y J
  have hNZ (J : Id) (hJ : J ∈ Q) : J ≠ 0 := activeCompletedCubes_ne_zero (hSub hJ)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun J _ => by positivity [show 0 ≤ N[J] from Nat.cast_nonneg _])
  have hz (z : O) :
      ‖∑ J ∈ Q, cubeWeight (Φ z) J * v z J‖ ^ 2 ≤ A * ∑ J ∈ Q, w J * ‖v z J‖ ^ 2 := by
    apply (ideal_reciprocal_cauchy Q hNZ (fun J => cubeWeight (Φ z) J * v z J)).trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply Finset.sum_le_sum
    intro J hJ
    have hN : 0 < N[J] := zero_lt_one.trans_le (norm_at_least_one _ (hNZ J hJ))
    have hC := cubeWeight_norm_le (Φ z) (rowTwist_norm Ψ hΨ _ _ _) J
    rw [norm_mul]
    calc
      _ ≤ N[J] * ((1 / N[J]) * ‖v z J‖) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) 2
      _ = _ := by unfold w; field_simp
  have hWgt (J : Id) : 0 ≤ w J := by unfold w; positivity
  have hmass : A ≤ 256 * (columnDyadicLength (b * Y + 1) + 1 : ℝ) :=
    finite_inverse_norm_sum Q _ hNZ (fun J hJ => ((mem_shortCubeRange _ _).mp (Finset.mem_filter.mp (hSub hJ)).1).2.le)
  calc
    _ ≤ ∑ z ∈ rows, A * ∑ J ∈ Q, w J * ‖v z J‖ ^ 2 :=
      Finset.sum_le_sum (fun z _ => hz z)
    _ = A * ∑ J ∈ Q, w J * ∑ z ∈ rows, ‖v z J‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ A * ∑ J ∈ Q, w J * E :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun J hJ => mul_le_mul_of_nonneg_left (hCube J hJ) (hWgt J))) hA
    _ = E * A ^ 2 := by rw [← Finset.sum_mul]; change A * (A * E) = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hmass 2) hE

def largeCompletedCubes (b Y Z : ℝ) : Finset Id :=
  (activeCompletedCubes b Y).filter (fun J => Z ^ (1 / 50 : ℝ) ≤ N[J])

def smallCompletedCubes (b Y Z : ℝ) : Finset Id :=
  (activeCompletedCubes b Y).filter (fun J => N[J] < Z ^ (1 / 50 : ℝ))

theorem completedT_eq_small_add_large_cube (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (hSp : ∀ P ∈ S, Prime P) (Ψ : O →* ℂ) (m f z : O) (W : ℝ → ℂ)
    (hWc : HasCompactSupport W) (b Y Z : ℝ) (hb : 0 ≤ b) (hY : 0 < Y)
    (hW : ∀ t, W t ≠ 0 → t ≤ b) (hD : b * Y ≤ D) :
    let v (J : Id) := cubeWeight (rowTwist Ψ (m * excludedGenerator S) f z) J *
      normalizedCubeRow S D hbad Ψ m f z W Y J
    completedT (rowTwist Ψ (m * excludedGenerator S) f z) W Y =
      (∑ J ∈ smallCompletedCubes b Y Z, v J) + ∑ J ∈ largeCompletedCubes b Y Z, v J := by
  dsimp only
  rw [completedT_eq_active_cube_sum S D hbad hSp Ψ m f z W hWc b Y hb hY hW hD]
  simpa only [smallCompletedCubes, largeCompletedCubes, not_lt] using
    (Finset.sum_filter_add_sum_filter_not (activeCompletedCubes b Y)
      (fun J => N[J] < Z ^ (1 / 50 : ℝ))
      (fun J => cubeWeight (rowTwist Ψ (m * excludedGenerator S) f z) J *
        normalizedCubeRow S D hbad Ψ m f z W Y J)).symm

theorem unit_cube_retained (b Y Z : ℝ) (hBY : 1 ≤ b * Y) (hZ : 1 < Z) :
    (1 : Id) ∈ activeCompletedCubes b Y ∧ (1 : Id) ∉ largeCompletedCubes b Y Z := by
  have hN : N[(1 : Id)] = 1 := by simp [Ideal.one_eq_top, Ideal.absNorm_top]
  have hUnit : (1 : Id) ∈ activeCompletedCubes b Y := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_shortCubeRange _ _).mpr ⟨one_ne_zero, ?_⟩, ?_⟩
    · rw [hN]; linarith
    · simpa only [cubeScale, hN, one_pow, div_one] using hBY
  refine ⟨hUnit, fun h => ?_⟩
  have hx := (Finset.mem_filter.mp h).2
  rw [hN] at hx
  exact (Real.one_lt_rpow hZ (by norm_num : 0 < (1 / 50 : ℝ))).not_ge hx

/-- The unit cube has coefficient one and carries the full original column scale. -/
theorem unit_cube_operator_eq
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (hSp : ∀ P ∈ S, Prime P) (Ψ : O →* ℂ) (m f z : O) (W : ℝ → ℂ)
    (b Y : ℝ) (hY : 0 < Y) (hW : ∀ t, W t ≠ 0 → t ≤ b) (hD : b * Y ≤ D) :
    cubeWeight (rowTwist Ψ (m * excludedGenerator S) f z) (1 : Id) *
      normalizedCubeRow S D hbad Ψ m f z W Y 1 =
      (Real.sqrt Y : ℂ)⁻¹ * ∑ I ∈ outsideColumns S D b Y,
        idealRowHom z I * outsideCoefficient S Ψ m f W Y I := by
  have hN : N[(1 : Id)] = 1 := by simp [Ideal.one_eq_top, Ideal.absNorm_top]
  rw [map_one, one_mul, normalizedCubeRow, cubeScale, hN, one_pow, div_one,
    outsideCanonicalRow_eq_operator S D hbad hSp Ψ m f z W b Y hY hW hD]

/-- A cube of sufficient norm shortens its own actual outside column window.
This controls the corresponding exact part of the completed sum, for any row
subset, including rows with unit sixth-power part. -/
theorem large_completed_cube_component_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ x, ‖Ψ x‖ ≤ 1) →
      ∀ (m f : O) (W : ℝ → ℂ) (b M Z k Y r ν : ℝ),
      1 ≤ b → 0 ≤ M → 1 ≤ Z → 0 ≤ k → 0 < Y → 0 ≤ r → 0 ≤ ν →
      (∀ t, W t ≠ 0 → t ≤ b) → (∀ t, ‖W t‖ ≤ M) →
      b ≤ Z ^ (3 / 1000 : ℝ) → b * Y ≤ D →
      k + 2 * r ≤ 14 / 15 + 1 / 1000 → Y ≤ Z ^ (1 - ν - r) →
      ∀ rows : Finset O, rows ⊆ (firstFrequencyDisk (Z ^ k)).erase 0 →
      (∑ z ∈ rows, ‖∑ J ∈ largeCompletedCubes b Y Z,
        cubeWeight (rowTwist Ψ (m * excludedGenerator S) f z) J *
          normalizedCubeRow S D hbad Ψ m f z W Y J‖ ^ 2) ≤
        C * b * M ^ 2 * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * Y)) ^ 2 := by
  obtain ⟨C, hC, hOp⟩ := sharpened_detector_of_uniform actual_uniform_transposed_endpoint
    (1 / 5000) (by norm_num)
  refine ⟨3 * (128 * C), by positivity, ?_⟩
  intro S D hbad hSp Ψ hΨ m f W b M Z k Y r ν hb hM hZ hk hY hr hν hW hWM hbZ hD hRow hCol rows hRows
  let K := Z ^ k
  let E := (3 * (128 * C)) * b * M ^ 2 * Z ^ (1 - r + 1 / 10)
  have hK : 1 ≤ K := Real.one_le_rpow hZ hk
  have hZ₀ := zero_lt_one.trans_le hZ
  have hE : 0 ≤ E := by unfold E; positivity
  apply completed_cube_subsum_energy_le rows S D hbad Ψ hΨ m f W b Y E hE
    (largeCompletedCubes b Y Z) (Finset.filter_subset _ _)
  intro J hJ
  obtain ⟨hActive, hLarge⟩ := Finset.mem_filter.mp hJ
  let X := cubeScale Y J
  have hX : 0 < X := activeCubeScale_pos hY hActive
  have hXY : X ≤ Y := activeCubeScale_le hY.le hActive
  have hLX : 1 ≤ b * X := (Finset.mem_filter.mp hActive).2
  have hScale : outsideColumnCap b X = b * X := max_eq_right hLX
  have hXD : b * X ≤ D := (mul_le_mul_of_nonneg_left hXY (zero_le_one.trans hb)).trans hD
  have hCubePow : (Z ^ (1 / 50 : ℝ)) ^ 3 = Z ^ (3 / 50 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ₀.le]
    norm_num
  have hDen : Z ^ (3 / 50 : ℝ) ≤ N[J] ^ 3 := by
    rw [← hCubePow]
    exact pow_le_pow_left₀ (by positivity) hLarge 3
  have hShort : X ≤ Z ^ (47 / 50 - ν - r) := by
    calc
      _ ≤ Y / Z ^ (3 / 50 : ℝ) :=
        div_le_div_of_nonneg_left hY.le (Real.rpow_pos_of_pos hZ₀ _) hDen
      _ ≤ (Z ^ (1 - ν - r)) / Z ^ (3 / 50 : ℝ) :=
        div_le_div_of_nonneg_right hCol (by positivity)
      _ = _ := by rw [← Real.rpow_sub hZ₀]; congr 1; ring
  have hCap : outsideColumnCap b X ≤ Z ^ (943 / 1000 - r) := by
    rw [hScale]
    calc
      _ ≤ (Z ^ (3 / 1000 : ℝ)) * Z ^ (47 / 50 - ν - r) :=
        mul_le_mul hbZ hShort hX.le (by positivity)
      _ = Z ^ (943 / 1000 - ν - r) := by rw [← Real.rpow_add hZ₀]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hν])
  have hBound := (directDetectorEnvelope_mono_column (by norm_num : (0 : ℝ) ≤ 1 / 5000)
    hK (le_max_left _ _) hCap).trans
      (short_direct_envelope_power hZ hr (by linarith only [hRow, hr])
        (show (943 / 1000 - r) + r ≤ 943 / 1000 by linarith))
  change directDetectorEnvelope (1 / 5000) K (outsideColumnCap b X) ≤ 3 * Z ^ (1 - r + 1 / 10) at hBound
  rw [hScale] at hBound
  have hOut := outsideCanonicalRow_disk_energy_of_operator hC.le
    (fun _ _ hK' hL' => directDetectorEnvelope_nonneg (zero_le_one.trans hK') (zero_le_one.trans hL'))
    hOp S D hbad hSp Ψ hΨ m f W b X K M hX hK hM hW hXD hWM
  change (∑ z ∈ (firstFrequencyDisk K).erase 0, ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2) ≤
    (128 * C) * directDetectorEnvelope (1 / 5000) K (outsideColumnCap b X) *
      (outsideColumnCap b X * M ^ 2) at hOut
  rw [hScale] at hOut
  have hval (z : O) :
      ‖normalizedCubeRow S D hbad Ψ m f z W Y J‖ ^ 2 =
        X⁻¹ * ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2 := by
    change ‖(Real.sqrt X : ℂ)⁻¹ * outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2 = _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt hX.le]
  simp_rw [hval, ← Finset.mul_sum]
  have hRestrict :
      (∑ z ∈ rows, ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2) ≤
        ∑ z ∈ (firstFrequencyDisk K).erase 0, ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hRows (fun z _ _ => sq_nonneg _)
  calc
    _ ≤ X⁻¹ * ((128 * C) * directDetectorEnvelope (1 / 5000) K (b * X) * (b * X * M ^ 2)) :=
      mul_le_mul_of_nonneg_left (hRestrict.trans hOut) (inv_nonneg.mpr hX.le)
    _ ≤ X⁻¹ * ((128 * C) * (3 * Z ^ (1 - r + 1 / 10)) * (b * X * M ^ 2)) := by
      gcongr
    _ = E := by dsimp only [E]; field_simp [hX.ne']

#print axioms completed_cube_subsum_energy_le
#print axioms unit_cube_retained
#print axioms unit_cube_operator_eq
#print axioms completedT_eq_small_add_large_cube
#print axioms large_completed_cube_component_energy

end
end GoldbachUnitRowLongRefinement
