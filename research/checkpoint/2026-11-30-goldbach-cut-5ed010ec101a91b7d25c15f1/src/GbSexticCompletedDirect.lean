import SexticCompletedCubeFibres
import SexticDirectDetectorActual

namespace GoldbachSexticCompletedDirect

open OAI.CanonicalRowCompletion
open OAI.CompletedGauss (completedT)
open OAI.CanonicalQuadraticSieve (columnDyadicLength fixedBadPrimes)
open OAI.ActualEisensteinCubic (O)
open OAI.SecondPassArithmetic (firstFrequencyDisk)
open GoldbachSexticDirectDetector GoldbachSexticCompletedRowSplit
open GoldbachSexticActualBootstrap (actual_uniform_transposed_endpoint)
open scoped BigOperators Classical

theorem directDetectorEnvelope_mono_column
    {ε K L L' : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (hL : 1 ≤ L) (hLL' : L ≤ L') :
    directDetectorEnvelope ε K L ≤ directDetectorEnvelope ε K L' := by
  have hK0 := zero_le_one.trans hK
  have hL0 := zero_le_one.trans hL
  have hL'0 := hL0.trans hLL'
  unfold directDetectorEnvelope
  gcongr

theorem completedT_disk_energy_of_actual_detector (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal O)) (D : ℕ) (_hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) →
      ∀ (m f : O) (W : ℝ → ℂ), HasCompactSupport W →
      ∀ b Y K M : ℝ, 0 ≤ b → 0 < Y → 1 ≤ K → 0 ≤ M →
        (∀ t, W t ≠ 0 → t ≤ b) → b * Y ≤ D → (∀ t, ‖W t‖ ≤ M) →
        (∑ z ∈ (firstFrequencyDisk K).erase 0, ‖completedT (rowTwist Ψ (m * excludedGenerator S) f z) W Y‖ ^ 2) ≤
          C * b * M ^ 2 * directDetectorEnvelope ε K (outsideColumnCap b Y) *
            (256 * (columnDyadicLength (b * Y + 1) + 1 : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hOp⟩ := sharpened_detector_of_uniform actual_uniform_transposed_endpoint ε hε
  refine ⟨128 * C, by positivity, ?_⟩
  intro S D hbad hSp Ψ hΨ m f W hWc b Y K M hb hY hK hM hW hD hWM
  let L := outsideColumnCap b Y
  let E := 128 * C * b * M ^ 2 * directDetectorEnvelope ε K L
  have hL : 1 ≤ L := le_max_left _ _
  have hE : 0 ≤ E := by
    have hEn := directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hK) (zero_le_one.trans hL)
    dsimp only [E]
    positivity
  apply completedT_rows_energy_le_of_normalizedCubeRows ((firstFrequencyDisk K).erase 0)
    S D hbad hSp Ψ hΨ m f W hWc b Y E hb hY hE hW hD
  intro J hJ
  let X := cubeScale Y J
  have hX : 0 < X := activeCubeScale_pos hY hJ
  have hXY : X ≤ Y := activeCubeScale_le hY.le hJ
  have hLX : 1 ≤ b * X := (Finset.mem_filter.mp hJ).2
  have hScale : outsideColumnCap b X = b * X := max_eq_right hLX
  have hcapX : b * X ≤ D := (mul_le_mul_of_nonneg_left hXY hb).trans hD
  have hLL' : b * X ≤ L := (mul_le_mul_of_nonneg_left hXY hb).trans (le_max_right _ _)
  have hrow := outsideCanonicalRow_disk_energy_of_operator hC.le
    (fun _ _ hK' hL' => directDetectorEnvelope_nonneg (zero_le_one.trans hK') (zero_le_one.trans hL'))
    hOp S D hbad hSp Ψ hΨ m f W b X K M hX hK hM hW hcapX hWM
  rw [hScale] at hrow
  have hval (z : O) :
      ‖normalizedCubeRow S D hbad Ψ m f z W Y J‖ ^ 2 =
        X⁻¹ * ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2 := by
    change ‖(Real.sqrt X : ℂ)⁻¹ * outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2 = _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt hX.le]
  simp_rw [hval, ← Finset.mul_sum]
  have henv := directDetectorEnvelope_mono_column hε.le hK hLX hLL'
  calc
    _ ≤ X⁻¹ * ((128 * C) * directDetectorEnvelope ε K (b * X) * (b * X * M ^ 2)) :=
      mul_le_mul_of_nonneg_left hrow (by positivity)
    _ ≤ X⁻¹ * ((128 * C) * directDetectorEnvelope ε K L * (b * X * M ^ 2)) := by
      gcongr
    _ = E := by dsimp only [E]; field_simp [ne_of_gt hX]

#print axioms completedT_disk_energy_of_actual_detector

end GoldbachSexticCompletedDirect
