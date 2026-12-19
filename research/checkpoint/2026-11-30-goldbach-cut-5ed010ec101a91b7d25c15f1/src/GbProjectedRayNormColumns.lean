import GbPoissonColumnWindowNormalization

namespace GoldbachProjectedRayNormColumns

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator norm_at_least_one)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.FourierBridge
open GoldbachSexticDirectDetector GoldbachProjectedLargeDualBand GoldbachProjectedCommonDivisor
open GoldbachProjectedDivisorColumns GoldbachPoissonColumnWindowNormalization GoldbachActualDualGaussRaySaving
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

noncomputable def rayProject (P : ProjectedProfile) (r : Coord) : ProjectedProfile :=
  {P with phase := fun s => if s = r then P.phase s else 0}

theorem rayProject_phase_le (P : ProjectedProfile) (r : Coord) (B : ℝ)
    (hB : 0 ≤ B) (hP : ∀ s, odd s → ‖P.phase s‖ ≤ B) (s : Coord) (hs : odd s) :
    ‖(rayProject P r).phase s‖ ≤ B := by
  by_cases h : s = r
  · simpa only [rayProject,h,ite_true] using hP s hs
  · simpa only [rayProject,h,ite_false,norm_zero] using hB

private theorem logPhase_at_zero (x : ℝ) : logPhase 0 x = 1 := by simp [logPhase]

set_option maxHeartbeats 1000000 in
theorem ray_normalized_term_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℂ) (θ Y : ℝ)
    (hY : 0 < Y) (P : ProjectedProfile) (r : Coord) (d : O) (I : Id) (hI : I ≠ 0) :
    (if residue (primaryGenerator I) = r then (projectTerm χ W 0 Y P d I / (Real.sqrt N[I] : ℂ)) *
      logPhase θ (-Real.log (N[I] / Y)) else 0) =
      (Real.sqrt Y : ℂ)⁻¹ * projectTerm χ (reciprocalSqrtWindow W) (-θ) Y (rayProject P r) d I := by
  let a := residue (primaryGenerator I)
  have hN := zero_lt_one.trans_le (norm_at_least_one I hI)
  have h := norm_denom_log_phase_eq W θ N[I] Y hN hY
  let C := (moebius I : ℂ) * star (χ I.absNorm) * star (idealRowHom (P.shift * d) I)
  change (if a = r then C * sourceDualRayWeight P.right P.phase a *
    normTwistedSource W 0 (N[I] / Y) / (Real.sqrt N[I] : ℂ) * logPhase θ (-Real.log (N[I] / Y)) else 0) =
    (Real.sqrt Y : ℂ)⁻¹ * (C * sourceDualRayWeight P.right (rayProject P r).phase a *
      normTwistedSource (reciprocalSqrtWindow W) (-θ) (N[I] / Y))
  by_cases H : a = r
  · simp only [H,ite_true,rayProject]
    have hP : sourceDualRayWeight P.right (fun s => if s = r then P.phase s else 0) r =
        sourceDualRayWeight P.right P.phase r := by simp [sourceDualRayWeight]
    rw [hP]
    have h' : normTwistedSource W 0 (N[I] / Y) = W (N[I] / Y) := by
      simp only [normTwistedSource, logPhase_at_zero, one_mul]
    rw [h']
    rw [show C * sourceDualRayWeight P.right P.phase r * W (N[I] / Y) / (Real.sqrt N[I] : ℂ) *
      logPhase θ (-Real.log (N[I] / Y)) = C * sourceDualRayWeight P.right P.phase r *
      ((W (N[I] / Y) / (Real.sqrt N[I] : ℂ)) * logPhase θ (-Real.log (N[I] / Y))) by ring, h]
    ring
  · simp only [H,ite_false,rayProject,sourceDualRayWeight,mul_zero,zero_mul]

set_option maxHeartbeats 1100000 in
/-- This turns the residue- and divisor-restricted log Fourier sum into the
actual projected column after source norm normalization. -/
theorem normalized_ray_restricted_column_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W : ℝ → ℂ) (θ b Y : ℝ) (hY : 0 < Y) (hBY : 1 ≤ b * Y) (hc : b * Y ≤ cap)
    (hW : Function.support W ⊆ Set.Iic b) (P : ProjectedProfile) (r : Coord) (d : O)
    (Q : Id) (hQ : Q ∈ outsideSquarefreeIdeals (primeSupport P.mask ∪ reflectionExcludedPrimes q) cap) :
    let S := primeSupport P.mask ∪ reflectionExcludedPrimes q
    let hQ0 : Q ≠ 0 := (Finset.mem_filter.mp hQ).2.ne_zero
    (∑ A ∈ (outsideColumns S cap b Y).filter (fun A => Q ∣ A),
      if residue (primaryGenerator A) = r then (projectTerm χ W 0 Y P d A / (Real.sqrt N[A] : ℂ)) *
        logPhase θ (-Real.log (N[A] / Y)) else 0) =
      (Real.sqrt Y : ℂ)⁻¹ * ((moebius Q : ℂ) * star (χ Q.absNorm) * star (idealRowHom (P.shift * d) Q)) *
        projectedColumn χ cap (reciprocalSqrtWindow W) (-θ) (Y / N[Q]) (removeCommon hQ0 (rayProject P r)) d := by
  let S := primeSupport P.mask ∪ reflectionExcludedPrimes q
  let C := (outsideColumns S cap b Y).filter (fun A => Q ∣ A)
  let hQ0 : Q ≠ 0 := (Finset.mem_filter.mp hQ).2.ne_zero
  let P' := rayProject P r
  have hh := projected_restricted_column_eq χ cap (reciprocalSqrtWindow W) (-θ) b Y hY hBY hc
    ((support_reciprocal_sqrt_window W).trans hW) P' d Q hQ
  change (∑ A ∈ C, projectTerm χ (reciprocalSqrtWindow W) (-θ) Y P' d A) =
    ((moebius Q : ℂ) * star (χ Q.absNorm) * star (idealRowHom (P.shift * d) Q)) *
      projectedColumn χ cap (reciprocalSqrtWindow W) (-θ) (Y / N[Q]) (removeCommon hQ0 P') d at hh
  calc
    _ = ∑ A ∈ C, (Real.sqrt Y : ℂ)⁻¹ * projectTerm χ (reciprocalSqrtWindow W) (-θ) Y P' d A := by
      apply Finset.sum_congr rfl
      intro A hA
      have hA0 : A ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2.ne_zero
      exact ray_normalized_term_eq χ W θ Y hY P r d A hA0
    _ = _ := by
      rw [← Finset.mul_sum, hh]
      ring

#print axioms normalized_ray_restricted_column_eq

end GoldbachProjectedRayNormColumns
