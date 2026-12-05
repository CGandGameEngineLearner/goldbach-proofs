import GbAbsorbedActualRayUndampedL2
import GbUniformGaussEnergy

namespace GoldbachAbsorbedUniformGaussEnergy

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (norm_at_least_one primaryGenerator squarefreeGaussCoefficient)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachSexticBandKernel (gaussAmplitude)
open GoldbachDampedMovingL2Scale GoldbachAbsorbedActualRayUndampedL2 GoldbachActualDualGaussRaySaving
open GoldbachUniformGaussEnergy GoldbachFiniteWindowL2Uniform GoldbachSexticDirectDetector
open scoped Classical BigOperators ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

noncomputable def absorbedEnergyScale {b σ L : ℝ} (ε η : ℝ) (i : GaussEnergyIndex b σ L) : ℝ :=
  i.phaseBound ^ 2 * dampedSixthEnvelope σ ε i.residualCap b i.scale i.radius *
    N[i.mask] ^ (2 * η)

theorem absorbedEnergyScale_pos {b σ L : ℝ} (hb : 1 ≤ b) (hL : 1 ≤ L) (ε η : ℝ)
    (i : GaussEnergyIndex b σ L) : 0 < absorbedEnergyScale ε η i := by
  have hK : 0 ≤ i.residualCap := zero_le_one.trans i.residualCap_ge_one
  have hEnv : 0 < dampedSixthEnvelope σ ε i.residualCap b i.scale i.radius := by
    unfold dampedSixthEnvelope
    exact add_pos_of_pos_of_nonneg
      (div_pos (mul_pos (mul_pos i.scale_pos (Real.rpow_pos_of_pos i.scale_pos _))
        (Real.rpow_pos_of_pos i.scale_pos _)) i.radius_pos)
      (div_nonneg (mul_nonneg (directDetectorEnvelope_nonneg (ε := ε) hK
        (mul_nonneg (zero_le_one.trans hb) i.scale_pos.le)) (Real.rpow_nonneg
          (mul_nonneg (zero_le_one.trans hb) i.scale_pos.le) _)) (sq_nonneg _))
  unfold absorbedEnergyScale
  exact mul_pos (mul_pos (pow_pos i.phaseBound_pos _) hEnv)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (norm_at_least_one _ i.mask_ne_zero)) _)

set_option maxHeartbeats 1100000 in
/-- An actual dual Gauss column family, before the sixth-part shell sum. The
original coefficients satisfy the aggregate energy estimate uniformly in the
logarithmic Fourier parameter. -/
theorem actual_gauss_absorbed_energy_polynomial_height (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (σ ε η : ℝ) (hσ : 1 / 20 < σ) (hσ' : σ ≤ 1 / 4)
    (hε : 0 < ε) (hη : 0 < η) (hη' : η < 1 / 4) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W → ∃ C : ℝ, 0 < C ∧
      ∀ (θ : ℝ) (i : GaussEnergyIndex b σ L),
        (∑ c ∈ i.rows, ‖∑ I ∈ outsideSquarefreeIdeals (primeSupport i.mask ∪ reflectionExcludedPrimes q) i.cap,
          gaussColumnCoeff χ i c I * normTwistedSource W θ (N[I] / i.scale)‖ ^ 2) ≤
          C * (1 + ‖θ‖) ^ degree * absorbedEnergyScale ε η i := by
  obtain ⟨L, hL, hRay⟩ := actual_ray_absorbed_undamped_sixth_free_energy q χ a b ha hb σ ε η hσ hσ' hε hη hη'
  refine ⟨L, hL, ?_⟩
  apply uniform_finite_energy_polynomial_height a b ha GaussEnergyIndex.rows
    (fun i => outsideSquarefreeIdeals (primeSupport i.mask ∪ reflectionExcludedPrimes q) i.cap)
    (fun i I => N[I] / i.scale) (gaussColumnCoeff χ) (absorbedEnergyScale ε η) (absorbedEnergyScale_pos hb hL ε η)
  intro W hs hW
  obtain ⟨C, hC, hBound⟩ := hRay W hs hW
  refine ⟨4 * C, by positivity, ?_⟩
  intro i
  have h := hBound i.shift i.shift_ne_zero i.cap i.scale i.radius i.residualCap i.scale_pos
    i.scale_le_cap i.radius_pos i.residualCap_ge_one i.scale_budget i.rows i.rows_valid i.mask i.mask_ne_zero
    (sourceDualRayWeight i.right i.phase) (2 * i.phaseBound) (mul_nonneg (by norm_num) i.phaseBound_pos.le)
    (norm_sourceDualRayWeight i.right i.phase i.phaseBound i.phase_le)
  have he (c : O) : (∑ I ∈ outsideSquarefreeIdeals (primeSupport i.mask ∪ reflectionExcludedPrimes q) i.cap,
      gaussColumnCoeff χ i c I * W (N[I] / i.scale)) =
      ∑ I ∈ OAI.ConcretePrimeRowBridge.outsideIdealsUpTo (primeSupport i.mask ∪ reflectionExcludedPrimes q) i.cap,
        OAI.ShortDraftHeckeBridge.baseChangeWeight χ I * idealRowHom (i.shift * c) I * W (N[I] / i.scale) *
          sourceDualRayWeight i.right i.phase (residue (primaryGenerator I)) := by
    have hx := source_dual_gauss_window_eq q χ i.right i.phase (i.shift * c) i.mask i.cap i.scale W
    dsimp only at hx
    simp only [gaussColumnCoeff, mul_right_comm _ (i.phase _) (W _), hx]
    apply Finset.sum_congr rfl
    intro I _
    ac_rfl
  simp_rw [he]
  exact h.trans_eq (by unfold absorbedEnergyScale; ring)

#print axioms absorbedEnergyScale_pos
#print axioms actual_gauss_absorbed_energy_polynomial_height

end GoldbachAbsorbedUniformGaussEnergy

