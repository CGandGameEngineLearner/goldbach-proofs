import GbProjectedLargeDualBand
import GbActualFarGramShift

namespace GoldbachProjectedDualColumnIdentity

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue lift residue_lift congr_mod_four_of_residue_eq)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.CanonicalQuadraticSieve (Supported supported_primaryGenerator_ne_zero)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.QuadraticGaussRay (fixedGValue)
open OAI.CanonicalCoefficientClass (initialBase IsBaseRayTwist)
open OAI.SecondPassArithmetic (rayMonoid rayMonoid_apply)
open GoldbachSexticBandKernel (gaussAmplitude)
open GoldbachActualFarGramShift GoldbachActualDualGaussRaySaving GoldbachModFourSixthRaySelector
open GoldbachProjectedLargeDualBand GoldbachSexticDirectDetector
open scoped Classical BigOperators ComplexConjugate

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

theorem base_ray_factor (q : ℕ) (χ : DirichletCharacter ℂ q) (Ψ : O →* ℂ)
    (hΨ : IsBaseRayTwist (initialBase χ) Ψ) :
    ∃ R : Coord → ℂ, (∀ r, ‖R r‖ ≤ 1) ∧ ∀ a : O,
      Ψ a = star (χ (Ideal.absNorm J[a])) * R (residue a) := by
  rcases hΨ with rfl | ⟨ρ, rfl⟩
  · refine ⟨fun _ => 1, fun _ => norm_one.le, ?_⟩
    intro a
    change star (χ (Ideal.absNorm J[a])) = _
    rw [mul_one]
  · refine ⟨fun r => rayMonoid ρ (lift r), ?_, ?_⟩
    · intro r
      change ‖rayMonoid ρ (lift r)‖ ≤ 1
      rw [rayMonoid_apply]
      exact OAI.FiniteRayExpansion.norm_char_le_one ρ _
    · intro a
      have hEq := OAI.RayFourExpansion.rayCharacter_eq_of_mod_four ρ a (lift (residue a))
        (congr_mod_four_of_residue_eq (residue_lift (residue a)).symm)
      simp only [MonoidHom.mul_apply, rayMonoid_apply, hEq]
      change _ * star (χ (Ideal.absNorm J[a])) = _
      exact mul_comm _ _

set_option maxHeartbeats 1000000 in
/-- The original Poisson column on the selected squarefree ideals equals the
analytic projected profile, with the common source coefficient factored out.
The projections remove the common source primes and the sixth-part primes. -/
theorem projected_column_eq_actual {q : ℕ} (χ : DirichletCharacter ℂ q) (Ψ : O →* ℂ)
    (R H : Coord → ℂ) (hΨ : ∀ a : O, Ψ a = star (χ (Ideal.absNorm J[a])) * R (residue a))
    (D : ℕ) (m f : O) (W : ℝ → ℂ) (θ X : ℝ) (G : Id) (hG : Supported G) (hGsq : Squarefree G)
    (e z : O) (hsplit : primaryGenerator G = e * z) (hShift : f ^ 2 * e * z ^ 2 ≠ 0)
    (u d : O) (M : Id) (hM : M ≠ 0) (right : Bool)
    (hI : ∀ I ∈ outsideSquarefreeIdeals (primeSupport M ∪ reflectionExcludedPrimes q) D,
      Supported I ∧ Squarefree I ∧ Squarefree (G * I) ∧ IsCoprime G I ∧ IsCoprime I J[u] ∧
        IsCoprime (m * excludedGenerator (reflectionExcludedPrimes q)) (primaryGenerator I)) :
    (∑ I ∈ outsideSquarefreeIdeals (primeSupport M ∪ reflectionExcludedPrimes q) D,
      outsideCoefficient (reflectionExcludedPrimes q) Ψ m f (normTwistedSource W θ) X (G * I) *
        gaussAmplitude right I * idealRowHom e I * star (idealRowHom (d * u ^ 6) I) *
        H (residue (primaryGenerator I))) =
      commonSourceFactor (reflectionExcludedPrimes q) Ψ m f G *
        projectedColumn χ D W θ (X / N[G]) ⟨f ^ 2 * e * z ^ 2, hShift, M, hM, right, fun r => R r * H r⟩ d := by
  unfold projectedColumn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hmem
  obtain ⟨hSup, hSq, hProd, hCop, hU, hM'⟩ := hI I hmem
  let S := reflectionExcludedPrimes q
  let a := primaryGenerator I
  let t := f ^ 2 * e * z ^ 2
  have hSpan : Ideal.span {a} = I := (primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hSup)).1
  have hParity := actual_norm_label a (primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hSup)).2
    (hSpan.symm ▸ hSup)
  rw [hSpan] at hParity
  have hΨ' : Ψ a = star (χ I.absNorm) * R (residue a) := by rw [hΨ, hSpan]
  have hU' : idealRowHom (t * (d * u ^ 6)) I = idealRowHom (t * d) I := by
    rw [← mul_assoc, idealRowHom_argument_mul, idealRowHom_sixth_mask _ _ hSup, ite_eq_left hU, mul_one]
  have hMask : coprimalityMask (m * excludedGenerator S) a = 1 := by
    change (if IsCoprime (m * excludedGenerator S) a then (1 : ℂ) else 0) = 1
    rw [ite_eq_left hM']
  have hTerm := outside_column_dual_phase S Ψ m f (normTwistedSource W θ) X G I hG hSup hGsq hSq hProd hCop
    e z (d * u ^ 6) hsplit right
  change (_ * _ * _ * _ * _) = _
  rw [hTerm]
  change _ * ((_ : ℂ) * _ * _ * Ψ a * coprimalityMask (m * excludedGenerator S) a *
    star (idealRowHom (t * (d * u ^ 6)) I) * normTwistedSource W θ (N[I] / (X / N[G]))) * H (residue a) = _
  rw [hΨ', hMask, hU', hParity, mul_one]
  dsimp only [sourceDualRayWeight]
  ring

#print axioms base_ray_factor
#print axioms projected_column_eq_actual

end GoldbachProjectedDualColumnIdentity
