import OAI.NumberTheory.DirichletL.RowCompletion.ZeroFreeRegion

namespace GoldbachActualSixthMoebiusSaving

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CompletedGauss (completedRamifiedStep completedRamifiedStep_gt_one)
open OAI.CubicEisenstein (fixedCuspLevelBound)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open OAI.SixthPowerAverage (totientDensity outside_totient_moebius_bound)
open scoped ContDiff

/-- The fixed-label reflected shell identities give an actual smoothed
Möbius estimate for the outside ideal sum at every cutoff containing the window. -/
theorem actual_outside_totient_moebius_bound (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (W : ℝ → ℂ) (a b ε : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → b * Z ≤ D →
      ‖∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / Z) * totientDensity I‖ ≤
        C * Z ^ ((23 : ℝ) / 24 + ε) := by
  let S := reflectionExcludedPrimes q
  let level := fixedCuspLevelBound (reflectionConductor q)
  obtain ⟨rays, scale, hshell⟩ := exists_actual_fixedShellModels q χ
  have hTheta := hasCanonicalThetaModels_of_fixed_shell_models S (initialBase χ)
    rays scale 1 completedRamifiedStep level hshell
  exact outside_totient_moebius_bound χ S (reflectionExcludedPrimes_bad q)
    (reflectionExcludedPrimes_prime q) 1 completedRamifiedStep level (by norm_num)
    completedRamifiedStep_gt_one (reflectionLevelBound_ge_one q (NeZero.ne q))
    hTheta W a b ha hs hW ε hε

#print axioms actual_outside_totient_moebius_bound

end GoldbachActualSixthMoebiusSaving
