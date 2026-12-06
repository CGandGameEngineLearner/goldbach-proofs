import GbProjectedDualColumnIdentity

namespace GoldbachProjectedCommonDivisor

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue residue_mul)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_mul primaryGenerator_spec)
open OAI.CanonicalQuadraticSieve (Supported supported_primaryGenerator_ne_zero)
open OAI.QuadraticGaussRay (fixedGValue)
open GoldbachConjugatedGaussEnergy GoldbachProjectedLargeDualBand GoldbachModFourSixthRaySelector
open GoldbachActualDualGaussRaySaving
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

noncomputable def removedCommonPhase (D : Id) (P : ProjectedProfile) (r : Coord) : ℂ :=
  sourceDualRayWeight P.right P.phase (EisensteinEPrimaryPhase.mul (residue (primaryGenerator D)) r) / fixedGValue r

theorem norm_removed_common_phase_le (D : Id) (hD : Supported D) (P : ProjectedProfile)
    (B : ℝ) (hP : ∀ r, odd r → ‖P.phase r‖ ≤ B) (r : Coord) (hr : odd r) :
    ‖removedCommonPhase D P r‖ ≤ 2 * B := by
  let d := primaryGenerator D
  have hspan : Ideal.span {d} = D := (primaryGenerator_spec D (supported_primaryGenerator_ne_zero D hD)).1
  have hod : odd (residue d) := supported_residue_odd _ (hspan.symm ▸ hD)
  rw [removedCommonPhase, norm_div, norm_fixedGValue_of_odd r hr, div_one]
  exact norm_sourceDualRayWeight P.right P.phase B hP _ (OAI.QuadraticAllOddCRT.odd_mul _ _ hod hr)

noncomputable def projectTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℂ) (θ Y : ℝ)
    (P : ProjectedProfile) (d : O) (I : Id) : ℂ :=
  (moebius I : ℂ) * star (χ I.absNorm) * star (idealRowHom (P.shift * d) I) *
    sourceDualRayWeight P.right P.phase (residue (primaryGenerator I)) * normTwistedSource W θ (N[I] / Y)

noncomputable def removeCommon {D : Id} (hD : D ≠ 0) (P : ProjectedProfile) : ProjectedProfile :=
  ⟨P.shift, P.shift_ne_zero, D * P.mask, mul_ne_zero hD P.mask_ne_zero, false, removedCommonPhase D P⟩

theorem projected_term_factor_common {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℂ) (θ Y : ℝ)
    (P : ProjectedProfile) (d : O) (D I : Id) (hD : D ≠ 0) (hI : Supported I) (hcop : IsCoprime D I) :
    projectTerm χ W θ Y P d (D * I) =
      ((moebius D : ℂ) * star (χ D.absNorm) * star (idealRowHom (P.shift * d) D)) *
        projectTerm χ W θ (Y / N[D]) (removeCommon hD P) d I := by
  let a := primaryGenerator I
  let r := residue a
  have hspan : Ideal.span {a} = I := (primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hI)).1
  have hr : odd r := supported_residue_odd _ (hspan.symm ▸ hI)
  have hg : fixedGValue r ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_fixedGValue_of_odd r hr]; norm_num)
  have hPhase : sourceDualRayWeight P.right P.phase (residue (primaryGenerator (D * I))) =
      sourceDualRayWeight (removeCommon hD P).right (removeCommon hD P).phase r := by
    rw [primaryGenerator_mul, residue_mul]
    change sourceDualRayWeight P.right P.phase (EisensteinEPrimaryPhase.mul (residue (primaryGenerator D)) r) =
      sourceDualRayWeight false (removedCommonPhase D P) r
    simp only [sourceDualRayWeight, Bool.false_eq_true, ite_false, mul_one]
    change _ = fixedGValue r * (sourceDualRayWeight P.right P.phase
      (EisensteinEPrimaryPhase.mul (residue (primaryGenerator D)) r) / fixedGValue r)
    rw [mul_comm (fixedGValue r), div_mul_cancel₀ _ hg]
    rfl
  have hScale : N[D * I] / Y = N[I] / (Y / N[D]) := by
    rw [map_mul, Nat.cast_mul, div_div_eq_mul_div, mul_comm (N[D]) (N[I])]
  unfold projectTerm
  rw [hPhase, hScale, hcop.isRelPrime.moebius_mul, Int.cast_mul,
    map_mul Ideal.absNorm, Nat.cast_mul, map_mul χ, (idealRowHom (P.shift * d)).map_mul]
  change _ = _ * ((moebius I : ℂ) * star (χ I.absNorm) * star (idealRowHom (P.shift * d) I) * _ * _)
  simp only [star_mul]
  ring

#print axioms norm_removed_common_phase_le
#print axioms projected_term_factor_common

end GoldbachProjectedCommonDivisor
