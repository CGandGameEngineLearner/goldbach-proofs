import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.ComapEqValuation

open scoped NNReal
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def matrixDep_7 {A : Type} [CommRing A] (y : ι → A) : (matrixInProof_2 dep → A) →+ (matrixInProof_2 dep → A) where
  toFun := finrankIdentity dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [finrankIdentity]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [finrankIdentity, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surjectiveDep {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (matrixDep_7 (dep := dep) y) := fun v =>
  ⟨finrankIdentity dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matrixDep_7, finrankIdentity]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem nStrictBound_2 (hd : ∀ l, dep l ≤ n) (β : FamElimInrDepNilData dep) : FamElimInrDepNilData.matrixDep β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end Arithmetic.G
