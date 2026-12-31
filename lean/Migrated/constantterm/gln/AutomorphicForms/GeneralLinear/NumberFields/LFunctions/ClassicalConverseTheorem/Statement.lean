-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms

def St_dir (B : DeltaBase) : Prop := ∀ (M : ℕ) (ψ : DirichletCharacter ℂ M), 1 < M → ψ.IsPrimitive → ∃ φ ε, Automorphic.IsChar 1 φ ∧ B.Still φ ∧
  B.Data φ (fun l => if l ∣ M then 0 else {ψ l}) {(1 - ψ (-1)) / 2} (M.factorization ·) ε
end GeneralLinearForms.ClassicalNewforms
