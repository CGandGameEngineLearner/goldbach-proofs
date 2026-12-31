-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Statement.AlgebraicCuspForms

noncomputable section
namespace FiniteCoverTheory.Statement
open NumberField IsDedekindDomain
open RankTwoForms.Statement (Eigenform)

variable {F : Type} [Field F] [NumberField F]

def IsIrreducible {G : Type} {d : ℕ} (r : G → GL (Fin d) ℂ) : Prop :=
  ∀ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ x ∈ V, (r g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤

end FiniteCoverTheory.Statement
