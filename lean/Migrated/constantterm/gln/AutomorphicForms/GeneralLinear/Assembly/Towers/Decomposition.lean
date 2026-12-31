-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.Statement.Towers

open Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements

theorem herm_diag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : Aᴴ = A) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = U * diagonal l * Uᴴ := by
  have h' : A.IsHermitian := h
  refine ⟨h'.eigenvectorUnitary, RCLike.ofReal ∘ h'.eigenvalues, h'.eigenvectorUnitary.2.1, h'.eigenvectorUnitary.2.2, ?_⟩
  simpa [star_eq_conjTranspose] using h'.spectral_theorem

end GeneralLinearForms.LanglandsGroupStatements
