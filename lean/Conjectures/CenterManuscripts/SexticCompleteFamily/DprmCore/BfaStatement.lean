import Mathlib.NumberTheory.Dioph

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Statement of bounded universal quantifier elimination for Diophantine sets.
The proof lives in the Bfa files; this file only fixes the proposition so
that other parts of the development can assume it.
-/

namespace DprmCore

/-- Diophantine sets are closed under bounded universal quantification, with
the bound given by a Diophantine function of the remaining variables. -/
def BoundedForallDioph : Prop :=
  ∀ {α : Type} {S : Set (Option α → ℕ)}, Dioph S →
    ∀ {f : (α → ℕ) → ℕ}, Dioph.DiophFn f →
      Dioph {v : α → ℕ | ∀ i < f v, Option.elim' i v ∈ S}

end DprmCore
