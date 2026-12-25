import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaStatement
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BfaMain
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.PrMain

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Closing the bounded universal quantifier hypothesis, and the unconditional
statement that computable functions have Diophantine graphs.
-/

namespace DprmCore

theorem boundedForallDioph : BoundedForallDioph :=
  fun hS _ hf => dioph_forall_lt hS hf

/-- **Computable functions are Diophantine** (unconditional). -/
theorem dioph_of_partrec' {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Dioph {v : Fin 2 → ℕ | v 1 ∈ f (v 0)} :=
  dioph_of_partrec boundedForallDioph hf

end DprmCore
