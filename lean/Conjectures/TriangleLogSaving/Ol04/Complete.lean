import Conjectures.TriangleLogSaving.Ol04.Sufficient
import Conjectures.TriangleLogSaving.Ol04.Laws
import Conjectures.TriangleLogSaving.Ol04.Risk
import Conjectures.TriangleLogSaving.Ol04.Tally
import Conjectures.TriangleLogSaving.Ol04.Equations

namespace OL
theorem conclusion (cover : ∀ x ∈ D, ∃ w, Verify.checkRow x w = true) :
    choices.card = 810000 ∧ passing.card = 5208 ∧ count 5 = 1232 ∧ count 6 = 3976 :=
  tally choices_iff (fun f hf => ⟨necessary f hf,fun hs => Verify.sufficient f hs cover⟩) risk_iff
end OL
