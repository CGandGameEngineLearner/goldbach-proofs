import Conjectures.TriangleLogSaving.Gj08.PrimeA
import Conjectures.TriangleLogSaving.Gj08.PrimeB
import Conjectures.TriangleLogSaving.Gj08.Entries
import Conjectures.TriangleLogSaving.Gj08.Folds

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
lemma echeck : table elist = eb fullA fullB bmU := by decide +kernel

lemma completeE : bitsOf (table elist) E := by
  rw [echeck]
  exact eb_ok exactA exactB specU

end JG8
end
