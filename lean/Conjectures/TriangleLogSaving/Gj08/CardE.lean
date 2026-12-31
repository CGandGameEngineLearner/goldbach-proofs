import Conjectures.TriangleLogSaving.Gj08.Entries
import Conjectures.TriangleLogSaving.Gj08.Unique

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
lemma countE : unique (entries elist) = true ∧ (entries elist).length = 1989 := by decide +kernel

end JG8
end
