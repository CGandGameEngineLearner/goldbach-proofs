import Conjectures.TriangleLogSaving.Gj08.Entries
import Conjectures.TriangleLogSaving.Gj08.Unique

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
lemma countV : unique (entries vlist) = true ∧ (entries vlist).length = 4094 := by decide +kernel

end JG8
end
