import Conjectures.TriangleLogSaving.Gj08.Entries
import Conjectures.TriangleLogSaving.Gj08.Unique
import Conjectures.TriangleLogSaving.Gj08.Radii

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
lemma interior : (entries vlist).all (fun x => decide (8001000 ≤ x ∧ x < 15999900)) = true := by decide +kernel

end JG8
end
