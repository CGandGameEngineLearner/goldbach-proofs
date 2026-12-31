import Conjectures.TriangleLogSaving.Gj08.Entries
import Conjectures.TriangleLogSaving.Gj08.Unique
import Conjectures.TriangleLogSaving.Gj08.Radii

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
lemma short : unique (((entries vlist).filter fun x => decide (rad x < 6098602)).map fun x => x % 1048576) = true := by decide +kernel

end JG8
end
