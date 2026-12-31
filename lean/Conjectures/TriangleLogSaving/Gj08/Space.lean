import Conjectures.TriangleLogSaving.Gj08.Entries
import Conjectures.TriangleLogSaving.Gj08.Unique
import Conjectures.TriangleLogSaving.Gj08.Radii

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
lemma spaced : [15708537,14670873,15760333,14571951].all (fun x => (entries vlist).all fun y => decide (rad y < rad x - 18 ∨ rad x ≤ rad y)) = true := by decide +kernel

end JG8
end
