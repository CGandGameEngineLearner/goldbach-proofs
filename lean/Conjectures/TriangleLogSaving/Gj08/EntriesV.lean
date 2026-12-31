import Conjectures.TriangleLogSaving.Gj08.EntriesE

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
lemma vcheck : table vlist = vb (table elist) fullB := by decide +kernel

lemma completeV : bitsOf (table vlist) V := by
  rw [vcheck]
  exact vb_ok completeE exactB

end JG8
end
