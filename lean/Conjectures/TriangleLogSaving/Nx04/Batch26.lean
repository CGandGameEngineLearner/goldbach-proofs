import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass26 : root 26 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass27 : root 27 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass28 : ∀ t : Fin 25, root (28+t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass53 : ∀ t : Fin 122, root (53+t.val) := by decide +kernel

end XFour
