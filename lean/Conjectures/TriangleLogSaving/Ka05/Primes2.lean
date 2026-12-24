import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Primes1

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity52 : maskAt 52 := by unfold maskAt;decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity75 : maskAt 75 := by unfold maskAt;decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity78 : maskAt 78 := by unfold maskAt;decide +kernel

end RepairFamily
