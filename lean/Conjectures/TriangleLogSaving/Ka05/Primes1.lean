import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Primes0

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity31 : maskAt 31 := by unfold maskAt;decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity33 : maskAt 33 := by unfold maskAt;decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
lemma parity35 : maskAt 35 := by unfold maskAt;decide +kernel

end RepairFamily
