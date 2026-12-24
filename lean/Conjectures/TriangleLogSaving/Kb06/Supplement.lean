import Conjectures.TriangleLogSaving.Kb06.Determinant

/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's JR06 (goldbach-proofs, 8be4850a7), in turn
based on JE02 and carl-joseph-lee's JE01. In each case the
selected supplementary row constrains the set of possible children. -/

namespace KB06
open Finset
set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes1 : passes 1 := by decide +kernel

set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes2 : passes 2 := by decide +kernel

set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes3 : passes 3 := by decide +kernel

set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes4 : passes 4 := by decide +kernel

set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes5 : passes 5 := by decide +kernel

set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes6 : passes 6 := by decide +kernel

set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes7 : passes 7 := by decide +kernel

set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes8 : passes 8 := by decide +kernel

set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes9 : passes 9 := by decide +kernel

-- Both nested rows are active and give equal signed differences.
set_option maxHeartbeats 230000000 in
set_option maxRecDepth 16384 in
lemma passes10 : passes 10 := by decide +kernel

end KB06
