import Conjectures.TriangleLogSaving.Pa05.OV.Rules

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good5 : root 5 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good6 : root 6 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good7 : root 7 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good8 : root 8 := by decide +kernel

end XFour
