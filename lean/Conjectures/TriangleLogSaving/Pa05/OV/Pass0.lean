import Conjectures.TriangleLogSaving.Pa05.OV.Rules

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good0 : root 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good1 : root 1 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good2 : root 2 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good3 : root 3 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good4 : root 4 := by decide +kernel

end XFour
