import Conjectures.TriangleLogSaving.Pa05.OV.Rules

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good9 : root 9 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good10 : root 10 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good11 : root 11 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good12 : root 12 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
lemma good13 : root 13 := by decide +kernel

end XFour
