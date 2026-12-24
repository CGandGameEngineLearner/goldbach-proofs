import Conjectures.ArxivProblems.BalancedDenseHalf.CoverBits

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH.Flag

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 7000 in
theorem pass0 : panel 0 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 7000 in
theorem pass1 : panel 1 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 7000 in
theorem pass2 : panel 2 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 7000 in
theorem pass3 : panel 3 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 7000 in
theorem pass4 : panel 4 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 7000 in
theorem pass5 : panel 5 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 7000 in
theorem pass6 : panel 6 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 7000 in
theorem pass7 : panel 7 = true := by decide +kernel

end BDH.Flag
