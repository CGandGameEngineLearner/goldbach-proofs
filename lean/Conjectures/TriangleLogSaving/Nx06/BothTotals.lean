import Conjectures.TriangleLogSaving.Nx06.BothInv

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Kc05 by xc01, public goldbach-proofs commit
   f805fa5b3904ae6cbc1afb6685f223afa165c457.
   Modified for Nx07 with 177 rows and six primitive kernel vectors. -/
namespace XCut
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma totalOK : ∀ j ∈ I, (∑ i ∈ I, adj j i) = totals.getD j 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma vecOK : ∀ i ∈ I, vec i = (adj 171 i, adj 172 i, adj 173 i, adj 174 i, adj 175 i, adj 176 i) := by decide +kernel

end XCut
