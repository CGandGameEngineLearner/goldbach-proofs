import Conjectures.TriangleLogSaving.Nx04.Inv

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Kc05 by xc01, public goldbach-proofs commit
   f805fa5b3904ae6cbc1afb6685f223afa165c457.
   Modified for Nx04 with 175 rows and four null vectors. -/
namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma totalOK : ∀ j ∈ I, (∑ i ∈ I, adj j i) = totals.getD j 0 := by decide +kernel

end XFour
