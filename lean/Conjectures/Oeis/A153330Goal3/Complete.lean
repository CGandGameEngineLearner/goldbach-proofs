import Conjectures.Oeis.A153330Goal3.Strata.Assemble
import Conjectures.Oeis.A153330Goal3.Middle.AllSifts

-- SPDX-License-Identifier: Apache-2.0
/-!
The adjacent first hitting time classifications share one bound.
The first step of the proof controls the reciprocal of each odd input
until the trajectory enters [1,65536]. The upper interval uses a bound
over short arithmetic progressions, a weighted grid, and summation by parts.
On the middle interval a binary tree of parities proves that the path
meets the path of a smaller initial value. All tabulated inequalities
are checked with integer arithmetic. The final segment is treated directly.
-/
namespace A153330Goal3Proof

theorem established : Strata.Wide := Strata.obtain_wide Strata.Mid.checked

end A153330Goal3Proof
