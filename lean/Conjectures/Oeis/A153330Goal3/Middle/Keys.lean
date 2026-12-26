import Conjectures.Oeis.A153330Goal3.Middle.Engine
import Conjectures.Oeis.A153330Goal3.Strata.Path

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Mid

def goodKey (r : ℕ) :=
  let c := scale r
  let b := source r
  let p := length r
  decide (c ≤ 2187) && decide (p ≤ 9) && c % 3 == 0 && b % 3 != 0 && c % 2^p == 0 &&
    decide (b*2187 ≤ r*c) && shortcutOrbit b p == r && shortcutOrbit (b+c) p == r+2187

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem keyCheck : ∀ r : Fin 2187, r.val % 3 ≠ 0 → goodKey r.val = true := by
  decide +kernel

end Strata.Mid

end A153330Goal3Proof
