import Conjectures.Oeis.A153330Goal3.Strata.Pack

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Drift
open Strata.Packed

def risk : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, s =>
    (if 70 < s then 2^(k+1) else 0) + risk k s + force (s+1) (fun j => risk k j)

set_option maxRecDepth 4096 in
theorem rare : 10000 * risk 94 5 ≤ 2^94 := by decide +kernel
end Strata.Drift

end A153330Goal3Proof
