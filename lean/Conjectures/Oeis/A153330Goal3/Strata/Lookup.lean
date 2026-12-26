import Conjectures.Oeis.A153330Goal3.Strata.Fast

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Term
def tabTest (u : Nat) : Bool :=
  if u == 0 then fast 0 0 == lookup 0 0
  else (fast u 1 == lookup u 1) && (fast u 2 == lookup u 2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3600000 in
theorem verified : ∀ i : Fin 11, tabTest i.val = true := by decide +kernel
end Strata.Term

end A153330Goal3Proof
