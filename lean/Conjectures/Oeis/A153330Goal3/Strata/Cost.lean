import Conjectures.Oeis.A153330Goal3.Strata.GridCheck
import Conjectures.Oeis.A153330Goal3.Strata.Tip

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-! Discrete upper integral. Each width is scaled by 200 H. -/
namespace Strata.Grid
open Strata.Packed Strata.Term

def width (r j : Nat) :=
  min (3*H*(cents r + 100)) (200*level (j+1)) -
    min (3*H*(cents r + 100)) (200*level j)

def tree (v : Nat → Nat) : Nat → Nat → Nat
  | 0, start => v start
  | k+1, start => tree v k start + tree v k (start + 2^k)

def ordinate (r j : Nat) :=
  if width r j == 0 then 0
  else force (o r) fun s => width r j * read (tip s) (j+1)

def bandArea (r : Nat) :=
  if r < 81 ∧ r % 3 ≠ 0 then tree (ordinate r) 11 0 else 0

def area := tree bandArea 7 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem certificate : 10000*area ≤ 1793 * (3*81*200*H*fac) := by decide +kernel

end Strata.Grid

end A153330Goal3Proof
