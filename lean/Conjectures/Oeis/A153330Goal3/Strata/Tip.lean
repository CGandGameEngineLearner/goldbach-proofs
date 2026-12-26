import Conjectures.Oeis.A153330Goal3.Strata.Bridge
import Conjectures.Oeis.A153330Goal3.Strata.Tips0
import Conjectures.Oeis.A153330Goal3.Strata.Tips1
import Conjectures.Oeis.A153330Goal3.Strata.Tips2

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Grid
/-! A second exact check records the 2049 lanes used for integration. -/
open Strata.Packed

def tip : Nat → Nat
  | 2 => tip2
  | 8 => tip8
  | 11 => tip11
  | 17 => tip17
  | 20 => tip20
  | 26 => tip26
  | 29 => tip29
  | 35 => tip35
  | 38 => tip38
  | 44 => tip44
  | 47 => tip47
  | 53 => tip53
  | 56 => tip56
  | 62 => tip62
  | 65 => tip65
  | 71 => tip71
  | 74 => tip74
  | 80 => tip80
  | _ => 0

def later : Nat → Nat → Nat
  | 0, r => bridge r
  | i+1, r =>
    let f := terminal r * coef (104-(52+i))
    (half (both (later i) (615*fac) r) + f) &&& valid r

def clipped (x : Nat) := x % (2^(W * 2049))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 110000000 in
theorem tip_ok : ∀ r : Fin 81, r.val % 3 ≠ 0 →
    force (o r.val) tip = force (o r.val) (fun s => clipped (later 52 s)) :=
  by decide +kernel

end Strata.Grid

end A153330Goal3Proof
