import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry70

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer64OK : PLift (verify layer63.1 3153189 layer64 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer65OK : PLift (verify layer64.1 3253819 layer65 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer66OK : PLift (verify layer65.1 3356029 layer66 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer67OK : PLift (verify layer66.1 3459818 layer67 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer68OK : PLift (verify layer67.1 3565188 layer68 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer69OK : PLift (verify layer68.1 3672138 layer69 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer70OK : PLift (verify layer69.1 3780668 layer70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 40000000 in
def lastOK : PLift (unpack layer70.1 = bias) := ⟨by decide +kernel⟩

end Shards
