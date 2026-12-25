import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry5

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer3OK : PLift (verify layer2.1 3534 layer3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer4OK : PLift (verify layer3.1 7705 layer4 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer5OK : PLift (verify layer4.1 13466 layer5 = true) := ⟨by decide +kernel⟩

end Shards
