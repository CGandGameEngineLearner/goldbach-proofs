import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry2

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer1OK : PLift (verify a0 0 layer1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer2OK : PLift (verify layer1.1 959 layer2 = true) := ⟨by decide +kernel⟩

end Shards
