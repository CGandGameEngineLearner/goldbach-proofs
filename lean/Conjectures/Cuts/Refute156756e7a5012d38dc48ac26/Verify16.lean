import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry16

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer11OK : PLift (verify layer10.1 81332 layer11 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer12OK : PLift (verify layer11.1 98186 layer12 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer13OK : PLift (verify layer12.1 116622 layer13 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer14OK : PLift (verify layer13.1 136640 layer14 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer15OK : PLift (verify layer14.1 158241 layer15 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer16OK : PLift (verify layer15.1 181423 layer16 = true) := ⟨by decide +kernel⟩

end Shards
