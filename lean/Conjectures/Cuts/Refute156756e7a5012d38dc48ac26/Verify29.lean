import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry29

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer23OK : PLift (verify layer22.1 387982 layer23 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer24OK : PLift (verify layer23.1 423815 layer24 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer25OK : PLift (verify layer24.1 461229 layer25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer26OK : PLift (verify layer25.1 500225 layer26 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer27OK : PLift (verify layer26.1 540801 layer27 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer28OK : PLift (verify layer27.1 582957 layer28 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer29OK : PLift (verify layer28.1 626695 layer29 = true) := ⟨by decide +kernel⟩

end Shards
