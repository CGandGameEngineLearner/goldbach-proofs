import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry10

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer6OK : PLift (verify layer5.1 20815 layer6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer7OK : PLift (verify layer6.1 29750 layer7 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer8OK : PLift (verify layer7.1 40270 layer8 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer9OK : PLift (verify layer8.1 52374 layer9 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer10OK : PLift (verify layer9.1 66062 layer10 = true) := ⟨by decide +kernel⟩

end Shards
