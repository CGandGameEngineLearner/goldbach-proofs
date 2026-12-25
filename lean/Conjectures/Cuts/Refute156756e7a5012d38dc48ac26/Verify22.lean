import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry22

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer17OK : PLift (verify layer16.1 206187 layer17 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer18OK : PLift (verify layer17.1 232533 layer18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer19OK : PLift (verify layer18.1 260460 layer19 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer20OK : PLift (verify layer19.1 289969 layer20 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer21OK : PLift (verify layer20.1 321059 layer21 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer22OK : PLift (verify layer21.1 353730 layer22 = true) := ⟨by decide +kernel⟩

end Shards
