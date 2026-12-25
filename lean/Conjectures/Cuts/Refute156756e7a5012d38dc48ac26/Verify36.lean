import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry36

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer30OK : PLift (verify layer29.1 672014 layer30 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer31OK : PLift (verify layer30.1 718913 layer31 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer32OK : PLift (verify layer31.1 767392 layer32 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer33OK : PLift (verify layer32.1 817453 layer33 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer34OK : PLift (verify layer33.1 869094 layer34 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer35OK : PLift (verify layer34.1 922315 layer35 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer36OK : PLift (verify layer35.1 977117 layer36 = true) := ⟨by decide +kernel⟩

end Shards
