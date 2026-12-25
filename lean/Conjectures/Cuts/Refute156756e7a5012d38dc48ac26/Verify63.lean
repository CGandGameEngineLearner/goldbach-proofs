import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry63

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer54OK : PLift (verify layer53.1 2233800 layer54 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer55OK : PLift (verify layer54.1 2318628 layer55 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer56OK : PLift (verify layer55.1 2405037 layer56 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer57OK : PLift (verify layer56.1 2493025 layer57 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer58OK : PLift (verify layer57.1 2582594 layer58 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer59OK : PLift (verify layer58.1 2673743 layer59 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer60OK : PLift (verify layer59.1 2766472 layer60 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer61OK : PLift (verify layer60.1 2860781 layer61 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer62OK : PLift (verify layer61.1 2956671 layer62 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer63OK : PLift (verify layer62.1 3054140 layer63 = true) := ⟨by decide +kernel⟩

end Shards
