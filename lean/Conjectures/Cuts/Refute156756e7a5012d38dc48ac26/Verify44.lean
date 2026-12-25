import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry44

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer37OK : PLift (verify layer36.1 1033500 layer37 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer38OK : PLift (verify layer37.1 1091463 layer38 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer39OK : PLift (verify layer38.1 1151006 layer39 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer40OK : PLift (verify layer39.1 1212130 layer40 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer41OK : PLift (verify layer40.1 1274835 layer41 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer42OK : PLift (verify layer41.1 1339119 layer42 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer43OK : PLift (verify layer42.1 1404984 layer43 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer44OK : PLift (verify layer43.1 1472430 layer44 = true) := ⟨by decide +kernel⟩

end Shards
