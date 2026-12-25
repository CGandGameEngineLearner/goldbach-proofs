import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry53

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

set_option maxHeartbeats 50000000 in
def layer45OK : PLift (verify layer44.1 1541456 layer45 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer46OK : PLift (verify layer45.1 1612062 layer46 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer47OK : PLift (verify layer46.1 1684248 layer47 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer48OK : PLift (verify layer47.1 1758015 layer48 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer49OK : PLift (verify layer48.1 1833362 layer49 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer50OK : PLift (verify layer49.1 1910289 layer50 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer51OK : PLift (verify layer50.1 1988796 layer51 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer52OK : PLift (verify layer51.1 2068884 layer52 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 50000000 in
def layer53OK : PLift (verify layer52.1 2150552 layer53 = true) := ⟨by decide +kernel⟩

end Shards
