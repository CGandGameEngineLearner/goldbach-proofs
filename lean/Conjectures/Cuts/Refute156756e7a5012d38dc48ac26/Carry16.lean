import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry10

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

-- Each tuple records the proposed carry and the two tables for this layer.
-- All three components are independently checked before the archive uses them.

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer11 : Output := by
  change Candidate (compute layer10.1 81332)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer10, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer12 : Output := by
  change Candidate (compute layer11.1 98186)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer11, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer13 : Output := by
  change Candidate (compute layer12.1 116622)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer12, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer14 : Output := by
  change Candidate (compute layer13.1 136640)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer13, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer15 : Output := by
  change Candidate (compute layer14.1 158241)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer14, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer16 : Output := by
  change Candidate (compute layer15.1 181423)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer15, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

end Shards
