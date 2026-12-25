import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry29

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
def layer30 : Output := by
  change Candidate (compute layer29.1 672014)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer29, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer31 : Output := by
  change Candidate (compute layer30.1 718913)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer30, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer32 : Output := by
  change Candidate (compute layer31.1 767392)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer31, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer33 : Output := by
  change Candidate (compute layer32.1 817453)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer32, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer34 : Output := by
  change Candidate (compute layer33.1 869094)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer33, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer35 : Output := by
  change Candidate (compute layer34.1 922315)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer34, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer36 : Output := by
  change Candidate (compute layer35.1 977117)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer35, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

end Shards
