import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry63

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
def layer64 : Output := by
  change Candidate (compute layer63.1 3153189)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer63, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer65 : Output := by
  change Candidate (compute layer64.1 3253819)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer64, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer66 : Output := by
  change Candidate (compute layer65.1 3356029)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer65, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer67 : Output := by
  change Candidate (compute layer66.1 3459818)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer66, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer68 : Output := by
  change Candidate (compute layer67.1 3565188)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer67, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer69 : Output := by
  change Candidate (compute layer68.1 3672138)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer68, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer70 : Output := by
  change Candidate (compute layer69.1 3780668)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer69, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

end Shards
