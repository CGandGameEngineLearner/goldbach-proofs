import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry16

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
def layer17 : Output := by
  change Candidate (compute layer16.1 206187)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer16, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer18 : Output := by
  change Candidate (compute layer17.1 232533)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer17, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer19 : Output := by
  change Candidate (compute layer18.1 260460)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer18, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer20 : Output := by
  change Candidate (compute layer19.1 289969)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer19, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer21 : Output := by
  change Candidate (compute layer20.1 321059)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer20, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer22 : Output := by
  change Candidate (compute layer21.1 353730)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer21, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

end Shards
