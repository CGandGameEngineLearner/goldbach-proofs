import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Carry44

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
def layer45 : Output := by
  change Candidate (compute layer44.1 1541456)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer44, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer46 : Output := by
  change Candidate (compute layer45.1 1612062)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer45, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer47 : Output := by
  change Candidate (compute layer46.1 1684248)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer46, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer48 : Output := by
  change Candidate (compute layer47.1 1758015)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer47, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer49 : Output := by
  change Candidate (compute layer48.1 1833362)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer48, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer50 : Output := by
  change Candidate (compute layer49.1 1910289)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer49, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer51 : Output := by
  change Candidate (compute layer50.1 1988796)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer50, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer52 : Output := by
  change Candidate (compute layer51.1 2068884)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer51, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
def layer53 : Output := by
  change Candidate (compute layer52.1 2150552)
  dsimp only [compute, pack, full, unpack, unpackRaw, x, rawValue, pow2,
    layer52, tiny, size, rows, wide, part, theta, mask, high, bottom, bias, adj, inv,
    p1, p2, mark1, mark2, project, foldWords, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd, Nat.reduceOr]
  exact candidate

end Shards
