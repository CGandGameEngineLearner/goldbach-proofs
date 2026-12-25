import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Digits

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

/-- A refinement of the packed inverse. The coefficient check below
    certifies the result without assuming correctness of the iteration. -/
def liftInverse (w r u : Nat) : Nat :=
    let m := many ((1 <<< r)-1) rows
    let e := ((1 + theta*u + high) &&& m) >>> w
    (u + ((e*u &&& many ((1 <<< (r-w))-1) rows) <<< w)) &&& m

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def approx1 : Nat := by
  change Candidate (liftInverse 1 2 1)
  dsimp only [liftInverse, many, wide, rows, theta, high, storeNat, id, candidate,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd]
  exact candidate
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def approx2 : Nat := by
  change Candidate (liftInverse 2 4 approx1)
  dsimp only [liftInverse, many, wide, rows, theta, high, storeNat, id, candidate, approx1,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd]
  exact candidate
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def approx3 : Nat := by
  change Candidate (liftInverse 4 8 approx2)
  dsimp only [liftInverse, many, wide, rows, theta, high, storeNat, id, candidate, approx2,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd]
  exact candidate
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def approx4 : Nat := by
  change Candidate (liftInverse 8 16 approx3)
  dsimp only [liftInverse, many, wide, rows, theta, high, storeNat, id, candidate, approx3,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd]
  exact candidate
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def approx5 : Nat := by
  change Candidate (liftInverse 16 32 approx4)
  dsimp only [liftInverse, many, wide, rows, theta, high, storeNat, id, candidate, approx4,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd]
  exact candidate
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def approx6 : Nat := by
  change Candidate (liftInverse 32 64 approx5)
  dsimp only [liftInverse, many, wide, rows, theta, high, storeNat, id, candidate, approx5,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd]
  exact candidate
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def inv : Nat := by
  change Candidate (liftInverse 64 104 approx6)
  dsimp only [liftInverse, many, wide, rows, theta, high, storeNat, id, candidate, approx6,
    Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAnd]
  exact candidate
def unpackRaw (v : Nat) : Nat :=
  let piece := fun i => (v >>> (16*i)) &&& bottom
  let m := size / 8
  let a := fun i => piece i + (piece (i+1) <<< m)
  let b := fun i => a i + (a (i+2) <<< (2*m))
  b 0 + (b 4 <<< (4*m))

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def tiny : Nat := by
  have h := Eq.refl (many 8191 rows : Nat)
  conv at h => lhs; whnf
  exact storeNat h

def unpack (v : Nat) : Nat := unpackRaw v &&& tiny

def pack (v : Nat) : Nat :=
  let m := size / 8
  let piece := fun i => ((v >>> (m*i)) &&& bottom) <<< (16*i)
  piece 0 + piece 1 + piece 2 + piece 3 + piece 4 + piece 5 + piece 6 + piece 7

def rawValue (c skip : Nat) : Nat :=
  let a := ((c + pow2 size - bias) >>> (wide*skip))
  let u := inv &&& (pow2 (size - wide*skip) - 1)
  (a*u + (high >>> (wide*skip))) &&& (mask >>> (wide*skip))

def x (c skip : Nat) : Nat := rawValue c skip <<< (wide*skip)

def full (c v skip : Nat) : Nat :=
  let f := theta &&& (pow2 (size - wide*skip) - 1)
  c + adj + (((v >>> (wide*skip)) * f) <<< (wide*skip))

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def a0 : Nat := by
  have h := Eq.refl (pack carry0 : Nat)
  conv at h => lhs; whnf
  exact storeNat h

end Shards
