import Mathlib.Init

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

def storeNat {m n : Nat} (_ : m = n) := m

/-- A candidate is plain data. The verifier is independent of its construction. -/
abbrev Candidate {α : Type} (_v : α) := α
def candidate {α : Type} {v : α} : Candidate v := v

def rows : Nat := 3798720
def wide : Nat := 128
def part : Nat := 104
def size := rows * wide
def many (m n : Nat) := (((1:Nat) <<< (wide * n)) - 1) / ((1 <<< wide) - 1) * m
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def high : Nat := by
  have h := Eq.refl (many (1 <<< 127) rows : Nat)
  conv at h => lhs; whnf
  exact storeNat h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def bias : Nat := by
  have h := Eq.refl (many 4096 rows : Nat)
  conv at h => lhs; whnf
  exact storeNat h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def mask : Nat := by
  have h := Eq.refl (many ((1 <<< part)-1) rows : Nat)
  conv at h => lhs; whnf
  exact storeNat h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def bottom : Nat := by
  have h := Eq.refl (many 8191 (rows / 8) : Nat)
  conv at h => lhs; whnf
  exact storeNat h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def adj : Nat := by
  have h := Eq.refl ((bias <<< part) - bias : Nat)
  conv at h => lhs; whnf
  exact storeNat h

def pow2 (k : Nat) : Nat := 1 <<< k

def series (f : Nat → Nat) (g : Nat → Int) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | d+1, i, n =>
    if n ≤ 1 then g i else
      let j := n/2
      let s := series f g d i j
      let t := series f g d (i+j) (n-j)
      let shift := wide * (f (i+j) - f i)
      if 0 ≤ t then s + (t.natAbs <<< shift : Nat) else s - (t.natAbs <<< shift : Nat)
def negT (k : Nat) : Int :=
  series (fun i => i*i) (fun i => if i=0 then -1 else if i % 2 = 0 then -2 else 2) 14 0 k

def pent (pos : Bool) (k : Nat) := k * (if pos then 3*k+1 else 3*k-1)
def halfE (pos : Bool) : Int :=
  series (fun i => pent pos i / 4)
    (fun i => if (pos && i == 0) || pent pos i % 4 != 0 then 0 else
      if i % 2 == 0 then 1 else -1) 14 0 2251

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def theta : Nat := by
  have h := Eq.refl ((negT 1950).natAbs : Nat)
  conv at h => lhs; whnf
  exact storeNat h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def carry0 : Nat := by
  have h := Eq.refl ((Int.ofNat bias + (halfE true + halfE false)).toNat : Nat)
  conv at h => lhs; whnf
  exact storeNat h

end Shards
