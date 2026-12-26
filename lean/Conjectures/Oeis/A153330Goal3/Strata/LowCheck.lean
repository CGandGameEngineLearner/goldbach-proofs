
-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-!
A binary tree of shortcut iterations. The packed result records
the final input and the two step counts, each field for a count
having room for any path used in this computation.
-/
namespace Strata.Floor
def radix := 512
def step (a : Nat) :=
  if a == 1 then radix * radix
  else if a % 2 == 0 then a / 2 * (radix * radix) + radix
  else (3*a+1) / 2 * (radix * radix) + radix + 1

def jump : Nat → Nat → Nat
  | 0, a => step a
  | k+1, a =>
    let y := jump k a
    (match y / (radix * radix) with
    | 0 => jump k 0
    | w+1 => jump k (w+1)) + y % (radix * radix)

def check (a : Nat) :=
  let y := jump 8 a
  (y / (radix * radix) == 1) &&
    Nat.ble (2 ^ (y / radix % radix) * (3^32*993)) (2^61 * (3^(y % radix) * a))

def region : Nat → Nat → Bool
  | 0, a => check a
  | l+1, a => region l a && region l (a + 2^l)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem batch0 : region 13 1 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem batch1 : region 13 8193 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem batch2 : region 13 16385 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem batch3 : region 13 24577 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem batch4 : region 13 32769 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem batch5 : region 13 40961 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem batch6 : region 13 49153 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem batch7 : region 13 57345 = true := by decide +kernel

end Strata.Floor

end A153330Goal3Proof
