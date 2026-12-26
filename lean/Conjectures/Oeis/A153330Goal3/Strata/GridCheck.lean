import Conjectures.Oeis.A153330Goal3.Strata.Grid
import Conjectures.Oeis.A153330Goal3.Strata.Fast
import Conjectures.Oeis.A153330Goal3.Strata.Threshold

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-! The grid is scaled by H. Index N denotes an overflow into the large-level bound. -/
namespace Strata.Grid
open Strata.Packed Strata.Term

def height := H * 2^26
def level (i : Nat) := (H + i % H) * 2^(1 + i/H)
def read (x i : Nat) := (x >>> (W*i)) &&& ((1 <<< W)-1)

def numbers : Nat → Nat → Nat
  | 0, t => t
  | k+1, t => numbers k t + (numbers k (t+2^k) <<< (W*2^k))

def tags := (numbers 13 1) &&& allBits
def dest (i : Nat) := read (gather tags) i
def next (i : Nat) := dest i - 1
def U (i : Nat) := read upper i
def B (i : Nat) := read bound i

def below (i : Nat) :=
  if i < H then 0 else U (i-H)

def slack (i : Nat) := 2*U i - 128 - below i

def routing (i : Nat) :=
  1 ≤ dest i ∧ next i ≤ N ∧
    (next i = N ∨ 3*(level i + H) ≤ 2*level (next i))

def safeUpper (i : Nat) :=
  U i ≤ 32000 ∧
  (i < 24*H ∨ U i * U i * height ≤ 32000^2 * level (i-1)) ∧
  (2*level i < 7*H ∨
    (128 + below i ≤ 2*U i ∧
      (if next i = N then
         32000 ≤ slack i ∧ 32000^2*3*(level i + H) ≤ 2*height*slack i^2
       else U (next i) ≤ slack i)))

def supports (i : Nat) :=
  B i = 1024 ∨ caps.any (fun p => decide (p.2 = B i ∧ 16*level i ≤ p.1*H)) = true

instance (i : Nat) : Decidable (routing i) := by unfold routing; infer_instance
instance (i : Nat) : Decidable (safeUpper i) := by unfold safeUpper; infer_instance
instance (i : Nat) : Decidable (supports i) := by unfold supports; infer_instance

def audit (i : Nat) := decide (routing i ∧ safeUpper i ∧ supports i ∧
    (i = 0 ∨ level (i-1) < level i) ∧ level i < height ∧
    (i < H ∨ level i ≤ 2*level (i-H)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem all_safe : ∀ i : Fin 80, ∀ j : Fin 100, audit (i.val*100+j.val) = true := by
  decide +kernel

theorem param_ok : ∀ r : Fin 81, r.val % 3 ≠ 0 →
    0 < initial r ∧ initial r < N ∧
    100 * level (initial r - 1) ≤ H * cents r ∧ H * cents r < 100 * level (initial r) := by
  decide +kernel

theorem table_size : (bound >>> (W*N)) = 0 ∧ (upper >>> (W*N)) = 0 := by decide +kernel

end Strata.Grid

end A153330Goal3Proof
