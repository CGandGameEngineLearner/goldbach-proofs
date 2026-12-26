import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Ledger
import Conjectures.TriangleLogSaving.Oi02.Sets

namespace Orchard.Tab
open Finset
def pack (p : ℕ → Bool) (l : List ℕ) : ℕ :=
  l.foldr (fun a b => Nat.bit (p a) b) 0

def old := ((List.range 175).filter fun i => i ∉ lost).map rowCode
def code (i : ℕ) := if i ∈ lost then 0 else rowCode i
def sheet := (List.range 175).map code ++ exceptional
def bit (x n : ℕ) : Bool := n.testBit x
def agree (x : ℕ) := col2 x == pack (bit x) sheet

def valid (n : ℕ) := ∀ x < n, agree x = true
def chunk (n : ℕ) := (List.range 9).all fun x => agree (n+x)
theorem advance {n : ℕ} (hp : valid n) (h : chunk n = true) : valid (n+9) := by
  intro x hx
  by_cases h' : x < n
  · exact hp _ h'
  have hv := List.all_eq_true.mp h (x-n) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le (by omega : n ≤ x)] at hv

theorem start : valid 0 := fun _ h => (Nat.not_lt_zero _ h).elim
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal9 : valid 9 := advance start (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal18 : valid 18 := advance seal9 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal27 : valid 27 := advance seal18 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal36 : valid 36 := advance seal27 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal45 : valid 45 := advance seal36 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal54 : valid 54 := advance seal45 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal63 : valid 63 := advance seal54 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal72 : valid 72 := advance seal63 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal81 : valid 81 := advance seal72 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal90 : valid 90 := advance seal81 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal99 : valid 99 := advance seal90 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal108 : valid 108 := advance seal99 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal117 : valid 117 := advance seal108 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal126 : valid 126 := advance seal117 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal135 : valid 135 := advance seal126 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal144 : valid 144 := advance seal135 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal153 : valid 153 := advance seal144 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal162 : valid 162 := advance seal153 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem seal171 : valid 171 := advance seal162 (by decide +kernel)

end Orchard.Tab
