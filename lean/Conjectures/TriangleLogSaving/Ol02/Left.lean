import Conjectures.TriangleLogSaving.Ol02.Anchor

namespace Slice
open Finset
def wide (n : ℕ) := (1 <<< (4*n))-1
def win (a i n : ℕ) := (a >>> (4*i)) &&& (unit * wide n)

def rowOK (b : Bool) (z j : ℕ) : Bool :=
  let c := z ^^^ key b j
  let w := len b z j
  decide (w ≤ 43) &&
    (w == 0 || win (board b z) (lead b z j) w ==
      (win (source b) (lo b c) w ^^^ (snap (source b) j * tile 4 1 w)))

def rect (b : Bool) (z : ℕ) := ∀ j ∈ range 171, rowOK b z j = true
instance (b : Bool) (z : ℕ) : Decidable (rect b z) := by unfold rect; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma leftCheck : ∀ b : Bool, ∀ j ∈ range 171, snap (source b) j = glyph (orig b j) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f0 : rect false 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f1 : rect false 1 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f2 : rect false 2 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f3 : rect false 3 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f4 : rect false 4 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f5 : rect false 5 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f6 : rect false 6 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f7 : rect false 7 := by decide +kernel

end Slice
