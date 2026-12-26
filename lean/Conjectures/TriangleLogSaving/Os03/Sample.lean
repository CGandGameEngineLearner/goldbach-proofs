import Mathlib
import Conjectures.TriangleLogSaving.Os03.Probe
import Conjectures.TriangleLogSaving.Os03.Witness

namespace F
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 70000000 in
theorem sample_checked : ∀ k ∈ List.range 12, (sample k).card = 10 ∧
    (couple k).card = 2 ∧ ∀ j ∈ List.range 10, Axis (showrow k j) (ref k j) ∧
      (alive (ref k j) = true ↔ j < 2) := by
  unfold Axis
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem book_card : book.card = 12 := by decide +kernel

theorem refAxis {k j : ℕ} (hk : k < 12) (hj : j < 10) : Axis (showrow k j) (ref k j) :=
  ((sample_checked k (List.mem_range.mpr hk)).2.2 j (List.mem_range.mpr hj)).1

theorem couple_sub (k : ℕ) : couple k ⊆ sample k := by
  exact image_mono (showrow k) (range_mono (by decide : 2 ≤ 10))
end F
