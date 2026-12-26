import Conjectures.TriangleLogSaving.Os01.Equations
import Conjectures.TriangleLogSaving.Os01.Stripe

namespace OS01.Coord
open Finset OL.Law

lemma keys : ∀ p ∈ range 52, p &&& 51 = p →
    ∃ j ∈ range 16, stripe j &&& 51 = p := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma decode : ∀ j ∈ range 16, stripe j < 2^171 ∧ ∀ x ∈ D,
    parity (coeff x &&& (stripe j &&& 51)) 6 = (stripe j).testBit x := by
  decide +kernel

lemma trim (a b : ℕ) : dot a (b &&& 51) = parity (a &&& (b &&& 51)) 6 := by
  have h : a &&& (b &&& 51) ≤ 51 := Nat.and_le_right.trans Nat.and_le_right
  exact (by decide +kernel : ∀ x ∈ range 52, parity x 171 = parity x 6)
    _ (mem_range.mpr (Nat.lt_succ_of_le h))

end OS01.Coord
