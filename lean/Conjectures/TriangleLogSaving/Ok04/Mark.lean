import Mathlib
import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4
open Finset Summit.Gale

/-- A geometric series in 2^k sets bits only at the specified multiples of k. -/
private theorem stripe_true {k n j : ℕ} (hk : 0 < k)
    (h : ((2^(k*n)-1)/(2^k-1) : ℕ).testBit j = true) :
    ∃ t < n, j = k*t := by
  have hp : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  rw [pow_mul, ← Nat.geomSum_eq hp] at h
  induction n generalizing j with
  | zero => simp at h
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _ hp] at h
    split at h
    · rw [show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨0, Nat.succ_pos _, by rw [← h, mul_zero]⟩
    · obtain ⟨t, ht, he⟩ := ih h
      exact ⟨t+1, Nat.succ_lt_succ ht, by rw [Nat.mul_succ]; omega⟩

theorem mark_off {x y i : ℕ} (hx : x < 176) (hy : y < 176) (hi : i < 176)
    (xi : x ≠ i) (yi : y ≠ i) :
    (mark i).testBit (64*(176*x+y)+63) = false := by
  replace hx := Nat.le_of_lt_succ hx
  replace hy := Nat.le_of_lt_succ hy
  replace hi := Nat.le_of_lt_succ hi
  rw [mark, Nat.testBit_or, Bool.or_eq_false_iff]
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, laneT,
      Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq, laneR] at h
    obtain ⟨hle,h63,hs⟩ := h
    obtain ⟨t,ht,he⟩ := stripe_true (by decide) hs
    omega
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, spread] at h
    obtain ⟨hle,hs⟩ := h
    obtain ⟨t,ht,he⟩ := stripe_true (by decide) hs
    omega

theorem diag_off {x y : ℕ} (hx : x < 176) (hy : y < 176) (h : x ≠ y) :
    diag.testBit (64*(176*x+y)+63) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  rw [diag, Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨t,ht,eq⟩ := stripe_true (by decide) he.2
  omega

end Summit.OK4
