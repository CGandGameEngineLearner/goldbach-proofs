import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Data

namespace KAO
open Finset

set_option maxHeartbeats 1000000 in
lemma proj_perp (x y z : Quadruple) :
    prod4 (perp x y z) x = 0 ∧ prod4 (perp x y z) y = 0 ∧ prod4 (perp x y z) z = 0 := by
  simp only [prod4, perp, det3]
  exact ⟨by ring, by ring, by ring⟩

lemma proj_mem (l : List ℕ) (hl : l.length ≤ 3) (j : ℕ) (hj : j ∈ l) :
    prod4 (probe l) (vec j) = 0 := by
  match l with
  | [] => simp at hj
  | [a] =>
    obtain rfl : j = a := by simpa using hj
    rw [probe]
    exact (proj_perp ..).1
  | [a,b] =>
    rw [probe]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl
    · exact (proj_perp ..).1
    · exact (proj_perp ..).2.1
  | [a,b,c] =>
    rw [probe]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact (proj_perp ..).1
    · exact (proj_perp ..).2.1
    · exact (proj_perp ..).2.2
  | _::_::_::_::_ => simp at hl

lemma proj (s : ℕ → ℝ)
    (h : (∑ i ∈ I, ((vec i).1 : ℝ) * s i) = 0 ∧
         (∑ i ∈ I, ((vec i).2.1 : ℝ) * s i) = 0 ∧
         (∑ i ∈ I, ((vec i).2.2.1 : ℝ) * s i) = 0 ∧
         (∑ i ∈ I, ((vec i).2.2.2 : ℝ) * s i) = 0)
    (i : ℕ) (hi : i ∈ I) (l : List ℕ) (hl : l.length ≤ 3)
    (hp : prod4 (probe l) (vec i) ≠ 0)
    (hs : ∀ j ∈ I, s j ≠ 0 → j ≠ i → j ∈ l) : s i = 0 := by
  have combine (p : Quadruple) : (∑ j ∈ I, (prod4 p (vec j) : ℝ) * s j) = 0 := by
    simp only [prod4, Int.cast_add, Int.cast_mul, add_mul, mul_assoc,
      sum_add_distrib, ← mul_sum, h.1, h.2.1, h.2.2.1, h.2.2.2, mul_zero, add_zero]
  have hz := combine (probe l)
  rw [sum_eq_single_of_mem i hi] at hz
  · exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hp)
  · intro j hj hji
    by_cases hn : s j = 0
    · rw [hn, mul_zero]
    · rw [proj_mem l hl j (hs j hj hn hji), Int.cast_zero, zero_mul]

end KAO
