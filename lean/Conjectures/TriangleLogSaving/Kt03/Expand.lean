import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Conjectures.TriangleLogSaving.Kt03.Inv

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Expand (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset

lemma expand_sum (adj : ℕ → ℕ → ℤ)
    (hpts : ∀ x ∈ D, (I.filter fun i => x ∈ r i) = pts x)
    (hc : ∀ j ∈ I, ∀ x ∈ D, (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denominator else 0)
    (w : ℕ → ℝ) (j : ℕ) (hj : j ∈ I) :
    ∑ i ∈ I, (adj j i : ℝ) * sc w (r i) =
      if j ∈ D then (denominator : ℝ) * w j else 0 := by
  unfold sc
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_ite_eq D j (fun x => (denominator : ℝ) * w x)]
  refine sum_congr rfl fun x hx => ?_
  have hcol := congrArg (fun z : ℤ => (z : ℝ)) (hc j hj x hx)
  rw [← hpts x hx, sum_filter] at hcol
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, apply_ite (fun z : ℤ => (z : ℝ)),
    Int.cast_zero] at hcol
  have ht (i : ℕ) : (adj j i : ℝ) * (if x ∈ r i then -w x else w x) =
      ((adj j i : ℝ) - 2 * (if x ∈ r i then (adj j i : ℝ) else 0)) * w x := by
    split <;> ring
  simp_rw [ht]
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, hcol]
  split <;> simp

end KTThree
