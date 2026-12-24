import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Conjectures.TriangleLogSaving.Kt02.Inv

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

namespace KTTwo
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

end KTTwo
