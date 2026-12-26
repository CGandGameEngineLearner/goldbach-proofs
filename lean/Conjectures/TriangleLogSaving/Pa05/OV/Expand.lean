import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Conjectures.TriangleLogSaving.Pa05.OV.Rank
import Conjectures.TriangleLogSaving.Pa05.OV.Incidence
import Mathlib.Tactic.FinCases

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for the 181-row OV01 design with ten null relations. -/

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Kc05 by xc01, public goldbach-proofs commit
   f805fa5b3904ae6cbc1afb6685f223afa165c457.
   The intermediate Nx01 instance had 175 rows and four null vectors. -/
namespace XFour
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

lemma mat (j : ℕ) (hj : j ∈ I) (x : ℕ) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denominator else 0 := by
  exact Digit.verified (Digit.all j hj) hx

lemma inject (d : ℕ → ℝ) (hd : ∀ i ∈ I, sc d (r i) = 0) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  have xi : x ∈ I := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 181))
  have h := expand_sum adj ptsOK mat d x xi
  rw [ite_eq_left hx, sum_eq_zero (fun i hi => by rw [hd i hi,mul_zero])] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num [denominator])

end XFour
