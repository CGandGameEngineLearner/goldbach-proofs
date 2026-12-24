import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Conjectures.TriangleLogSaving.Nx06.BothTotals
import Conjectures.TriangleLogSaving.Nx06.BothRank
import Conjectures.TriangleLogSaving.Nx06.BothIncidence
import Mathlib.Tactic.FinCases

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Kc05 by xc01, public goldbach-proofs commit
   f805fa5b3904ae6cbc1afb6685f223afa165c457.
   Modified for Nx07 with 177 rows and six primitive kernel vectors. -/
namespace XCut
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
  rw [totalOK j hj]
  exact colOK j hj ⟨x,mem_range.mp hx⟩

lemma ann (d : ℕ → ℝ) :
    ∀ l : Fin 6, (∑ i ∈ I, (vecAt i l : ℝ) * sc d (r i)) = 0 := by
  have hs := expand_sum adj ptsOK mat d
  have hz (j : ℕ) (hj : j ∈ I) (ho : j ∉ D) :
      ∑ i ∈ I, (adj j i : ℝ) * sc d (r i) = 0 := by
    rw [hs j hj,ite_eq_right ho]
  intro l
  fin_cases l
  · refine Eq.trans (sum_congr rfl ?_) (hz 171 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 172 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 173 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 174 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 175 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 176 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i hi]
    rfl

lemma inject (d : ℕ → ℝ) (hd : ∀ i ∈ I, sc d (r i) = 0) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  have xi : x ∈ I := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 177))
  have h := expand_sum adj ptsOK mat d x xi
  rw [ite_eq_left hx, sum_eq_zero (fun i hi => by rw [hd i hi,mul_zero])] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num [denominator])

end XCut
