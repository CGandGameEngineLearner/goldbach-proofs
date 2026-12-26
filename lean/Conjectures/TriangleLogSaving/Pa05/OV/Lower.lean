import Conjectures.TriangleLogSaving.Pa05.OV.Attain
import Conjectures.TriangleLogSaving.Pa05.OV.Midpoint
import Conjectures.TriangleLogSaving.Pa05.OV.Combine

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

lemma fromTable (n : ℕ) (hn : n < 682) :
    ∃ a b : ℕ → ℝ, (∀ x ∈ D, 0 < a x) ∧ (∀ x ∈ D, 0 < b x) ∧
      (∀ i ∈ I, sc a (r i)^2 = sc b (r i)^2) ∧ (¬ ∀ x ∈ D, a x = b x) ∧
      (I.filter fun i => sc a (r i) ≠ sc b (r i)) = S n := by
  obtain ⟨⟨hi,hj,hk,sub⟩,ti,ne,nz,h⟩ := checked n hn
  obtain ⟨m,pos,a,b,c⟩ := midpoint _ _ _ hi hj hk
  let s : ℕ → ℝ := fun i => if i ∈ S n then (signal n i : ℝ) else 0
  refine combine ti ne s m ?_ ?_ pos ?_
  · intro i hi
    by_cases e : i ∈ S n
    · simp only [s,ite_eq_left e,ne_eq,Int.cast_eq_zero,nz i e,not_false_eq_true,e]
    · simp [s,e]
  · intro j hj nj
    have ran : j ∈ Ico 171 181 := mem_Ico.mpr ⟨Nat.le_of_not_lt (mt mem_range.mpr nj),mem_range.mp hj⟩
    rw [← sum_subset ti]
    · have hh := congrArg (fun z : ℤ => (z : ℝ)) (h j ran)
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at hh
      refine Eq.trans (sum_congr rfl ?_) hh
      intro i hin
      rw [show s i = (signal n i : ℝ) from ite_eq_left hin]
    · intro i _ ho
      simp [s,ho]
  · intro i hi
    have ii := sub hi
    simp only [mem_insert,mem_singleton] at ii
    rcases ii with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
end XFour
