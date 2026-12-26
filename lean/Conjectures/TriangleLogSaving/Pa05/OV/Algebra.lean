import Conjectures.TriangleLogSaving.Pa05.OV.Incidence
import Mathlib.Algebra.BigOperators.Ring.Finset
/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

lemma nonsingular (a b c d e f g h l u v w : ℝ)
    (hn : a*(e*l-f*h)-b*(d*l-f*g)+c*(d*h-e*g) ≠ 0)
    (p : a*u + b*v + c*w = 0) (q : d*u + e*v + f*w = 0)
    (r : g*u + h*v + l*w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hn, (mul_eq_zero.mp ?_).resolve_left hn,
    (mul_eq_zero.mp ?_).resolve_left hn⟩
  · linear_combination (e*l-f*h)*p + (c*h-b*l)*q + (b*f-c*e)*r
  · linear_combination (f*g-d*l)*p + (a*l-c*g)*q + (c*d-a*f)*r
  · linear_combination (d*h-e*g)*p + (b*g-a*h)*q + (a*e-b*d)*r

lemma triple (s : ℕ → ℝ) {i j k : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (ij : i < j) (jk : j < k)
    (hs : ∀ t ∈ I, s t ≠ 0 → t ∈ ({i,j,k} : Finset ℕ))
    (a : ℕ → ℤ) (h : ∑ x ∈ I, (a x : ℝ) * s x = 0) :
    (a i : ℝ) * s i + (a j : ℝ) * s j + (a k : ℝ) * s k = 0 := by
  have sub : ({i,j,k} : Finset ℕ) ⊆ I := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  rw [← sum_subset sub] at h
  · rw [sum_insert (by simp [ij.ne,(ij.trans jk).ne]),sum_insert (by simp [jk.ne]),
      sum_singleton,← add_assoc] at h
    exact h
  · intro t ht out
    have q : s t = 0 := by_contra fun a => out (hs t ht a)
    rw [q,mul_zero]

end XFour
