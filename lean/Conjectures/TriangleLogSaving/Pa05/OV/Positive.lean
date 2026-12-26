import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Conjectures.TriangleLogSaving.Pa05.OV.Algebra
/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

/- SPDX-License-Identifier: Apache-2.0
   The signed sum and positivity arguments use the corresponding
   identities from Kc05.Separate in goldbach-proofs, specialized to
   strict positivity and no erasure. -/
namespace XFour
open Finset

def code (a : Finset ℕ) : ℕ := ∑ x ∈ a, 2^x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma distinguish : (I.image (fun i => code (r i))).card = I.card := by decide +kernel

lemma nonrepeat {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : r i ≠ r j :=
  fun h => ne ((card_image_iff.mp distinguish) hi hj (congrArg code h))

lemma measure (w : ℕ → ℝ) (U : Finset ℕ) (sub : U ⊆ D) :
    sc w U = (∑ x ∈ D, w x) - 2 * ∑ x ∈ U, w x := by
  unfold sc
  have e (x : ℕ) : (if x ∈ U then -w x else w x) =
      w x - 2*(if x ∈ U then w x else 0) := by split <;> ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr sub]

lemma rigid (m : ℕ → ℝ) (pos : ∀ x ∈ D, 0 < m x)
    {A B : Finset ℕ} (ab : A ⊆ B) (bd : B ⊆ D)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) : A = B := by
  apply Subset.antisymm ab
  intro z hz
  by_contra out
  have hh := sum_sdiff_eq_sub (f:=m) ab
  rw [eq,sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => (pos x (bd (mem_sdiff.mp hx).1)).le)).mp hh
  exact (pos z (bd hz)).ne' (h0 z (mem_sdiff.mpr ⟨hz,out⟩))

lemma closeRows (m : ℕ → ℝ) (pos : ∀ x ∈ D, 0 < m x)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i < j)
    (a : 2 * ∑ x ∈ r i, m x = ∑ x ∈ D, m x)
    (b : 2 * ∑ x ∈ r j, m x = ∑ x ∈ D, m x) :
    ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i := by
  obtain ⟨bi,ci⟩ := rowOK i hi
  obtain ⟨bj,cj⟩ := rowOK j hj
  have e : ∑ x ∈ r i, m x = ∑ x ∈ r j, m x := by linarith only [a,b]
  have ne := nonrepeat hi hj ij.ne
  refine ⟨?_,fun h => ne (rigid m pos h bj e),fun h => ne (rigid m pos h bi e.symm).symm⟩
  intro dis
  have full : r i ∪ r j = D := by
    apply rigid m pos (union_subset bi bj) Subset.rfl
    rw [sum_union dis]
    linarith only [a,b]
  have c := card_union_le (r i) (r j)
  rw [full,D,card_range] at c
  omega

lemma middle (w v : ℕ → ℝ) {i : ℕ} (hi : i ∈ I)
    (h : sc w (r i) ^ 2 = sc v (r i) ^ 2)
    (ne : sc (w-v) (r i) ≠ 0) :
    2 * ∑ x ∈ r i, (w+v) x = ∑ x ∈ D, (w+v) x := by
  have eq := sq_eq_sq_iff_eq_or_eq_neg.mp h
  simp only [measure _ _ (rowOK i hi).1,Pi.sub_apply,Pi.add_apply,sum_sub_distrib,
    sum_add_distrib] at eq ne ⊢
  rcases eq with e|e
  · exact (ne (by linarith only [e])).elim
  · linarith only [e]

end XFour
