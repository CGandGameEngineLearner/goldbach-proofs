import Conjectures.TriangleLogSaving.Ks02.Check
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KSD
open KAO Finset

noncomputable def active (d : ℕ → ℝ) := U.filter fun i => sc d (r i) ≠ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma rowSize : ∀ i ∈ U, r i ⊆ D ∧ 2 ≤ (r i).card ∧ (r i).card < 80 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private lemma rowNe : ∀ i ∈ U, ∀ j ∈ U, i < j → r i ≠ r j := by
  decide +kernel

private lemma factor (w v : ℕ → ℝ) (A : Finset ℕ) :
    sc w A ^ 2 = sc v A ^ 2 ↔ sc (w-v) A = 0 ∨ sc (w+v) A = 0 := by
  have hs : sc (w-v) A = sc w A - sc v A := by
    unfold sc
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    split <;> ring
  have hp : sc (w+v) A = sc w A + sc v A := by
    unfold sc
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    split <;> ring
  rw [hs, hp, ← mul_eq_zero, ← sub_eq_zero, sq_sub_sq]
  simp [mul_comm]

private lemma balanced {m : ℕ → ℝ} {A : Finset ℕ}
    (ha : A ⊆ D) (h : sc m A = 0) :
    2 * ∑ x ∈ A, m x = ∑ x ∈ D, m x := by
  unfold sc at h
  have e (x : ℕ) : (if x ∈ A then -m x else m x) =
      m x - 2*(if x ∈ A then m x else 0) := by split <;> ring
  simp_rw [e] at h
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr ha] at h
  exact (sub_eq_zero.mp h).symm

private lemma equalMass {m : ℕ → ℝ} (hm : ∀ i ∈ D, 0 < m i) {A B : Finset ℕ}
    (hs : A ⊆ B) (hb : B ⊆ D) (he : ∑ x ∈ A, m x = ∑ x ∈ B, m x) : A = B := by
  have z := sum_sdiff_eq_sub (f:=m) hs
  rw [he, sub_self] at z
  refine Subset.antisymm hs fun x hx => ?_
  by_contra hn
  exact (hm x (hb hx)).ne' ((sum_eq_zero_iff_of_nonneg
    (fun y hy => (hm y (hb (mem_sdiff.mp hy).1)).le)).mp z x (mem_sdiff.mpr ⟨hx,hn⟩))

private lemma overlap {m : ℕ → ℝ} (hm : ∀ i ∈ D, 0 < m i) {A B : Finset ℕ}
    (ha : A ⊆ D) (hb : B ⊆ D) (ca : A.card < 80) (cb : B.card < 80)
    (ea : 2 * ∑ x ∈ A, m x = ∑ x ∈ D, m x)
    (eb : 2 * ∑ x ∈ B, m x = ∑ x ∈ D, m x) :
    ¬ Disjoint A B ∧ (A ⊆ B → A = B) ∧ (B ⊆ A → B = A) := by
  refine ⟨?_, fun hs => equalMass hm hs hb (by linarith only [ea,eb]),
    fun hs => equalMass hm hs ha (by linarith only [ea,eb])⟩
  intro hd
  have full := equalMass hm (union_subset ha hb) Subset.rfl (by
    rw [sum_union hd]
    linarith only [ea,eb])
  have le := card_union_le A B
  rw [full, D, card_range] at le
  omega

lemma mid {w v : ℕ → ℝ} (hw : ∀ i ∈ D, 0 < w i) (hv : ∀ i ∈ D, 0 < v i)
    (ha : ∀ i ∈ U, sc w (r i)^2 = sc v (r i)^2) :
    (∀ i ∈ active (w-v), ∀ j ∈ active (w-v), i < j →
      ¬Disjoint (r i) (r j) ∧ ¬r i ⊆ r j ∧ ¬r j ⊆ r i) ∧
    ((active (w-v)).Nonempty → ∀ x ∈ D, (sc w {x}^2 ≠ sc v {x}^2 ↔ sc (w-v) {x} ≠ 0)) := by
  have hm : ∀ i ∈ D, 0 < (w+v) i := fun i hi => add_pos (hw i hi) (hv i hi)
  have bal (i) (hi : i ∈ active (w-v)) :
      2 * ∑ x ∈ r i, (w+v) x = ∑ x ∈ D, (w+v) x := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact balanced (rowSize i hi).1 (((factor w v _).mp (ha i hi)).resolve_left hn)
  constructor
  · intro i hi j hj hlt
    have hI := (mem_filter.mp hi).1
    have hJ := (mem_filter.mp hj).1
    have ne := rowNe i hI j hJ hlt
    obtain ⟨si,_,ci⟩ := rowSize i hI
    obtain ⟨sj,_,cj⟩ := rowSize j hJ
    obtain ⟨hd,u,t⟩ := overlap hm si sj ci cj (bal i hi) (bal j hj)
    exact ⟨hd,fun h => ne (u h),fun h => ne (t h).symm⟩
  · rintro ⟨i,hi⟩ x hx
    obtain ⟨si,li,ci⟩ := rowSize i (mem_filter.mp hi).1
    have sx : ({x} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr hx
    have nz : sc (w+v) {x} ≠ 0 := by
      intro h
      obtain ⟨hd,_,t⟩ := overlap hm si sx ci (by simp) (bal i hi) (balanced sx h)
      have hx' : x ∈ r i := by
        by_contra hout
        exact hd (by simpa using hout)
      rw [← t (singleton_subset_iff.mpr hx'),card_singleton] at li
      omega
    simp only [Ne, factor w v, or_iff_left nz]

end KSD
