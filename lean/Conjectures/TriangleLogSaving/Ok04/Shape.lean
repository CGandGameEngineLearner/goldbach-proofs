import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Base
import Conjectures.TriangleLogSaving.Ok04.Upper

namespace Summit.OK4

open Finset
open scoped Classical

def meets (i j : ℕ) : Bool :=
  let w := (code i) &&& (code j)
  w != 0 && w != code i && w != code j

/- No row contains two of the three points 0, 1, 10. This small witness
rules out coverage by a pair of rows without enumerating pairs. -/
set_option maxHeartbeats 2000000 in
private lemma flags : ∀ i ∈ I, code i < 2^171 ∧
    ¬ ((code i).testBit 0 ∧ (code i).testBit 1) ∧
    ¬ ((code i).testBit 0 ∧ (code i).testBit 10) ∧
    ¬ ((code i).testBit 1 ∧ (code i).testBit 10) := by decide +kernel

set_option maxHeartbeats 2000000 in
private lemma distinct_codes : codes.Nodup := by decide +kernel

private lemma uncovered {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) :
    ¬ D ⊆ row i ∪ row j := by
  intro cover
  have a := mem_union.mp (cover (show 0 ∈ D by decide))
  have b := mem_union.mp (cover (show 1 ∈ D by decide))
  have c := mem_union.mp (cover (show 10 ∈ D by decide))
  have left := (flags i hi).2
  have right := (flags j hj).2
  simp only [mem_row] at a b c
  rcases a with a|a
  · rcases b with b|b
    · exact left.1 ⟨a.2,b.2⟩
    · rcases c with c|c
      · exact left.2.1 ⟨a.2,c.2⟩
      · exact right.2.2 ⟨b.2,c.2⟩
  · rcases b with b|b
    · rcases c with c|c
      · exact left.2.2 ⟨b.2,c.2⟩
      · exact right.2.1 ⟨a.2,c.2⟩
    · exact right.1 ⟨a.2,b.2⟩

private lemma unique_index {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (eq : row i = row j) : i = j := by
  have same : code i = code j := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x ∈ D
    · have h : x ∈ row i ↔ x ∈ row j := by rw [eq]
      apply Bool.eq_iff_iff.mpr
      simpa only [mem_row,hx,true_and] using h
    · have h : 171 ≤ x := Nat.le_of_not_gt (fun y => hx (mem_range.mpr y))
      have b := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      rw [Nat.testBit_eq_false_of_lt ((flags _ hi).1.trans_le b),
        Nat.testBit_eq_false_of_lt ((flags _ hj).1.trans_le b)]
  have len : codes.length = 176 := by decide +kernel
  have il : i < codes.length := by rw [len]; exact mem_range.mp hi
  have jl : j < codes.length := by rw [len]; exact mem_range.mp hj
  rwa [code,code,List.getD_eq_getElem _ _ il,List.getD_eq_getElem _ _ jl,
    distinct_codes.getElem_inj_iff] at same

private lemma mass_subset {m : ℕ → ℝ} (pos : ∀ x ∈ D, 0 < m x)
    {S T : Finset ℕ} (st : S ⊆ T) (td : T ⊆ D)
    (eq : (∑ x ∈ S, m x) = ∑ x ∈ T, m x) : T ⊆ S := by
  intro x hx
  by_contra miss
  have le := sum_le_sum_of_subset_of_nonneg (f := m) (insert_subset hx st)
    (fun y hy _ => (pos y (td hy)).le)
  rw [sum_insert miss,eq] at le
  linarith only [pos x (td hx),le]

private lemma balanced_meet {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {m : ℕ → ℝ} (pos : ∀ x ∈ D, 0 < m x) (bi : lin m i = 0) (bj : lin m j = 0) :
    meets i j = true := by
  rw [lin_eq _ hi] at bi
  rw [lin_eq _ hj] at bj
  have hit : code i &&& code j ≠ 0 := by
    intro z
    have dis : Disjoint (row i) (row j) := by
      apply disjoint_left.mpr
      intro x xi xj
      have t := congrArg (fun w : ℕ => w.testBit x) z
      simp [Nat.testBit_and,(mem_row.mp xi).2,(mem_row.mp xj).2] at t
    apply uncovered hi hj
    apply mass_subset pos (union_subset (row_sub i hi) (row_sub j hj)) Subset.rfl
    rw [sum_union dis]
    linarith only [bi,bj]
  have left : code i &&& code j ≠ code i := by
    intro eq
    have sub : row i ⊆ row j := by
      intro x hx
      have t := congrArg (fun w : ℕ => w.testBit x) eq
      refine mem_row.mpr ⟨(mem_row.mp hx).1,?_⟩
      simpa [Nat.testBit_and,(mem_row.mp hx).2] using t
    exact ne (unique_index hi hj (Subset.antisymm sub
      (mass_subset pos sub (row_sub _ hj) (by linarith only [bi,bj]))))
  have right : code i &&& code j ≠ code j := by
    intro eq
    have sub : row j ⊆ row i := by
      intro x hx
      have t := congrArg (fun w : ℕ => w.testBit x) eq
      refine mem_row.mpr ⟨(mem_row.mp hx).1,?_⟩
      simpa [Nat.testBit_and,(mem_row.mp hx).2] using t
    exact ne (unique_index hi hj (Subset.antisymm
      (mass_subset pos sub (row_sub _ hi) (by linarith only [bi,bj])) sub))
  simp [meets,hit,left,right]

theorem shape {E : Finset ℕ} {k : ℕ} (h : Collision E k) :
    ∃ (F : Finset ℕ) (d : ℕ → ℝ), F ⊆ I \ E ∧ F.card = k ∧
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → meets i j = true) ∧
      (∃ x ∈ D, d x ≠ 0) ∧ ∀ i ∈ I, i ∉ E → i ∉ F → lin d i = 0 := by
  obtain ⟨w,v,hp,⟨x,hx,nx⟩,sq,ck⟩ := h
  let F := (I \ E).filter fun i => lin w i ≠ lin v i
  have pos (y : ℕ) (hy : y ∈ D) : 0 < (w+v) y := add_pos (hp y hy).1 (hp y hy).2
  have label {i} (hi : i ∈ F) : i ∈ I := (mem_sdiff.mp (mem_filter.mp hi).1).1
  have bal {i} (hi : i ∈ F) : lin (w+v) i = 0 := by
    have e := (sq_eq_sq_iff_eq_or_eq_neg.mp (sq i (mem_filter.mp hi).1)).resolve_left
      (mem_filter.mp hi).2
    rw [lin_eq _ (label hi),lin_eq _ (label hi)] at e
    rw [lin_eq _ (label hi)]
    simp only [Pi.add_apply,sum_add_distrib]
    linarith only [e]
  refine ⟨F,w-v,filter_subset _ _,ck,?_,⟨x,hx,sub_ne_zero.mpr nx⟩,?_⟩
  · exact fun _ hi _ hj ne => balanced_meet (label hi) (label hj) ne pos (bal hi) (bal hj)
  · intro i hi out unchanged
    have e : lin w i = lin v i := by
      by_contra bad
      exact unchanged (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,out⟩,bad⟩)
    rw [lin_eq _ hi,lin_eq _ hi] at e
    rw [lin_eq _ hi]
    simp only [Pi.sub_apply,sum_sub_distrib]
    linarith only [e]

end Summit.OK4
