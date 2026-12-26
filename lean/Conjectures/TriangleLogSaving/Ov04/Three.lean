import Mathlib

namespace OV04
open Finset

theorem triangle {A B C J : Finset ℕ} (size : J.card ≤ 3)
    (aj : A ⊆ J) (bj : B ⊆ J) (cj : C ⊆ J)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (hc : 2 ≤ C.card)
    (symm : ∀ q, q ∈ C ↔ (q ∈ A ∧ q ∉ B) ∨ (q ∉ A ∧ q ∈ B)) :
    ∃ i j k : ℕ, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A = {i,j} ∧ B = {i,k} ∧
      C = {j,k} ∧ J = {i,j,k} := by
  have split : C ∪ (A ∩ B) = A ∪ B := by
    ext q
    simp only [mem_union,mem_inter,symm]
    tauto
  have sum := card_union_add_card_inter C (A ∩ B)
  have dis : C ∩ (A ∩ B) = ∅ := by
    ext q
    simp only [mem_inter,notMem_empty,symm]
    tauto
  rw [split,dis,card_empty] at sum
  have eq := card_union_add_card_inter A B
  have su := union_subset aj bj
  have le := card_le_card su
  have lc := card_le_card cj
  have jfull : A ∪ B = J := eq_of_subset_of_card_le su (by omega)
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (A ∩ B).card = 1 by omega)
  obtain ⟨ia,ib⟩ := mem_inter.mp (show i ∈ A ∩ B by rw [hi]; exact mem_singleton_self _)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.erase i).card = 1 by
    rw [card_erase_of_mem ia]; omega)
  obtain ⟨k,hk⟩ := card_eq_one.mp (show (B.erase i).card = 1 by
    rw [card_erase_of_mem ib]; omega)
  have ij : i ≠ j := (mem_erase.mp (hj.symm ▸ mem_singleton_self j : j ∈ A.erase i)).1.symm
  have ik : i ≠ k := (mem_erase.mp (hk.symm ▸ mem_singleton_self k : k ∈ B.erase i)).1.symm
  have ea : A = {i,j} := by rw [← insert_erase ia,hj]
  have eb : B = {i,k} := by rw [← insert_erase ib,hk]
  have jk : j ≠ k := by
    rintro rfl
    have : j ∈ A ∩ B := by simp [ea,eb]
    exact ij (mem_singleton.mp (hi ▸ this)).symm
  have ec : C = {j,k} := by
    ext q
    rw [symm,ea,eb]
    simp only [mem_insert,mem_singleton]
    grind
  have ej : J = {i,j,k} := by
    rw [← jfull,ea,eb]
    ext q
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  exact ⟨i,j,k,ij,ik,jk,ea,eb,ec,ej⟩

end OV04
