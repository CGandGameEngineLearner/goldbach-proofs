import Conjectures.TriangleLogSaving.Gu02.World

open Finset
namespace ShiftR

theorem four_card (n m b : ℕ) (hn : 100000 ≤ n) (hb : n < 2*(b*m)) :
    (root4 n m b).card = 4 := by
  unfold root4
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  all_goals simp only [mem_insert, mem_singleton]; omega

theorem masks (k h n m d e b : ℕ) (w : Stage k h n m d e b) (r : ℕ)
    (hr : r = 4 ∨ r = 6) (j : ℕ) (hj : 1024 ≤ j) (hj' : 5*j ≤ n) :
    let D := if r = 4 then root4 n m b else root6 n m b
    ∃ E : Finset ℤ, E ⊆ D ∪ (D.image fun x => x + (j:ℤ)) ∧
      E.card = (if r = 4 then 8 else 11) ∧ ∀ a ∈ E, |a| ≤ 4*(n:ℤ) := by
  have hn := w.npos
  have hb := w.hm
  have hu := w.hu
  have hm := w.mpos
  have mn : m ≤ n := w.nH.symm ▸ Nat.le_mul_of_pos_right m w.hp
  let S := root4 n m b
  let T := S.image fun x => x + (j:ℤ)
  have sc : S.card = 4 := four_card n m b hn hb
  have tc : T.card = 4 := by
    unfold T
    rw [card_image_of_injective _ (add_left_injective (j:ℤ)), sc]
  have sd : Disjoint S T := by
    apply disjoint_left.mpr
    intro a ha ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    simp only [S, root4, mem_insert, mem_singleton] at ha hx
    omega
  have uc : (S ∪ T).card = 8 := by rw [card_union_of_disjoint sd, sc, tc]
  have ub (a : ℤ) (ha : a ∈ S ∪ T) : -(4*(n:ℤ)) ≤ a ∧ a < 0 := by
    rcases mem_union.mp ha with ha|ha
    · simp only [S, root4, mem_insert, mem_singleton] at ha
      omega
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      simp only [S, root4, mem_insert, mem_singleton] at hx
      omega
  have ua (a : ℤ) (ha : a ∈ S ∪ T) : |a| ≤ 4*(n:ℤ) := by
    have := ub a ha
    rw [abs_le]
    omega
  rcases hr with rfl|rfl
  · exact ⟨S ∪ T, Subset.rfl, uc, ua⟩
  · let V : Finset ℤ := {(n:ℤ)-m,(n:ℤ)+m,(n:ℤ)+m+j}
    have vc : V.card = 3 := by
      unfold V
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      all_goals simp only [mem_insert, mem_singleton]; omega
    have vb (a : ℤ) (ha : a ∈ V) : 0 ≤ a ∧ a ≤ 4*(n:ℤ) := by
      simp only [V, mem_insert, mem_singleton] at ha
      omega
    have vd : Disjoint (S ∪ T) V := by
      exact disjoint_left.mpr fun a ha hv => (ub a ha).2.not_ge (vb a hv).1
    refine ⟨(S ∪ T) ∪ V, ?_, ?_, ?_⟩
    · change _ ⊆ root6 n m b ∪ (root6 n m b).image (fun x => x + (j:ℤ))
      have sub : S ⊆ root6 n m b := subset_union_left
      apply union_subset
      · exact union_subset_union sub (image_mono (fun x => x + (j:ℤ)) sub)
      · intro a ha
        simp only [V, mem_insert, mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact mem_union_left _ (mem_union_right _ (by simp))
        · exact mem_union_left _ (mem_union_right _ (by simp))
        · exact mem_union_right _ (mem_image_of_mem _ (show (n:ℤ)+m ∈ root6 n m b from
            mem_union_right _ (by simp)))
    · rw [card_union_of_disjoint vd, uc, vc]
      decide
    · intro a ha
      rcases mem_union.mp ha with ha|ha
      · exact ua a ha
      · rw [abs_of_nonneg (vb a ha).1]
        exact (vb a ha).2

end ShiftR
