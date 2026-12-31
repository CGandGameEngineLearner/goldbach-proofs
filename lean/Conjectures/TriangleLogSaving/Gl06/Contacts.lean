import Conjectures.TriangleLogSaving.Gl06.Board

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG

def panel (n : ℕ) (v : V) (Z : Finset ℤ) (i : Fin 4) (x : ℕ) := col Z (D v i) ((n:ℤ)-x)

private lemma pairRows (v : V) (i j : Fin 3) (h : i ≠ j) :
    ∃ a ∈ Icc 2 (9 : Fin 10), ∃ b ∈ Icc 2 (9 : Fin 10),
      row v a + D v i.castSucc + D v j.castSucc = row v b := by
  have p : row v 2 + D v 0 + D v 1 = row v 3 := by
    change X v 2 + 0 + D v 0 + D v 1 = X v 2 + (D v 0 + D v 1)
    ring
  have q : row v 4 + D v 0 + D v 2 = row v 5 := by
    change X v 3 + 0 + D v 0 + D v 2 = X v 3 + (D v 0 + D v 2)
    ring
  have r : row v 6 + D v 1 + D v 2 = row v 7 := by
    change X v 4 + 0 + D v 1 + D v 2 = X v 4 + (D v 1 + D v 2)
    ring
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | exact ⟨2,by decide,3,by decide,p⟩
    | exact ⟨4,by decide,5,by decide,q⟩
    | exact ⟨6,by decide,7,by decide,r⟩
    | exact ⟨2,by decide,3,by decide,(add_right_comm _ _ _).trans p⟩
    | exact ⟨4,by decide,5,by decide,(add_right_comm _ _ _).trans q⟩
    | exact ⟨6,by decide,7,by decide,(add_right_comm _ _ _).trans r⟩

theorem contacts {n N : ℕ} {E U : Finset ℕ} {v : V} (h : Dry N v U)
   (lift : ∀ x ∈ board v U, ∀ d ∈ arms v, x+d ∈ mirror n E)
   (lo : ∀ i : Fin 4, i ≠ 3 → ∀ y : ℤ, col (board v U) (D v i) y ≤ 1)
   (iso : ∀ i j : Fin 4, col (board v U) (D v i) (row v 1 + D v j) = if i=j then 1 else 0) :
   let g := panel n v (board v U)
   (∀ i x, 0 ≤ g i x) ∧
   (∀ i : Fin 3, ∀ x ∈ E, g i.castSucc x = 0 ∨ g i.castSucc x = 1) ∧
   (∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0) ∧
   (∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g i.castSucc x = 1 ∧ g j.castSucc x = 1) ∧
   (∃ x ∈ E, g 3 x = 2) := by
  intro g
  have _ := h
  have arm (j) : D v j ∈ arms v := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have mem (a) (ha : a ∈ Icc 2 (9:Fin 10)) : row v a ∈ board v U :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ ha))
  have small (i : Fin 3) (y : ℤ) := lo i.castSucc (by fin_cases i <;> decide) y
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i x
    unfold g panel col
    split_ifs <;> norm_num
  · intro i x _
    have hh := small i ((n:ℤ)-x)
    unfold g panel
    unfold col at hh ⊢
    split_ifs at * <;> norm_num at *
  · intro j
    obtain ⟨x,hx,he⟩ := lift _ (mem_insert_self _ _) _ (arm j)
    exact ⟨x,hx,fun i => by unfold g panel; rw [← he,iso]⟩
  · intro i j hij
    obtain ⟨a,ha,b,hb,e⟩ := pairRows v i j hij
    obtain ⟨x,hx,he⟩ := lift _ (mem a ha) _ (arm i.castSucc)
    refine ⟨x,hx,?_,?_⟩
    · unfold g panel
      rw [← he]
      apply le_antisymm (small i _)
      rw [col,add_sub_cancel_right,ite_eq_left (mem a ha)]
      split <;> norm_num
    · unfold g panel
      rw [← he]
      apply le_antisymm (small j _)
      rw [col,e,ite_eq_left (mem b hb)]
      split <;> norm_num
  obtain ⟨x,hx,he⟩ := lift _ (mem 8 (by decide)) _ (arm 3)
  have eq : row v 8 + D v 3 + D v 3 = row v 9 := by
    change X v 5 + 0 + D v 3 + D v 3 = X v 5 + 2*D v 3
    ring
  refine ⟨x,hx,?_⟩
  unfold g panel
  rw [← he,col,add_sub_cancel_right,eq,ite_eq_left (mem 8 (by decide)),ite_eq_left (mem 9 (by decide))]
  norm_num

end SpanG
