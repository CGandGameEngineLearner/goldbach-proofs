import Conjectures.TriangleLogSaving.Gq03.Board

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Contacts for the single central column.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace StarAP

private lemma pairRows (v : V) (t : Picks) (i j : Fin 3) (h : i ≠ j) :
    ∃ a ∈ auxSet v t, a + D v i.castSucc + D v j.castSucc ∈ auxSet v t := by
  have p : ∃ a ∈ auxSet v t, a + D v 0 + D v 1 ∈ auxSet v t :=
    ⟨t 1, by simp [auxSet], by simp [auxSet,show D v 0 = 0 from rfl]⟩
  have q : ∃ a ∈ auxSet v t, a + D v 0 + D v 2 ∈ auxSet v t :=
    ⟨(t 2:ℤ)+D v 1, by simp [auxSet], by simp [auxSet,show D v 0 = 0 from rfl,add_assoc]⟩
  have r : ∃ a ∈ auxSet v t, a + D v 1 + D v 2 ∈ auxSet v t :=
    ⟨t 3, by simp [auxSet], by simp [auxSet,add_assoc]⟩
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | exact p
    | exact q
    | exact r
    | conv => enter [1, a, 2]; rw [add_right_comm]
      first | exact p | exact q | exact r

theorem contacts {n N m : ℕ} {E : Finset ℕ} {U : USet} {v : V} {t : Picks} (h : Dry N m v U t)
   (lift : ∀ x ∈ board v U t, ∀ d ∈ arms v, x+d ∈ mirror n E)
   (lo : ∀ i : Fin 4, i ≠ 3 → ∀ y : ℤ, mark (board v U t) v i y ≤ 1)
   (iso : ∀ i j : Fin 4, mark (board v U t) v i ((t 0:ℤ) + D v j) = if i=j then 1 else 0) :
   let g := panel n v (board v U t)
   (∀ i x, 0 ≤ g i x) ∧
   (∀ i : Fin 3, ∀ x ∈ E, g i.castSucc x = 0 ∨ g i.castSucc x = 1) ∧
   (∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0) ∧
   (∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g i.castSucc x = 1 ∧ g j.castSucc x = 1) ∧
   (∃ x ∈ E, g 3 x = 2) := by
  intro g
  have _ := h
  have arm (j) : D v j ∈ arms v := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have mem {a} (ha : a ∈ auxSet v t) : a ∈ board v U t :=
    mem_insert_of_mem (mem_union_right _ ha)
  have small (i : Fin 3) (y : ℤ) := lo i.castSucc (by fin_cases i <;> decide) y
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i x
    unfold g panel mark col
    split_ifs <;> norm_num
  · intro i x _
    have hh := small i ((n:ℤ)-x)
    unfold g panel
    unfold mark col at hh ⊢
    split_ifs at * <;> norm_num at *
  · intro j
    obtain ⟨x,hx,he⟩ := lift _ (mem_insert_self _ _) _ (arm j)
    exact ⟨x,hx,fun i => by unfold g panel; rw [← he,iso]⟩
  · intro i j hij
    obtain ⟨a,ha,hb⟩ := pairRows v t i j hij
    obtain ⟨x,hx,he⟩ := lift _ (mem ha) _ (arm i.castSucc)
    refine ⟨x,hx,?_,?_⟩
    · unfold g panel
      rw [← he]
      apply le_antisymm (small i _)
      rw [mark]
      split
      next hi => simp [hi,show D v 0 = 0 from rfl,mem ha]
      rw [col,add_sub_cancel_right,ite_eq_left (mem ha)]
      split <;> norm_num
    · unfold g panel
      rw [← he]
      apply le_antisymm (small j _)
      rw [mark]
      split
      next hj =>
        simp only [hj,show D v 0 = 0 from rfl,add_zero] at hb
        simp [mem hb]
      rw [col,ite_eq_left (mem hb)]
      split <;> norm_num
  have ha : (t 4:ℤ) ∈ board v U t := mem (by simp [auxSet])
  have hb : (t 4:ℤ)+D v 3+D v 3 ∈ board v U t :=
    mem (by simp [auxSet,two_mul,add_assoc])
  obtain ⟨x,hx,he⟩ := lift _ ha _ (arm 3)
  refine ⟨x,hx,?_⟩
  unfold g panel
  rw [← he,mark,ite_eq_right (by decide),col,add_sub_cancel_right,ite_eq_left ha,ite_eq_left hb]
  norm_num

end StarAP
