import Mathlib

namespace ON05

open Finset

variable {α β : Type}

/-- Each position of the list can contribute to at most one selected element.
    Positions with equal labels are still counted separately. -/
private lemma slot_bound (V : Finset α) (slots : List β) (takes : β → α → Bool)
    (dis : ∀ q : β, ∀ x ∈ V, ∀ y ∈ V, x ≠ y → takes q x = true → takes q y = true → False) :
    (∑ x ∈ V, (slots.filter fun q => takes q x).length) ≤ slots.length := by
  induction slots with
  | nil => simp
  | cons q l ih =>
    have one : (V.filter fun x => takes q x = true).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xv,xt⟩ := mem_filter.mp hx
      obtain ⟨yv,yt⟩ := mem_filter.mp hy
      exact of_not_not fun ne => dis q x xv y yv ne xt yt
    have step (x : α) : ((q :: l).filter fun r => takes r x).length =
        (if takes q x = true then 1 else 0) + (l.filter fun r => takes r x).length := by
      cases h : takes q x <;> simp [h,Nat.add_comm]
    simp_rw [step]
    rw [sum_add_distrib, ← card_filter, List.length_cons]
    omega

theorem capacity [DecidableEq α] (V pool : Finset α) (slots : List β) (free : α → Bool)
    (takes : β → α → Bool) (sub : V ⊆ pool) (len : slots.length = 39)
    (h : ∀ x ∈ pool, free x = false → 2 ≤ (slots.filter fun q => takes q x).length)
    (dis : ∀ q : β, ∀ x ∈ V, ∀ y ∈ V, x ≠ y → takes q x = true → takes q y = true → False) :
    V.card ≤ (pool.filter fun x => free x = true).card + 19 := by
  let W := V.filter fun x => ¬ free x = true
  have wv : W ⊆ V := filter_subset _ _
  have cost : W.card * 2 ≤ slots.length := by
    calc
      _ = ∑ _x ∈ W, 2 := by simp
      _ ≤ ∑ x ∈ W, (slots.filter fun q => takes q x).length := by
        apply sum_le_sum
        intro x hx
        exact h x (sub (wv hx)) (Bool.eq_false_iff.mpr (mem_filter.mp hx).2)
      _ ≤ slots.length := slot_bound W slots takes
        (fun q x hx y hy => dis q x (wv hx) y (wv hy))
  have cover : (V.filter fun x => free x = true).card + W.card = V.card :=
    card_filter_add_card_filter_not (fun x => free x = true)
  have small := card_le_card (filter_subset_filter (fun x => free x = true) sub)
  omega

end ON05
