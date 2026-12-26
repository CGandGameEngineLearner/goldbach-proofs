import Conjectures.TriangleLogSaving.Ra01.Convolve

namespace RAOne.Table
open Finset Ra05Graph Ra05Data
variable {n k : ℕ}

lemma inner_switch (z : Fin n) (hk : 1 ≤ k) (f : Finset (Fin n) → Fin n → Fin n → ℕ) :
    ∑ C ∈ eligible z k, ∑ i ∈ C, ∑ j ∈ univ \ C, f C i j =
    ∑ i, ∑ j, if i = j ∨ i = z then 0 else
      ∑ S ∈ (residual z i j).powersetCard (k-1), f (insert i S) i j := by
  have hl C : ∑ i ∈ C, ∑ j ∈ univ \ C, f C i j =
      ∑ i, ∑ j, if i ∈ C ∧ j ∉ C then f C i j else 0 := by
    rw [← sum_filter_of_ne (p := fun i => i ∈ C) (s := univ)
      (f := fun i => ∑ j, if i ∈ C ∧ j ∉ C then f C i j else 0) (by
        intro i _ h
        by_contra hi
        simp [hi] at h)]
    rw [show univ.filter (fun i => i ∈ C) = C by ext; simp]
    refine sum_congr rfl fun i hi => ?_
    simp_rw [hi, true_and]
    rw [← sum_filter]
    congr 1
    ext; simp
  simp_rw [hl]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  split
  next h =>
    apply sum_eq_zero
    intro C hC
    obtain ⟨he,hi,hj⟩ := mem_filter.mp hC
    have hz := (mem_eligible.mp he).1
    rcases h with rfl|rfl <;> contradiction
  next h =>
    obtain ⟨hij,hiz⟩ := not_or.mp h
    refine sum_bij' (fun C _ => C.erase i) (fun S _ => insert i S) ?_ ?_ ?_ ?_ ?_
    · intro C hC
      obtain ⟨he,hi,hj⟩ := mem_filter.mp hC
      obtain ⟨hz,hc⟩ := mem_eligible.mp he
      rw [mem_residual, card_erase_of_mem hi, hc]
      simp [hz,hj]
    · intro S hS
      obtain ⟨hz,hi,hj,hc⟩ := mem_residual.mp hS
      rw [mem_filter, mem_eligible, card_insert_of_notMem hi, hc, Nat.sub_add_cancel hk]
      simp [hz,hj,Ne.symm hiz,Ne.symm hij]
    · intro C hC
      exact insert_erase (mem_filter.mp hC).2.1
    · intro S hS
      exact erase_insert (mem_residual.mp hS).2.1
    · intro C hC
      rw [insert_erase (mem_filter.mp hC).2.1]

def nbr (G : Fin n → Fin n → Bool) (i : Fin n) := univ.filter fun a => G i a
def common (G : Fin n → Fin n → Bool) (C : Finset (Fin n)) (i j : Fin n) :=
  (C ∩ nbr G i ∩ nbr G j).card

lemma hit_eq (G : Fin n → Fin n → Bool) (C : Finset (Fin n)) (i : Fin n) :
    dW G C i = (C ∩ nbr G i).card := by
  unfold dW
  congr 1
  ext
  simp [nbr]

lemma outside_eq (G : Fin n → Fin n → Bool) (C : Finset (Fin n)) (i : Fin n) :
    dW G (univ \ C) i = (nbr G i).card - (C ∩ nbr G i).card := by
  have h := card_inter_add_card_sdiff (nbr G i) C
  rw [hit_eq, show (univ \ C) ∩ nbr G i = nbr G i \ C by ext; simp [and_comm]]
  rw [inter_comm] at h
  omega

lemma pop_mask (n u : ℕ) : popMask n u = (univ.filter fun i : Fin n => u.testBit i.val).card := by
  rw [popMask_eq, sum_boole, Nat.cast_id]

lemma banned_eq (z i j a : Fin n) :
    (banned z.val i.val j.val).testBit a.val = true ↔ a ∈ ({z,i,j} : Finset (Fin n)) := by
  simp only [banned, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    Fin.val_inj, mem_insert, mem_singleton]
  grind

lemma remaining (z i j : Fin n) :
    n - popMask n (banned z.val i.val j.val) = (residual z i j).card := by
  rw [pop_mask, residual, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  congr 2
  ext
  simp [banned_eq]

lemma bits_eq (z i j : Fin n) (u : ℕ) :
    bits n (banned z.val i.val j.val) u =
      ((residual z i j) ∩ univ.filter (fun a : Fin n => u.testBit a.val)).card := by
  rw [bits, pop_mask]
  congr 1
  ext a
  have h := banned_eq z i j a
  simp only [residual, mem_inter, mem_sdiff, mem_univ, mem_filter, true_and,
    removeBits, Nat.testBit_xor, Nat.testBit_and]
  rw [← h]
  cases u.testBit a.val <;> cases (banned z.val i.val j.val).testBit a.val <;> decide

lemma bits2_eq (M : List ℕ) (z i j : Fin n) :
    bits n (banned z.val i.val j.val) (M.getD i.val 0 &&& M.getD j.val 0) =
      (residual z i j ∩ nbr (gFn M n) i ∩ nbr (gFn M n) j).card := by
  rw [bits_eq]
  congr 1
  ext a
  simp [nbr, gFn, Nat.testBit_and]

end RAOne.Table
