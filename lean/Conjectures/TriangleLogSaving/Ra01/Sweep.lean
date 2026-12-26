import Conjectures.TriangleLogSaving.Ra01.Switch

namespace RAOne.Table
open Finset Ra05Graph Ra05Data
variable {n k : ℕ}

def energyWord (G : Fin n → Fin n → Bool) (k : ℕ) (C : Finset (Fin n)) (i j : Fin n) :=
  mark true (common G C i j) * word ((k+1)*dW G C i + dW G C j)

def bit (b : Bool) : ℕ := if b then 1 else 0
def mixedWord (G : Fin n → Fin n → Bool) (k : ℕ) (C : Finset (Fin n)) (i j : Fin n) :=
  (1 + base * bit (G i j)) * word ((k+1)*dW G (univ \ C) i + dW G C j)

lemma hits (M : List ℕ) (z i j a : Fin n) :
    bits n (banned z.val i.val j.val) (M.getD a.val 0) =
    (residual z i j ∩ nbr (gFn M n) a).card := by
  rw [bits_eq]; rfl

lemma sweep_eq (M : List ℕ) (k : ℕ) (z : Fin n) (o : Bool) :
    sweep M n k z.val o n =
    ∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ range (if o then k+1 else k),
      pairTerm M n k z.val o i.val x j.val *
      word ((k+1) * (if o then x else popMask n (M.getD i.val 0)-x)) := by
  rw [sweep, fold_fin]
  refine sum_congr rfl fun i _ => ?_
  rw [wholeRow, fold_range, sum_comm (s := univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [fold_fin, sum_mul]

theorem outer_eq (M : List ℕ) (k : ℕ) (z : Fin n) :
    sweep M n k z.val true n = ∑ C ∈ eligible z k,
      ∑ i ∈ univ \ C, ∑ j ∈ univ \ C, energyWord (gFn M n) k C i j := by
  rw [sweep_eq, outer_switch]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pairTerm, ↓reduceIte, remaining, hits, bits2_eq]
  rw [← convolution_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [energyWord, common, hit_eq, hit_eq, word_add]
  ring

lemma insert_hit (G : Fin n → Fin n → Bool) {i : Fin n} {C : Finset (Fin n)} (hi : i ∉ C)
    (j : Fin n) : dW G (insert i C) j = (C ∩ nbr G j).card + bit (G j i) := by
  rw [hit_eq]
  by_cases he : G j i = true
  · rw [show insert i C ∩ nbr G j = insert i (C ∩ nbr G j) by
      ext a; by_cases ha : a = i <;> simp [nbr, ha, he],
      card_insert_of_notMem (by simp [hi])]
    simp [bit, he]
  · rw [show insert i C ∩ nbr G j = (C ∩ nbr G j) by
      ext a; by_cases ha : a = i <;> simp [nbr, ha, he]]
    simp [bit, he]

theorem inner_eq (M : List ℕ) (z : Fin n) (hk : 1 ≤ k)
    (irr : ∀ i, gFn M n i i = false)
    (sym : ∀ i j, gFn M n i j = gFn M n j i) :
    sweep M n k z.val false n = ∑ C ∈ eligible z k,
      ∑ i ∈ C, ∑ j ∈ univ \ C, mixedWord (gFn M n) k C i j := by
  rw [sweep_eq, inner_switch z hk]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pairTerm, Bool.false_eq_true, ↓reduceIte, remaining, hits, bits2_eq,
    Bool.or_eq_true, beq_iff_eq, Fin.val_inj]
  split
  next h => simp
  next h =>
    have hd : popMask n (M.getD i.val 0) = (nbr (gFn M n) i).card := by rw [pop_mask]; rfl
    rw [hd]
    let F := fun x => (if (gFn M n i j) then word 1 * (1+base) else 1) *
      word ((k+1) * ((nbr (gFn M n) i).card - x))
    have eq := convolution_sum (residual z i j) (nbr (gFn M n) i) (nbr (gFn M n) j)
      (k-1) false F
    rw [Nat.sub_add_cancel hk] at eq
    simp_rw [mul_assoc]
    refine eq.symm.trans (sum_congr rfl fun S hS => ?_)
    have hi := (mem_residual.mp hS).2.1
    rw [mixedWord, outside_eq, ← hit_eq _ (insert i S), insert_hit _ hi, insert_hit _ hi,
      irr, sym j i, word_add, word_add]
    dsimp only [F]
    cases hG : gFn M n i j <;> simp [bit, mark, word] <;> ring

end RAOne.Table
