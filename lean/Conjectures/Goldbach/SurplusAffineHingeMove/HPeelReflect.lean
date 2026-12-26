import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelBasis
namespace NianAffineMove.Peel
noncomputable section
open Finset
variable {N p : ℕ} {P : Finset ℕ}

lemma reflect (N : ℕ) (P : Finset ℕ) (z : ℝ) :
    left N P z = (-1:ℝ)^P.card * right N P (wt N P - z) := by
  induction P using Finset.induction_on generalizing z with
  | empty => simp [wt]
  | @insert p P hp ih =>
    have he : wt N (insert p P) = u N p + wt N P := sum_insert hp
    rw [left_insert N hp, ih, ih, he, right_insert N hp, card_insert_of_notMem hp,
      pow_succ, show u N p + wt N P - z - u N p = wt N P - z by ring,
      show wt N P - (z - u N p) = u N p + wt N P - z by ring]
    ring

lemma swing_reflect (N : ℕ) (P : Finset ℕ) (b : Bool) (h z : ℝ) :
    swing b h (left N P) z = swing b (-h) (right N P) (wt N P - z) := by
  cases b
  · simp [swing,reflect,abs_mul,abs_pow]
  · simp only [swing,ite_true,reflect,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul,sub_add_eq_sub_sub,← sub_eq_add_neg]

lemma reverse_reflect (N : ℕ) (P : Finset ℕ) (b : Bool) (h z : ℝ) :
    swing b h (right N P) z = swing b (-h) (left N P) (wt N P - z) := by
  rw [swing_reflect,neg_neg,sub_sub_cancel]

lemma constant_diff (N : ℕ) (hP : P.Nonempty) (x y : ℝ) :
    right N P x - left N P x = right N P y - left N P y := by
  induction P using Finset.induction_on generalizing x y with
  | empty => exact (not_nonempty_empty hP).elim
  | @insert p P hp ih =>
    rw [right_insert N hp, left_insert N hp, right_insert N hp, left_insert N hp]
    rcases P.eq_empty_or_nonempty with h|h
    · subst P
      simp only [right_empty,left_empty]
      have aux (a : ℝ) : max 0 a - max 0 (-a) = a := by
        rcases le_total 0 a with h|h
        · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
        · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
      linarith only [aux x,aux y,aux (x - u N p),aux (y - u N p)]
    · linarith only [ih h x (x - u N p), ih h y (y - u N p)]

lemma right_left (N : ℕ) (hc : 2 ≤ P.card) : right N P = left N P := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
  have hQ : (P.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp]; omega)
  funext z
  rw [← insert_erase hp, right_insert N (notMem_erase _ _), left_insert N (notMem_erase _ _)]
  linarith only [constant_diff N hQ z (z - u N p)]

lemma left_vanish (hL : 0 < Real.log N) {z : ℝ} (hz : wt N P ≤ z) :
    left N P z = 0 := by
  unfold left diff
  refine sum_eq_zero fun T hT => ?_
  have he := (wt_mono hL (mem_powerset.mp hT)).trans hz
  simp only [max_eq_left (by linarith : -(z - wt N T) ≤ 0),mul_zero]

lemma left_lip (N : ℕ) (P : Finset ℕ) (z t : ℝ) :
    |left N P z - left N P t| ≤ 2^P.card * |z - t| := by
  induction P using Finset.induction_on generalizing z t with
  | empty =>
    simpa only [left_empty,card_empty,pow_zero,one_mul,neg_sub_neg,abs_sub_comm t z,max_comm (0:ℝ)]
      using abs_max_sub_max_le_abs (-z) (-t) 0
  | @insert p P hp ih =>
    rw [left_insert N hp,left_insert N hp,sub_sub_sub_comm,card_insert_of_notMem hp,pow_succ]
    have hi := ih (z-u N p) (t-u N p)
    rw [sub_sub_sub_cancel_right] at hi
    exact (abs_sub _ _).trans ((add_le_add (ih z t) hi).trans_eq (by ring))

end
end NianAffineMove.Peel
