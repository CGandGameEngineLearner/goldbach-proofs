import Conjectures.TriangleLogSaving.Nx05.NxData
namespace NXF
open Finset

variable {c : ℝ} {w v : ℕ → ℝ} {i j : ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma linear {S : Finset ℕ} (s : S ⊆ D) (f : ℕ → ℝ) :
    lin S f = (∑ x ∈ D, f x) - 2 * ∑ x ∈ S, f x := by
  have e : D.filter (· ∈ S) = S := by
    ext x
    simp only [mem_filter, and_iff_right_of_imp (fun h => s h)]
  unfold lin
  conv_rhs => rw [← e,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma lowPair (s : R i ⊆ D) (t : R j ⊆ D) (b : box c w) :
    2*((171:ℝ) - (R i ∪ R j).card - c*(R i ∩ R j).card) ≤
      lin (R i) w + lin (R j) w := by
  rw [linear s, linear t]
  have a : (↑(D \ (R i ∪ R j)).card : ℝ) ≤ ∑ x ∈ D \ (R i ∪ R j), w x := by
    simpa using (sum_le_sum (s:=D \ (R i ∪ R j)) (fun x hx => (b x (mem_sdiff.mp hx).1).1))
  have k : (∑ x ∈ R i ∩ R j, w x) ≤ (↑(R i ∩ R j).card : ℝ)*c := by
    simpa using (sum_le_sum (s:=R i ∩ R j) (fun x hx => (b x (s (mem_inter.mp hx).1)).2))
  have u := union_subset s t
  have e : (↑(D \ (R i ∪ R j)).card : ℝ) + (R i ∪ R j).card = 171 := by
    exact_mod_cast ((card_sdiff_add_card_eq_card u).trans (by simp [D] : D.card = 171))
  rw [sum_sdiff_eq_sub u] at a
  have add : (∑ x ∈ R i ∪ R j, w x) + (∑ x ∈ R i ∩ R j, w x) =
      (∑ x ∈ R i, w x) + (∑ x ∈ R j, w x) := sum_union_inter
  linarith only [add,k,a,e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma diffFlip (a : same w v) (h : i ∈ flip w v) : lin (R i) w + lin (R i) v = 0 := by
  obtain ⟨iI,ne⟩ := mem_filter.mp h
  exact (mul_eq_zero.mp (show (lin (R i) w - lin (R i) v) * (lin (R i) w + lin (R i) v) = 0 by
    rw [mul_comm,←sq_sub_sq, a _ iI, sub_self])).resolve_left (sub_ne_zero.mpr ne)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma nested (t : R j ⊆ D) (u : R i ⊂ R j) (b : box c w) :
    lin (R j) w < lin (R i) w := by
  rw [linear t,linear (u.1.trans t)]
  have p : 0 < ∑ x ∈ R j \ R i, w x := by
    refine sum_pos (fun x hx => lt_of_lt_of_le (by norm_num) (b x (t (mem_sdiff.mp hx).1)).1) ?_
    exact sdiff_nonempty.mpr u.2
  rw [sum_sdiff_eq_sub u.1] at p
  linarith
end NXF
