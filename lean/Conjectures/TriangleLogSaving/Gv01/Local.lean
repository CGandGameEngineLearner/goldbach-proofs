import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GV01
open Finset

private lemma split_conv (x y : ℕ → ℕ) {d t : ℕ} (ht : t < d) :
    (∑ j ∈ range (d+t+1), x j * y (d+t-j)) =
    (∑ j ∈ range (t+1), (x j * y (d+(t-j)) + y j * x (d+(t-j)))) +
    ∑ j ∈ range (d-(t+1)), x (t+1+j) * y (d+t-(t+1+j)) := by
  have h0 (f : ℕ → ℕ) : (∑ j ∈ range d, f j) = (∑ j ∈ range (t+1), f j) +
      ∑ j ∈ range (d-(t+1)), f (t+1+j) := by
    rw [← sum_range_add, Nat.add_sub_of_le ht]
  rw [Nat.add_assoc, sum_range_add, h0, sum_add_distrib, add_right_comm]
  congr 1
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show d+t-j=d+(t-j) by omega]
  · rw [← sum_range_reflect (fun j => y j * x (d+(t-j))) (t+1)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show t+1-1-j = t-j by omega, show t-(t-j)=j by omega,
      show d+t-(d+j)=t-j by omega, mul_comm]

lemma local_conv {x y a b : ℕ → ℕ} {d t : ℕ}
    (hpre : ∀ i < d, a i = x i ∧ b i = y i) (ht : t < d)
    (he : (∑ j ∈ range (d+t+1), x j * y (d+t-j)) =
      ∑ j ∈ range (d+t+1), a j * b (d+t-j)) :
    (∑ j ∈ range (t+1), (x j * y (d+(t-j)) + y j * x (d+(t-j)))) =
      ∑ j ∈ range (t+1), (x j * b (d+(t-j)) + y j * a (d+(t-j))) := by
  rw [split_conv x y ht, split_conv a b ht] at he
  have hm : (∑ j ∈ range (d-(t+1)), a (t+1+j) * b (d+t-(t+1+j))) =
      ∑ j ∈ range (d-(t+1)), x (t+1+j) * y (d+t-(t+1+j)) := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [(hpre (t+1+j) (by omega)).1, (hpre (d+t-(t+1+j)) (by omega)).2]
  rw [hm] at he
  refine (Nat.add_right_cancel he).trans (sum_congr rfl fun j hj => ?_)
  obtain ⟨h1,h2⟩ := hpre j (lt_of_lt_of_le (mem_range.mp hj) ht)
  rw [h1,h2]

end GV01
