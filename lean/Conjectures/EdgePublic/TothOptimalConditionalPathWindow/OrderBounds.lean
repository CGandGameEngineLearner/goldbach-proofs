import Mathlib

namespace TothOCW

lemma sum_mono_pair {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α]
    {a b c d : α} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by
  gcongr

lemma remove_first_term (x y : ℝ) : x + y - x = y := by ring

end TothOCW
