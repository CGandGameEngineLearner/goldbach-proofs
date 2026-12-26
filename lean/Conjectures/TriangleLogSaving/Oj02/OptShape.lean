import Conjectures.TriangleLogSaving.Oj02.OptCore

namespace OJ.Opt
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem checked : ∀ j ∈ [30,175], (choices j).Nodup ∧
    ∀ n ∈ choices j, n < 2 ^ 171 ∧ bitsView n ⊆ X ∧ (bitsView n).card = 3 := by
  decide +kernel

theorem shape (i : ℕ) : (choices i).Nodup ∧
    ∀ n ∈ choices i, n < 2 ^ 171 ∧ bitsView n ⊆ X ∧ (bitsView n).card = 3 := by
  rw [← base_choices i]
  exact checked _ (base_mem i)

theorem distinct (i : ℕ) : ((choices i).map bitsView).Nodup := by
  apply (shape i).1.map_on
  intro a ha b hb hab
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x ∈ D
  · have he : a.testBit x = true ↔ b.testBit x = true := by
      rw [view_eq a x hx, view_eq b x hx, hab]
    exact Bool.eq_iff_iff.mpr he
  · have hh : 171 ≤ x := Nat.le_of_not_lt (fun h => hx (mem_range.mpr h))
    have hp : 2^171 ≤ (2:ℕ)^x := Nat.pow_le_pow_right (by decide) hh
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ((shape i).2 a ha).1 hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ((shape i).2 b hb).1 hp)]
end OJ.Opt
