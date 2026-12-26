import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U75
-- SPDX-License-Identifier: Apache-2.0

/- Sum Redwood's integral upper bounds on the full set of small odd
squarefree moduli, including those divisible by three. Nonnegativity
then gives a uniform bound for any subset. -/
namespace Linnik2.Short
open Finset GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier
open scoped BigOperators Classical

set_option maxHeartbeats 2000000 in
private theorem quartic_count : Sumac.test Redwood.grain = 1054710523766 := by
  decide +kernel

private theorem quartic_small {S : Finset ℕ}
    (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (hl : ∀ q ∈ S, q < 16384) :
    ∑ q ∈ S, tailMoment q 2 ≤ 1.054710523766 := by
  have hg (q : ℕ) (hq : q ∈ S) : good q = true :=
    (good_iff q).mpr ⟨hl q hq,h q hq⟩
  have hs : S ⊆ oddSquarefreeDenominators 16383 := by
    rw [head_eq]
    exact fun q hq => mem_filter.mpr ⟨mem_range.mpr (hl q hq),hg q hq⟩
  have hu : ∑ q ∈ S, Redwood.grain q ≤ Sumac.test Redwood.grain := by
    rw [Sumac.test_eq]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  rw [quartic_count] at hu
  refine (sum_le_sum (s:=S) fun q hq => Redwood.grain_bound (hg q hq)).trans ?_
  rw [←sum_div,←Nat.cast_sum]
  refine (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hu) (by norm_num)).trans ?_
  norm_num

theorem quartic_sharp {S : Finset ℕ} (h : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    ∑ q ∈ S, tailMoment q 2 ≤ 1.055153753766 := by
  rw [←sum_filter_add_sum_filter_not S (· < 16384)]
  exact (add_le_add
    (quartic_small (fun q hq => h q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2))
    (Redwood.large_fourth (fun q hq => h q (mem_filter.mp hq).1)
      (fun _ hq => Nat.le_of_not_lt (mem_filter.mp hq).2))).trans (by norm_num)

end Linnik2.Short
