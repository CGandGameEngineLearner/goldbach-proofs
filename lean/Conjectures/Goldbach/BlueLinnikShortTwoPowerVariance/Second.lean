import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Basic

namespace Linnik2.Short
open Finset
open scoped BigOperators Classical

/- For the larger shift i, the terms with m ≤ i vanish. On the remaining
   domain, p = m - i is injective and p + (i - j) = m - j. -/
private lemma ordered_corr (N i j : ℕ) (hji : j ≤ i) :
    (∑ m ∈ domain N, w (m-i) * w (m-j)) ≤ corr N (i-j) := by
  let T := (domain N).filter (fun m => i < m)
  let f := fun p => w p * w (p + (i-j))
  have inj : Set.InjOn (fun m => m-i) T := by
    intro a ha b hb hab
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    dsimp only at hab
    omega
  have sub : T.image (fun m => m-i) ⊆ Icc 1 (N-(i-j)) := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨hm',hi⟩ := mem_filter.mp hm
    have hn := (mem_Ico.mp (mem_filter.mp hm').1).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ m ∈ T, f (m-i) := by
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hi : i < m
      · rw [ite_eq_left hi]
        unfold f
        rw [show m-i+(i-j) = m-j by omega]
      rw [ite_eq_right hi, Nat.sub_eq_zero_of_le (not_lt.mp hi)]
      simp [w]
    _ = ∑ p ∈ T.image (fun m => m-i), f p := (sum_image inj).symm
    _ ≤ ∑ p ∈ Icc 1 (N-(i-j)), f p :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg (w_nonneg _) (w_nonneg _)
    _ = _ := rfl

private lemma pair_corr (N : ℕ) (d : ℕ × ℕ) :
    (∑ m ∈ domain N, w (m-d.1) * w (m-d.2)) ≤ corr N (diff d) := by
  rcases le_total d.2 d.1 with h | h
  · rw [diff, Nat.sub_eq_zero_of_le h, add_zero]
    exact ordered_corr N d.1 d.2 h
  rw [diff, Nat.sub_eq_zero_of_le h, zero_add]
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans_le (ordered_corr N d.2 d.1 h)

theorem second_le (N l : ℕ) (hp : 0 < (shifts l).card) :
    (∑ m ∈ domain N, (avg l m)^2) ≤
      ((shifts l).card * corr N 0 + ∑ d ∈ pairs l, corr N (diff d)) /
        ((shifts l).card:ℝ)^2 := by
  have hn : 0 < ((shifts l).card:ℝ) := Nat.cast_pos.mpr hp
  have hoff : pairs l = (shifts l).offDiag := by
    ext d
    simp [pairs,and_assoc]
  simp only [avg,div_pow,←sum_div]
  refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hn).le
  calc
    _ = ∑ d ∈ shifts l ×ˢ shifts l, ∑ m ∈ domain N,
        w (m-d.1) * w (m-d.2) := by
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sq,sum_product,sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum ..
    _ ≤ ∑ d ∈ shifts l ×ˢ shifts l, corr N (diff d) :=
      sum_le_sum fun d _ => pair_corr N d
    _ = _ := by
      rw [←diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag, hoff]
      simp [diff,nsmul_eq_mul]

end Linnik2.Short
