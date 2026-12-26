import Conjectures.Goldbach.SurplusAffineHingeMove.HDefs
import Mathlib.Data.Nat.Squarefree

namespace NianAffineMove
open Finset
noncomputable section

theorem oddEuler_factor {p : ℕ} (hp : 2 < p) : 1 ≤ ((p:ℝ)-1)/((p:ℝ)-2) := by
  have ht : (2:ℝ) < p := by exact_mod_cast hp
  exact (one_le_div (by linarith)).mpr (by linarith)

theorem oddEuler_one_le (m : ℕ) : 1 ≤ oddEuler m :=
  one_le_prod₀ fun _ hp => oddEuler_factor (mem_filter.mp hp).2

theorem oddEuler_positive (m : ℕ) : 0 < oddEuler m :=
  zero_lt_one.trans_le (oddEuler_one_le m)

theorem oddEuler_mul (m n : ℕ) : oddEuler (m*n) ≤ oddEuler m * oddEuler n := by
  by_cases hm : m = 0
  · subst m
    simpa [oddEuler] using oddEuler_one_le n
  by_cases hn : n = 0
  · subst n
    simpa [oddEuler] using oddEuler_one_le m
  unfold oddEuler
  rw [Nat.primeFactors_mul hm hn,filter_union,← prod_union_inter]
  refine le_mul_of_one_le_right (prod_nonneg fun p hp => ?_) (one_le_prod₀ fun _ hp => ?_)
  · have hp' : 2 < p := by
      rcases mem_union.mp hp with h|h <;> exact (mem_filter.mp h).2
    exact zero_le_one.trans (oddEuler_factor hp')
  · exact oddEuler_factor (mem_filter.mp (mem_inter.mp hp).1).2

theorem oddEuler_prime_le {p : ℕ} (hp : p.Prime) : oddEuler p ≤ 2 := by
  unfold oddEuler
  rw [hp.primeFactors]
  by_cases h : 2 < p
  · have ht : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    simp only [filter_singleton,h,ite_true,prod_singleton]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  · simp only [filter_singleton,h,ite_false,prod_empty]
    norm_num

theorem swing_nonneg (b : Bool) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : 0 ≤ swing b h f x := by
  unfold swing
  split <;> exact abs_nonneg _

theorem sum_abs_moebius (m : ℕ) :
    ∑ d ∈ m.divisors, |(ArithmeticFunction.moebius d : ℝ)| ≤ (2:ℝ)^m.primeFactors.card := by
  let T := m.divisors.filter Squarefree
  have hc : T.card ≤ m.primeFactors.powerset.card := by
    refine card_le_card_of_injOn Nat.primeFactors ?_ ?_
    · intro x hx
      have hd := Nat.mem_divisors.mp (mem_filter.mp hx).1
      exact mem_powerset.mpr (Nat.primeFactors_mono hd.1 hd.2)
    · intro x hx y hy he
      have hx' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hx).2
      have hy' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hy).2
      exact hx'.symm.trans ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) he).trans hy')
  rw [card_powerset] at hc
  have hv (x : ℕ) : |(ArithmeticFunction.moebius x : ℝ)| = if Squarefree x then 1 else 0 := by
    split
    · rename_i h
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree h
    · rename_i h
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  simp_rw [hv]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem G_lip (N m : ℕ) (x y : ℝ) :
    |G N m x - G N m y| ≤ (2:ℝ)^m.primeFactors.card * |x-y| := by
  unfold G
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (sum_abs_moebius m) (abs_nonneg (x-y)))
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm y x,max_comm (0:ℝ)] using
      abs_max_sub_max_le_abs (u N d-x) (u N d-y) 0

theorem swing_G_lip (b : Bool) (h : ℝ) (N m : ℕ) (x y : ℝ) :
    |swing b h (G N m) x - swing b h (G N m) y| ≤ 2*(2:ℝ)^m.primeFactors.card * |x-y| := by
  unfold swing
  split
  · apply (abs_abs_sub_abs_le _ _).trans
    rw [sub_sub_sub_comm]
    have g := G_lip N m (x+h) (y+h)
    rw [add_sub_add_right_eq_sub] at g
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := (add_le_add (G_lip N m x y) g).trans_eq (by ring)
  · exact (abs_abs_sub_abs_le _ _).trans ((G_lip N m x y).trans
      (by nlinarith [show 0 ≤ (2:ℝ)^m.primeFactors.card * |x-y| by positivity]))

theorem swing_G_cont (b : Bool) (h : ℝ) (N m : ℕ) : Continuous (swing b h (G N m)) := by
  let K : NNReal := ⟨2*(2:ℝ)^m.primeFactors.card,by positivity⟩
  suffices hy : LipschitzWith K (swing b h (G N m)) from hy.continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,Real.dist_eq]
  exact swing_G_lip b h N m x y

end
end NianAffineMove
