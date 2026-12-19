module

public import EHP.SliceRolle
public import EHP.RealRootCountStability

@[expose] public section

noncomputable section

open Polynomial

namespace EHP

theorem binomial_real_root_negative (a b : ℝ) (j : ℕ) (hab : 0 < a * b)
    (x : ℝ) (hx : (C a * X ^ j + C b).eval x = 0) : x < 0 := by
  have hdiv : 0 < b / a := by
    rcases mul_pos_iff.mp hab with h | h
    · exact div_pos h.2 h.1
    · exact div_pos_of_neg_of_neg h.2 h.1
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have hxpow : x ^ j = -b / a := by
    apply (eq_div_iff ha).mpr
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    nlinarith [hx]
  by_contra hn
  have hpow := pow_nonneg (le_of_not_gt hn) j
  rw [hxpow, neg_div] at hpow
  linarith

theorem binomial_real_roots_card_le_one (a b : ℝ) (j : ℕ) (hj : 0 < j)
    (hab : 0 < a * b) : (C a * X ^ j + C b).roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
  have hy0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)
  have hxneg := binomial_real_root_negative a b j hab x hx0
  have hyneg := binomial_real_root_negative a b j hab y hy0
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have he : x ^ j = y ^ j := by
    apply mul_left_cancel₀ ha
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx0 hy0
    linarith
  have habs : |x| = |y| := (pow_left_inj₀ (abs_nonneg x) (abs_nonneg y) hj.ne').mp (by
    rw [← abs_pow, ← abs_pow, he])
  rw [abs_of_neg hxneg, abs_of_neg hyneg] at habs
  linarith

theorem binomial_real_roots_simple (a b : ℝ) (j : ℕ) (hj : 0 < j)
    (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ)
    (hx : (C a * X ^ j + C b).eval x = 0) :
    (C a * X ^ j + C b).derivative.eval x ≠ 0 := by
  have hxne : x ≠ 0 := by
    intro he
    simp only [he, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      zero_pow hj.ne', mul_zero, zero_add] at hx
    exact hb hx
  simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_C,
    add_zero, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero ha (mul_ne_zero (Nat.cast_ne_zero.mpr hj.ne') (pow_ne_zero _ hxne))

end EHP
