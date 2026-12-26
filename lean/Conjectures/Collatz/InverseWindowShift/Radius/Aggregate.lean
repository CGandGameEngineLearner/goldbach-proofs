import Conjectures.Collatz.InverseWindowShift.Radius.Layer

namespace IRAD
open Finset Branch26 IEB

private theorem geometric {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) (k : ℕ) :
    ∑ r ∈ Icc 1 k, x^r ≤ 2*x := by
  have h : (∑ r ∈ Icc 1 k, x^r) * (1-x) = x - x^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega),add_mul,ih,pow_succ _ (k+1)]
      ring
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ ∑ r ∈ Icc 1 k, x^r from
    sum_nonneg fun _ _ => by positivity)
  linarith only [hm,h,show 0 ≤ x^(k+1) by positivity]

variable {k l j L z : ℕ}

theorem total_price (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ l) (z : ℕ) :
    (q k:ℝ)*((∑ r ∈ Icc 1 k, (dense k l z r).card:ℕ):ℝ) ≤
      48*((k:ℝ)/l)*(l.choose k:ℝ) := by
  rw [Nat.cast_sum,mul_sum]
  refine (sum_le_sum (s:=Icc 1 k) fun r hr =>
    dense_price hk hl hc hn (mem_Icc.mp hr).2 z).trans ?_
  rw [← sum_mul,← mul_sum]
  have he := geometric (x:=12*((k:ℝ)/l)) (by positivity)
    (by linarith only [(ratio_small hk hl hn).2]) k
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

theorem choose_delta (hk : 0 < k) (hkl : k ≤ l) (hj : l ≤ j) (hu : j ≤ l+1) :
    (j.choose k:ℝ) - (l.choose k:ℝ) ≤ (k:ℝ)/j * (j.choose k:ℝ) := by
  obtain rfl | rfl : j = l ∨ j = l+1 := by omega
  · rw [sub_self]
    positivity
  have he := choose_shift (show 1 ≤ k by omega) (show k ≤ l+1 by omega)
  have hh := Nat.choose_succ_succ' l (k-1)
  rw [Nat.sub_add_cancel hk] at hh
  rw [Nat.add_sub_cancel,pow_one] at he
  have hd : ((l+1).choose k:ℝ) = (l.choose (k-1):ℝ) + (l.choose k:ℝ) := by
    exact_mod_cast hh
  linarith only [hd,he]

theorem choose_step (hk : 0 < k) (hl : 4 ≤ L) (hn : 3^(L+4)*k ≤ l)
    (hj : l ≤ j) (hu : j ≤ l+1) :
    (k:ℝ)/j * (j.choose k:ℝ) ≤ 2*((k:ℝ)/l)*(l.choose k:ℝ) := by
  have hkl : k ≤ l := (Nat.le_mul_of_pos_left _ (by positivity)).trans hn
  have hd := choose_delta hk hkl hj hu
  have hp : 0 < (l:ℝ) := by exact_mod_cast (hk.trans_le hkl)
  have hx : (k:ℝ)/j ≤ (k:ℝ)/l :=
    div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast hj)
  have he := mul_le_mul_of_nonneg_right ((ratio_small hk hl (hn.trans hj)).2)
    (Nat.cast_nonneg (α:=ℝ) (j.choose k))
  have hh : (j.choose k:ℝ) ≤ 2*(l.choose k:ℝ) := by
    linarith only [hd,he,Nat.cast_nonneg (α:=ℝ) (j.choose k)]
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul hx hh (by positivity) (by positivity)

end IRAD
