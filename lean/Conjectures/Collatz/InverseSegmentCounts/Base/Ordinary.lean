import Conjectures.Collatz.InverseSegmentCounts.Base.End

namespace IEB
variable {k n L z : ℕ}

theorem ordinary_bound (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ n) (hz : z % 3 ≠ 0) :
    |(scaled k n z:ℝ) - (n.choose k:ℝ)| ≤ 13 * ((k:ℝ)/n) * (n.choose k:ℝ) := by
  by_cases ht : 2 ≤ k
  · have hw := interval_bound hk hl hc hn hz (fun d hd => major hl (hd.le.trans hc))
      (Nat.zero_le (k-1)) (Nat.sub_le _ _)
      (by positivity : 0 ≤ 3*((k:ℝ)/n)) (fun _ _ _ => le_rfl)
    have he : flux n k z 0 = (n.choose k:ℝ) := by simp [flux,MX.F]
    rw [he,flux,show k-(k-1) = 1 by omega] at hw
    have hx : 0 ≤ (k:ℝ)/n := by positivity
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ratio_small hk hl hn).2 hx)
      (Nat.cast_nonneg (α:=ℝ) (n.choose k))
    refine (abs_sub_le _ (MX.F (k-1) 1 n z:ℝ) _).trans ?_
    linarith only [hw,hs,show 0 ≤ ((k:ℝ)/n)*(n.choose k:ℝ) by positivity,final_term ht hl hc hn hz]
  · obtain rfl : k = 1 := by omega
    have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
    have hd : |delta 0 n z| ≤ 1 := by rw [delta_zero _ _ hz];split_ifs <;> decide
    simp only [delta,MX.F,Nat.choose_one_right] at hd
    rw [Nat.choose_one_right,mul_assoc, Nat.cast_one,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    have hb : |(scaled 1 n z:ℝ) - n| ≤ 1 := by exact_mod_cast hd
    linarith
end IEB
