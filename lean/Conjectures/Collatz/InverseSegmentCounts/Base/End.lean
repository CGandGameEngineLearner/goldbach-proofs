import Conjectures.Collatz.InverseSegmentCounts.Base.Last
import Conjectures.Collatz.InverseSegmentCounts.Base.Mixed

namespace IEB
open Finset

theorem short_delta (k n z : ℕ) (hn : n < 2) : delta (k+1) n z = 0 := by
  induction k generalizing n z with
  | zero =>
    rw [delta_one]
    interval_cases n <;> simp [blip]
  | succ k ih =>
    rw [delta_step]
    rw [sum_eq_zero (fun i hi => by rw [ih _ _ (by omega)];simp),mul_zero]

theorem tail_weight (k n z : ℕ) :
    |delta (k+1) n z| ≤ 3 * MX.F k 0 (n-2) z := by
  induction k generalizing n z with
  | zero =>
    rw [delta_one,abs_mul,MX.F,Nat.choose_zero_right,Nat.cast_one]
    exact mul_le_mul (le_of_eq (by norm_num)) (blip_bound n _ _ (by omega) (by omega))
      (abs_nonneg _) (by norm_num)
  | succ k ih =>
    rw [delta_step,MX.F,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
    refine mul_le_mul_of_nonneg_left ?_ (by decide)
    rw [← sum_subset (range_mono (Nat.sub_le n 2)) (by
      intro i hi he
      rw [mem_range] at hi
      rw [mem_range] at he
      rw [short_delta _ _ _ (by omega)]
      simp),mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i hi => ?_))
    split
    · rw [show n-2-(i+1) = n-(i+1)-2 by omega]
      exact ih _ _
    · simp

variable {n k L z : ℕ}

theorem final_term (hk : 2 ≤ k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ n) (hz : z % 3 ≠ 0) :
    |(scaled k n z:ℝ) - (MX.F (k-1) 1 n z:ℝ)| ≤
      6 * ((k:ℝ)/n)^2 * (n.choose k:ℝ) := by
  have h := tail_weight (k-2) n z
  unfold delta at h
  rw [show k-2+1+1 = k by omega,show k-2+1 = k-1 by omega] at h
  have h' : |(scaled k n z:ℝ) - (MX.F (k-1) 1 n z:ℝ)| ≤
      3 * (MX.F (k-2) 0 (n-2) z:ℝ) := by exact_mod_cast h
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k (by positivity)).trans hn
  linarith only [h',end_bound hk hl hc hn hz,choose_shift hk hkn]
end IEB
