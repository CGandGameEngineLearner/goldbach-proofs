import Conjectures.Collatz.InverseSegmentCounts.Base.Induction

namespace IEB
variable {n k L z : ℕ}

theorem middle (hk : 2 ≤ k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ n) (hz : z % 3 ≠ 0) :
    |(MX.F (k-1) 1 n z : ℝ) - (MX.F 1 (k-1) n z : ℝ)| ≤
      300 * ((k:ℝ) / n)^2 * (n.choose k:ℝ) := by
  have hh := interval_bound (by omega : 0 < k) hl hc hn hz
    (fun d hd => major hl (hd.le.trans hc))
    (by omega : 1 ≤ k-1) (by omega : k-1 ≤ k) (le_refl (0:ℝ)) (by
      intro i hi
      rw [Finset.mem_Ico] at hi
      omega)
  unfold flux at hh
  rw [show k-(k-1) = 1 by omega,mul_zero,zero_add] at hh
  exact hh.trans (by gcongr; norm_num)

theorem end_bound (hk : 2 ≤ k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ n) (hz : z % 3 ≠ 0) :
    (MX.F (k-2) 0 (n-2) z : ℝ) ≤ 2 * ((n-2).choose (k-2):ℝ) := by
  have hh := major hl (show k-2 ≤ 3^(L*(L+1)/2) by omega)
    (n-2) z (shorten hn _) hz (k-2) le_rfl
  rwa [Nat.sub_self] at hh

theorem unit_bound (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ n) (hz : z % 3 ≠ 0) :
    |(MX.F k 0 n z:ℝ) - (n.choose k:ℝ)| ≤ 13 * ((k:ℝ) / n) * (n.choose k:ℝ) := by
  have hh := mixed_bound hk hl hc hn hz (fun d hd => major hl (hd.le.trans hc)) le_rfl
  rwa [Nat.sub_self] at hh

end IEB
