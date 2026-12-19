module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace EHP

theorem power_difference_lower (n : ℕ) (hn : 0 < n) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |r - s| * r ^ (n - 1) ≤ |r ^ n - s ^ n| := by
  let A := ∑ j ∈ Finset.range n, s ^ j * r ^ (n - 1 - j)
  have hnonneg : 0 ≤ A := Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hs _) (pow_nonneg hr _))
  have hterm : r ^ (n - 1) ≤ A := by
    have H := Finset.single_le_sum (f := fun j => s ^ j * r ^ (n - 1 - j))
      (fun j _ => mul_nonneg (pow_nonneg hs _) (pow_nonneg hr _)) (Finset.mem_range.mpr hn)
    simpa only [pow_zero, Nat.sub_zero, one_mul] using H
  have he : A * (r - s) = r ^ n - s ^ n := by
    have H := geom_sum₂_mul s r n
    dsimp [A]
    linear_combination -H
  rw [← he, abs_mul, abs_of_nonneg hnonneg, mul_comm A]
  exact mul_le_mul_of_nonneg_left hterm (abs_nonneg _)

theorem power_distance_bound (n : ℕ) (hn : 2 ≤ n) (r s K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2)) :
    |r - s| * r ≤ K := by
  have H := (power_difference_lower n (by omega) r s hr.le hs).trans he
  have hp : 0 < r ^ (n - 2) := pow_pos hr _
  have hpow : r ^ (n - 1) = r * r ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [hpow, ← mul_assoc] at H
  exact (mul_le_mul_iff_left₀ hp).mp H

theorem power_scale_comparison (n : ℕ) (hn : 2 ≤ n) (r s K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s) (_hK : 0 ≤ K)
    (hlarge : 4 * K ≤ r ^ 2)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2)) :
    0 < s ∧ r ≤ 2 * s ∧ s ≤ 2 * r ∧ |r - s| ≤ 2 * K / s := by
  have Hd := power_distance_bound n hn r s K hr hs he
  have hd : |r - s| ≤ r / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith
  have hab := abs_le.mp hd
  have hs0 : 0 < s := by linarith
  refine ⟨hs0, by linarith, by linarith, ?_⟩
  apply (le_div_iff₀ hs0).mpr
  have hsr : s ≤ 2 * r := by linarith
  have H := mul_le_mul_of_nonneg_left hsr (abs_nonneg (r - s))
  nlinarith

end EHP
