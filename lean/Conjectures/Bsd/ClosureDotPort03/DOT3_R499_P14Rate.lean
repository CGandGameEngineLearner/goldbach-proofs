import Mathlib

/-! Private pure scalar P14 separation-rate cut. Original Hengbote/math@25d68c071b4859f800ddbe07a3d51f37830104d2:
C02/Sep.lean cd98b7436df9b96ffe7f671d1119c4eef29598ba (eps/fee),
C02/SepGrid.lean b03029bf92dfa82b9b12e3f09abd9292f50cb6e8 (eps bounds),
C05/Perm/Walsh.lean 88d3cad186e2b1ee70fb13ca7e12926ef272fb27 (rateSq/fee_sq),
C05/Perm/Complete.lean 0ba4037d3e6184d98b5cbaa2a721ae4b706df440 (rate_le).
All scalar, no asserted Layout or separation witness. NEED-PC1 strict verification. -/
noncomputable section
namespace Dot3Private.P14
open Real

abbrev eps (p : ℕ) : ℝ := 1 / (p + 1)
noncomputable def fee (D k : ℕ) : ℝ := 9 * √(log k / log D)
noncomputable def rateSq (D n k : ℕ) : ℝ := eps n + log k / log D

lemma eps_pos (p : ℕ) : 0 < eps p := by unfold eps; positivity

lemma eps_le_one (p : ℕ) : eps p ≤ 1 := by
  simpa only [div_one] using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
    (show 1 ≤ (p : ℝ) + 1 from le_add_of_nonneg_left (by positivity))

theorem fee_sq {D k : ℕ} (d : 1 ≤ D) (p : 1 ≤ k) (n : ℕ) :
    ((2 * eps n + fee D k) / 40)^2 ≤ rateSq D n k := by
  have r : 0 ≤ log k / log D := div_nonneg
    (log_nonneg (by exact_mod_cast p)) (log_nonneg (by exact_mod_cast d))
  unfold fee rateSq
  nlinarith [sq_sqrt r, eps_pos n, eps_le_one n,
    sq_nonneg (eps n - √(log k / log D))]

theorem rate_le {k m N D n : ℕ} (z b : ℕ) (d : 2 ≤ D) (hd : D = 2^N)
    (hk : 0 < k) (small : k ≤ 2^m) (pos : 0 < z) (lo : b ≤ z)
    (hi : z ≤ n) (mul : z * m ≤ b * N) :
    k ≤ D ∧ z * rateSq D n k ≤ 1 + (b : ℝ) := by
  constructor
  · rw [hd]
    exact small.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_mul_le_mul_left (mul.trans (Nat.mul_le_mul_right _ lo)) pos))
  unfold rateSq
  rw [mul_add]
  apply add_le_add
  · rw [eps, mul_one_div]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hi.trans (Nat.le_succ n))
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ (log_pos (by exact_mod_cast (show 1 < D from d)))).mpr
    have a : log k ≤ log ((2:ℝ)^m) := log_le_log (by positivity) (by exact_mod_cast small)
    apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg z)).trans
    rw [hd]
    push_cast
    rw [log_pow, log_pow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mul) (log_pos (by norm_num)).le
end Dot3Private.P14
