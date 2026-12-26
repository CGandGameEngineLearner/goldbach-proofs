import Conjectures.TriangleLogSaving.Dy14.WindowMean

/-! Move a bound on a normalized central mean to the original weighted sum. -/

namespace TriangleDensity
open Finset Filter

theorem choose_scale {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 4000 ∧ C * s ≤ ε * (1 / 8) := by
  refine ⟨min (1 / 4000) (ε * (1 / 8) / C), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hC]
  exact min_le_right _ _

theorem restore_sum {N : ℕ} {ε c : ℝ} (hN : Dyadic N) (hd : 0 < density N)
    (f : ℕ → ℝ) (h : |mean N f - c * density N| ≤ ε * density N) :
    0 < (∑ n ∈ ResidueTable.window N, primeLog (N - n)) ∧
    |(∑ n ∈ ResidueTable.window N, primeLog (N - n) * f n) -
        c * (∑ n ∈ ResidueTable.window N, primeLog (N - n))| ≤
      ε * (∑ n ∈ ResidueTable.window N, primeLog (N - n)) := by
  rw [density_mirror hN] at hd
  rw [mean_mirror hN, density_mirror hN, ← mul_div_assoc, ← sub_div, abs_div,
    abs_of_pos hN.pos, ← mul_div_assoc, div_le_div_iff_of_pos_right hN.pos] at h
  exact ⟨(div_pos_iff_of_pos_right hN.pos).mp hd, h⟩

theorem restore_zero {N : ℕ} {ε : ℝ} (hN : Dyadic N) (hd : 0 < density N)
    (f : ℕ → ℝ) (h : |mean N f| ≤ ε * density N) :
    0 < (∑ n ∈ ResidueTable.window N, primeLog (N - n)) ∧
    |∑ n ∈ ResidueTable.window N, primeLog (N - n) * f n| ≤
      ε * (∑ n ∈ ResidueTable.window N, primeLog (N - n)) := by
  simpa only [zero_mul, sub_zero] using restore_sum (c := 0) (ε := ε) hN hd f
    (by simpa only [zero_mul, sub_zero] using h)

end TriangleDensity
