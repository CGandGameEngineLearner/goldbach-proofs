import Conjectures.TriangleLogSaving.Dy14.Normalize
import Conjectures.TriangleLogSaving.Dy14.TailAverage

namespace TriangleDensity
open Finset Filter KcSieveInterior

theorem second_moment (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    (hc : Comparison) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let N := 2 ^ k
      let I := ResidueTable.window N
      let W := ∑ n ∈ I, primeLog (N - n)
      0 < W ∧ |(∑ n ∈ I, primeLog (N - n) * bigSum N n ^ 2) - 3 / 8 * W| ≤ ε * W := by
  obtain ⟨s, hs, hs', heps⟩ := choose_scale (show (0 : ℝ) < 3014 by norm_num) he
  have h : ∀ᶠ N : ℕ in atTop, Dyadic N →
      let I := ResidueTable.window N
      let W := ∑ n ∈ I, primeLog (N - n)
      0 < W ∧ |(∑ n ∈ I, primeLog (N - n) * bigSum N n ^ 2) - 3 / 8 * W| ≤ ε * W := by
    filter_upwards [density_bounds hap, square_mean hap hc hs hs'] with N hρ hmean
    intro hd
    have hl := (hρ hd).1
    exact restore_sum (c := 3 / 8) hd (by linarith) (fun n => bigSum N n ^ 2)
      ((hmean hd).trans (heps.trans (mul_le_mul_of_nonneg_left hl he.le)))
  exact dyadic_eventually h

end TriangleDensity
