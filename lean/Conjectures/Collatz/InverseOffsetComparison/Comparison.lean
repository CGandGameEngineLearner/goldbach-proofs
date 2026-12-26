import Conjectures.Collatz.InverseOffsetComparison.Replacement
import Conjectures.Collatz.InverseOffsetComparison.Uniform

noncomputable section
namespace IOC
open Finset

private theorem progressive {k y w n : ℕ} (hk : 0 < k) (hy : y % 3 ≠ 0)
    (h : Fin k → ℕ) (hn : n ≤ k) (f : ℕ → ℝ) (hf : Smooth w f) :
    |test (offsets y h) n f - (avg^[n]) f 0| ≤
      2 * ((min n 2 : ℕ) : ℝ) * (108 / (w:ℝ)) + 2 * (n:ℝ) * (108 / (w:ℝ)) ^ 3 := by
  induction n generalizing f with
  | zero =>
    have hp : (0:ℝ) < (offsets y h).card := by exact_mod_cast offsets_pos hk hy h
    simp only [test,partial_zero,sum_const,nsmul_eq_mul,Function.iterate_zero_apply]
    rw [mul_comm,mul_div_cancel_right₀ _ hp.ne']
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply (abs_sub_le _ (test (offsets y h) n (avg f)) _).trans
    apply (add_le_add (replace (by omega : n < k) h hy hf)
      (ih (by omega) (avg f) (smooth_avg hf))).trans
    unfold fee
    by_cases hs : n < 2
    · rw [ite_eq_left hs,min_eq_left hs.le,min_eq_left (by omega : n+1 ≤ 2)]
      push_cast
      linarith only [show (0:ℝ) ≤ (108 / (w:ℝ)) ^ 3 by positivity]
    · rw [ite_eq_right hs,min_eq_right (by omega : 2 ≤ n),
        min_eq_right (by omega : 2 ≤ n+1)]
      push_cast
      exact le_of_eq (by ring)

theorem compare_smooth {k y w : ℕ} (hk : 0 < k) (hy : y % 3 ≠ 0)
    (h : Fin k → ℕ) (f : ℕ → ℝ) (hf : Smooth w f) :
    |(∑ v ∈ offsets y h, f (cost v)) / ((offsets y h).card:ℝ) -
       (∑ v : Sample k, f (cost v)) / ((univ : Finset (Sample k)).card:ℝ)| ≤
        4 * (108 / (w:ℝ)) + 2 * (k:ℝ) * (108 / (w:ℝ)) ^ 3 := by
  rw [uniform_avg]
  have hp := progressive hk hy h le_rfl f hf
  simp only [test,partial_all] at hp
  refine hp.trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h2 : ((min k 2 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast min_le_right k 2
  linarith

end IOC
end
