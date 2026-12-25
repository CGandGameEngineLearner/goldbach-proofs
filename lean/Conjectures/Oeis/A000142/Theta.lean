import Mathlib
import Conjectures.Oeis.A111291ColtonProblem.Chebyshev

/- We use ColtonChebyshev.psi_upper from the Goldbach proof of OEIS A111291.
   Upstream source (dsquirrel, Apache-2.0): https://lefttosolve.com/p/OeisA111291.colton_conjecture
   The argument below applies a tangent bound for log at 400 to the square root. -/

namespace TriProof

private lemma log_tangent_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ Real.sqrt x / 200 + 10 := by
  have h400 : Real.log 400 ≤ 6 := by
    rw [show (400 : ℝ) = 2^4 * 5^2 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt x / 400 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx.le] at h
  linarith

private lemma theta_bound {x m k c : ℝ} (hx : 1 ≤ x) (hm : m^2 ≤ x)
    (hk : 0 ≤ k - 1 / 200) (hmk : 10 ≤ (k - 1 / 200) * m)
    (hc : (1.05583 + 7*k^2) * x + 1700 ≤ c*x) :
    Chebyshev.theta x ≤ c*x := by
  have hlog : Real.log x ≤ k * Real.sqrt x := by
    have hs : m ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hm
    linarith [log_tangent_sqrt (show 0 < x by linarith),
      mul_le_mul_of_nonneg_left hs hk]
  have hsq := pow_le_pow_left₀ (Real.log_nonneg hx) hlog 2
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ x by linarith)] at hsq
  refine (Chebyshev.theta_le_psi x).trans ((ColtonChebyshev.psi_upper hx).trans ?_)
  linarith

lemma theta_upper {n : ℕ} (hn : 104976 ≤ n) :
    Chebyshev.theta n ≤ (1.082 : ℝ) * n := by
  have h : (104976 : ℝ) ≤ n := by exact_mod_cast hn
  exact theta_bound (m := 324) (k := 0.036) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by linarith)

end TriProof
