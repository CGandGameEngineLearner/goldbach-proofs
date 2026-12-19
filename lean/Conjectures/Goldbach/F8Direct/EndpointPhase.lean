import Mathlib

namespace F8Direct.EndpointPhase
noncomputable section

theorem arg_window_of_sector {z : ℂ} (hx : 0 < z.re)
    (hxy : z.re < z.im) (hy : z.im < Real.sqrt 3*z.re) :
    1/4 < z.arg/Real.pi ∧ z.arg/Real.pi < 1/3 := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have heq : z.arg = Real.arctan (z.im/z.re) := by
    rw [← Complex.tan_arg, Real.arctan_tan ha.1 ha.2]
  have hlo : Real.pi/4 < z.arg := by
    rw [heq, ← Real.arctan_one]
    exact Real.arctan_strictMono ((lt_div_iff₀ hx).mpr (by simpa using hxy))
  have hhi : z.arg < Real.pi/3 := by
    rw [heq, ← Real.arctan_sqrt_three]
    exact Real.arctan_strictMono ((div_lt_iff₀ hx).mpr hy)
  constructor
  · apply (lt_div_iff₀ Real.pi_pos).mpr
    linarith
  · apply (div_lt_iff₀ Real.pi_pos).mpr
    linarith

theorem arg_window_of_box {z : ℂ}
    (hxlo : 30/100 ≤ z.re) (hxhi : z.re ≤ 36/100)
    (hylo : 38/100 ≤ z.im) (hyhi : z.im ≤ 44/100) :
    1/4 < z.arg/Real.pi ∧ z.arg/Real.pi < 1/3 := by
  have hx : 0 < z.re := by linarith
  have hs : (3/2 : ℝ) < Real.sqrt 3 := by
    have hn := Real.sqrt_nonneg (3 : ℝ)
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  apply arg_window_of_sector hx (by linarith)
  have hp := mul_lt_mul_of_pos_right hs hx
  linarith

theorem arg_window_of_approximation {z w : ℂ}
    (herr : ‖z-w‖ ≤ 1/100)
    (hxlo : 31/100 ≤ w.re) (hxhi : w.re ≤ 35/100)
    (hylo : 39/100 ≤ w.im) (hyhi : w.im ≤ 43/100) :
    1/4 < z.arg/Real.pi ∧ z.arg/Real.pi < 1/3 := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm (z-w)).trans herr)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (z-w)).trans herr)
  simp only [Complex.sub_re] at hr
  simp only [Complex.sub_im] at hi
  apply arg_window_of_box <;> linarith

theorem unique_integer_coarse (N : ℕ) (m a : ℝ)
    (hmlo : (164518/100 : ℝ) ≤ m) (hmhi : m ≤ 164519/100)
    (halo : 1/4 < a) (hahi : a < 1/3)
    (herr : |(N : ℝ) - (m + 2*a)| ≤ 61/100) : N = 1646 := by
  have he := abs_le.mp herr
  have hlo : (1645 : ℝ) < N := by linarith [he.1]
  have hhi : (N : ℝ) < 1647 := by linarith [he.2]
  have hlo' : 1645 < N := by exact_mod_cast hlo
  have hhi' : N < 1647 := by exact_mod_cast hhi
  omega

end
end F8Direct.EndpointPhase
