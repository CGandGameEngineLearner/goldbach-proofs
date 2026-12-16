module

public import EHP.CenteredPolynomialTails
public import EHP.InverseSpeedArithmetic

@[expose] public section

noncomputable section

open Polynomial

namespace EHP

theorem norm_eval_le_on_ball (q : ℂ[X]) (d : ℕ) (hd : q.natDegree ≤ d)
    (C₀ B : ℝ) (hC : 0 ≤ C₀) (hB : 1 ≤ B)
    (hc : ∀ j ≤ d, ‖q.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖q.eval z‖ ≤ (d + 1 : ℝ) * C₀ * B ^ d := by
  rw [eval_eq_sum_range' (hd.trans_lt (Nat.lt_succ_self d))]
  calc
    _ ≤ ∑ j ∈ Finset.range (d + 1), ‖q.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (d + 1), C₀ * B ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      have hjd : j ≤ d := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc j hjd)
        ((pow_le_pow_left₀ (norm_nonneg z) hz j).trans (pow_le_pow_right₀ hB hjd))
        (by positivity) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; ring

theorem monic_norm_eval_on_ball (p : ℂ[X]) (hp : p.Monic)
    (C₀ B : ℝ) (hC : 0 ≤ C₀) (hB : 1 ≤ B)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖p.eval z‖ ≤ (p.natDegree + 1 : ℝ) * (C₀ + 1) * B ^ p.natDegree := by
  apply norm_eval_le_on_ball p p.natDegree le_rfl (C₀ + 1) B (by positivity) hB
    (fun j hj => ?_) z hz
  rcases hj.eq_or_lt with he | he
  · rw [he, hp.coeff_natDegree, norm_one]
    linarith
  · exact (hc j he).trans (by linarith)

/-- A pointwise uniform estimate for each reciprocal derivative.
It is derived directly from the centered coefficient bounds, without
assuming a family of inverse branches at infinity. -/
theorem inverse_derivative_norm_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : 1 ≤ ‖z‖)
    (hlarge : 4 * ((p.natDegree - 1 : ℝ) * C₀) ≤ ‖z‖ ^ 2)
    (s : ℝ) (hs : 0 ≤ s) (hspow : s ^ p.natDegree = ‖p.eval z‖) :
    0 < s ∧ 0 < ‖p.derivative.eval z‖ ∧
      |1 / ‖p.derivative.eval z‖ - 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          ((p.natDegree : ℝ) * s ^ (p.natDegree + 1)) := by
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  obtain ⟨H₁, H₂⟩ := centered_polynomial_tail_bounds p hp hn hcenter C₀ hC hc z hz
  apply inverse_speed_error_power p.natDegree hn ‖z‖ s ‖p.derivative.eval z‖
    ((p.natDegree - 1 : ℝ) * C₀) (by linarith) hs (mul_nonneg (by linarith) hC) hlarge
  · have H := abs_norm_sub_norm_le (z ^ p.natDegree) (p.eval z)
    rw [norm_pow, ← hspow, norm_sub_rev] at H
    exact H.trans H₁
  · have H := abs_norm_sub_norm_le (z * p.derivative.eval z)
      ((p.natDegree : ℂ) * p.eval z)
    simp only [norm_mul, Complex.norm_natCast, ← hspow] at H
    exact H.trans (by simpa only [mul_assoc] using H₂)

/-- Every inverse point is in the region where the preceding estimate
applies once the target modulus exceeds an explicit coefficient bound. -/
theorem inverse_derivative_error_outside_target (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w z : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖)
    (hz : p.eval z = w) (s : ℝ) (hs : 0 ≤ s) (hspow : s ^ p.natDegree = ‖w‖) :
    0 < s ∧ 0 < ‖p.derivative.eval z‖ ∧
      |1 / ‖p.derivative.eval z‖ - 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          ((p.natDegree : ℝ) * s ^ (p.natDegree + 1)) := by
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  let K := (p.natDegree - 1 : ℝ) * C₀
  have hK : 0 ≤ K := mul_nonneg (by linarith) hC
  have hr : 2 * K + 2 < ‖z‖ := by
    by_contra hnot
    have H := monic_norm_eval_on_ball p hp C₀ (2 * K + 2) hC (by linarith)
      hc z (le_of_not_gt hnot)
    rw [hz] at H
    exact (not_lt_of_ge H) hw
  apply inverse_derivative_norm_error p hp hn hcenter C₀ hC hc z (by linarith)
    (by change 4 * K ≤ ‖z‖ ^ 2; nlinarith) s hs
  rwa [hz]

end EHP
