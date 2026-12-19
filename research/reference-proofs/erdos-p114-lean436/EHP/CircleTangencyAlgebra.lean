module

public import EHP.CircleSlices
public import EHP.ProjectedEnds

@[expose] public section

noncomputable section

open Polynomial Complex

namespace EHP

theorem derivative_realPart (p : ℂ[X]) :
    (realPart p).derivative = realPart p.derivative := by
  ext j
  simp [coeff_derivative, mul_re]

theorem derivative_imaginaryPart (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, mul_im]

theorem circleSlice_derivative_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (circleSlice p u h).derivative.eval x =
      2 * ((p.eval (u * ((x : ℂ) + (h : ℂ) * I))).re *
          (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).re +
        (p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im *
          (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).im) := by
  let q := p.comp (C u * X + C (u * (h : ℂ) * I))
  have he : q.eval (x : ℂ) = p.eval (u * ((x : ℂ) + (h : ℂ) * I)) := by
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  have hd : q.derivative.eval (x : ℂ) =
      p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u := by
    simp only [q, derivative_comp, derivative_add, derivative_mul, derivative_C,
      derivative_X, zero_mul, mul_one, add_zero, eval_mul, eval_comp, eval_add, eval_C, eval_X,
      zero_add]
    rw [show u * (x : ℂ) + u * (h : ℂ) * I = u * ((x : ℂ) + (h : ℂ) * I) by ring]
    exact mul_comm _ _
  change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).derivative.eval x = _
  simp only [derivative_sub, derivative_add, derivative_pow, derivative_one,
    derivative_realPart, derivative_imaginaryPart, eval_sub, eval_add, eval_mul,
    eval_C, eval_pow, eval_zero, realPart_eval, imaginaryPart_eval, he, hd]
  norm_num
  ring

theorem circleSlice_tangency_log (p : ℂ[X]) (u : ℂ) (h x : ℝ)
    (hz : ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ = 1)
    (hd : (circleSlice p u h).derivative.eval x = 0) :
    (I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) /
      p.eval (u * ((x : ℂ) + (h : ℂ) * I))) * u).im = 0 := by
  let v := p.eval (u * ((x : ℂ) + (h : ℂ) * I))
  let k := p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u
  have hn : normSq v = 1 := by rw [normSq_eq_norm_sq]; simp only [v, hz, one_pow]
  have he : I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) / v) * u =
      I * (k / v) := by dsimp [k]; ring
  change (I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) / v) * u).im = 0
  rw [he]
  simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re, hn, div_one]
  rw [circleSlice_derivative_eval] at hd
  change 2 * (v.re * k.re + v.im * k.im) = 0 at hd
  nlinarith

theorem normalProjection_zero_of_log_tangency (θ : ℝ) (a b : ℂ)
    (hab : a * b = 1) (ha : (a * exp ((θ : ℂ) * I)).im = 0) :
    normalProjection θ b = 0 := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at hab
  have hb : b = a⁻¹ := by apply (mul_left_cancel₀ ha0); rw [hab, mul_inv_cancel₀ ha0]
  have he : exp (-(θ : ℂ) * I) = (exp ((θ : ℂ) * I))⁻¹ := by
    rw [neg_mul, exp_neg]
  rw [normalProjection, hb, he, ← mul_inv_rev, inv_im, ha]
  simp

end EHP
