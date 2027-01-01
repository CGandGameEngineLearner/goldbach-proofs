import Mathlib

open Real Set

private theorem tubeTangent {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hm : Monotone g) (a b : ℝ) : g a * (b - a) ≤ f b - f a := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  rcases lt_trichotomy a b with hab | hab | hab
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn (fun x _ => h x)
    exact (le_div_iff₀ (sub_pos.mpr hab)).mp ((hm hc'.1.le).trans_eq he)
  · simp [hab]
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn (fun x _ => h x)
    have hb := (div_le_iff₀ (sub_pos.mpr hab)).mp (he.symm.trans_le (hm hc'.2.le))
    linarith only [hb]

private theorem tubeTanhDeriv (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have hd := (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq] at hd
  simpa only [tanh_eq_sinh_div_cosh, funext (fun y => tanh_eq_sinh_div_cosh y)] using hd

private theorem tubeLogDeriv (x : ℝ) :
    HasDerivAt (fun y => log (cosh y)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

private theorem tubeScale (t x : ℝ) (ht : |t| ≤ 1) :
    t ^ 2 * log (cosh x) ≤ log (cosh (t * x)) := by
  let f (y : ℝ) := log (cosh (t * y)) - t ^ 2 * log (cosh y)
  let g (y : ℝ) := tanh (t * y) * t - t ^ 2 * tanh y
  have hf (y : ℝ) : HasDerivAt f (g y) y :=
    ((tubeLogDeriv (t * y)).comp y (hasDerivAt_const_mul t)).sub
      ((tubeLogDeriv y).const_mul (t ^ 2))
  have hg (y : ℝ) : HasDerivAt g
      (1 / cosh (t * y) ^ 2 * t * t - t ^ 2 * (1 / cosh y ^ 2)) y :=
    (((tubeTanhDeriv (t * y)).comp y (hasDerivAt_const_mul t)).mul_const t).sub
      ((tubeTanhDeriv y).const_mul (t ^ 2))
  have hm : Monotone g := by
    apply monotone_of_hasDerivAt_nonneg hg
    intro y
    have hb : cosh (t * y) ≤ cosh y := by
      rw [cosh_le_cosh, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg y) ht
    have hq := one_div_le_one_div_of_le (pow_pos (cosh_pos (t * y)) 2)
      (pow_le_pow_left₀ (cosh_pos (t * y)).le hb 2)
    change 0 ≤ _ - _
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg t)]
  have H := tubeTangent hf hm 0 x
  simpa [f, g, sub_nonneg] using H

theorem Conjectures.EdgePublic.TypeiiSharpCompressionTubeInequality : (by
  classical
  exact (∀ (k ρ L : ℝ), 0 < k → 0 < ρ →
  ((∀ β w : ℝ, |w| ≤ ρ →
    L * w^2 / 2 + 2 * Real.tanh (k * ρ) / ρ * β * w ≤
      2 * Real.log (Real.cosh (β + k * w))) ↔
    L ≤ 4 * Real.log (Real.cosh (k * ρ)) / ρ^2))) := by
  intro k ρ L _ hρ
  constructor
  · intro h
    have H := h 0 ρ (le_of_eq (abs_of_pos hρ))
    rw [zero_add, mul_zero, zero_mul, add_zero] at H
    exact (le_div_iff₀ (pow_pos hρ 2)).mpr (by linarith only [H])
  intro h β w hw
  by_cases hz : w = 0
  · subst w
    simp only [sq, mul_zero, zero_div, add_zero]
    exact mul_nonneg (by norm_num) (log_nonneg (one_le_cosh β))
  let t := w / ρ
  let x := (β + k * w) / t
  have ht : |t| ≤ 1 := by
    rw [show t = w / ρ from rfl, abs_div, abs_of_pos hρ]
    exact (div_le_one hρ).mpr hw
  have hn : t ≠ 0 := div_ne_zero hz hρ.ne'
  have he : t * x = β + k * w := mul_div_cancel₀ _ hn
  have hm := monotone_of_hasDerivAt_nonneg tubeTanhDeriv
    (fun y => show 0 ≤ 1 / cosh y ^ 2 by positivity)
  have H := tubeTangent tubeLogDeriv hm (k * ρ) x
  have hs := tubeScale t x ht
  rw [he] at hs
  calc
    _ ≤ 4 * log (cosh (k * ρ)) / ρ ^ 2 * w ^ 2 / 2 +
        2 * tanh (k * ρ) / ρ * β * w := by gcongr
    _ = 2 * t ^ 2 * (log (cosh (k * ρ)) + tanh (k * ρ) * (x - k * ρ)) := by
      unfold x
      field_simp
      unfold t
      field_simp
      ring
    _ ≤ 2 * (t ^ 2 * log (cosh x)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [H]) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
