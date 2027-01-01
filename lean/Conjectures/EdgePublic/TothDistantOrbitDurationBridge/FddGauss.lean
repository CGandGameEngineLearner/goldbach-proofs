import Conjectures.EdgePublic.TothGreenKernelDurationMixture

namespace DistantBridge.Fdd
open TothHeatLine Filter
open scoped Topology Real
noncomputable section

def dens (v : ℝ) := (4*π)^(-(1:ℝ)/2) * Real.exp (-(v^2)/4)

lemma dens_pos (v : ℝ) : 0 < dens v := by unfold dens; positivity

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs TothBrownianWindowIntensity at 3ce03507647e.
   The endpoint may move on the diffusive scale. -/
lemma q_error {t : ℝ} (ht : 1 ≤ t) (z : ℤ) :
    |Real.sqrt t * q t z.natAbs - dens ((z:ℝ) / Real.sqrt t)| ≤ 11/t := by
  have hp : 0 < t := by linarith
  have h := mul_le_mul_of_nonneg_left (q_gaussian ht z.natAbs) (Real.sqrt_nonneg t)
  have h₁ : Real.sqrt t * (4*π*t)^(-(1:ℝ)/2) = (4*π)^(-(1:ℝ)/2) := by
    rw [Real.mul_rpow (by positivity) hp.le, Real.sqrt_eq_rpow, mul_left_comm,
      ← Real.rpow_add hp, show (1:ℝ)/2 + -1/2 = 0 by ring, Real.rpow_zero, mul_one]
  have h₂ : Real.sqrt t * (11*t^(-(3:ℝ)/2)) = 11/t := by
    rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hp,
      show (1:ℝ)/2 + -3/2 = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
  have h₃ : -((z.natAbs:ℝ)^2)/(4*t) = -((z:ℝ)/Real.sqrt t)^2/4 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, div_pow, Real.sq_sqrt hp.le]
    ring
  rw [h₂, ← abs_of_nonneg (Real.sqrt_nonneg t), ← abs_mul, mul_sub, ← mul_assoc, h₁,h₃] at h
  exact h

lemma q_limit {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {z : ℕ → ℤ} {v : ℝ} (hz : Tendsto (fun n => (z n:ℝ)/Real.sqrt (b n)) atTop (𝓝 v)) :
    Tendsto (fun n => Real.sqrt (b n) * q (b n) (z n).natAbs) atTop (𝓝 (dens v)) := by
  have h₁ := (tendsto_const_nhds (x:=(11:ℝ))).div_atTop hb
  have h₂ : Tendsto (fun n => Real.sqrt (b n) * q (b n) (z n).natAbs -
      dens ((z n:ℝ)/Real.sqrt (b n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₁
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    rw [Real.norm_eq_abs]
    exact q_error hn _
  have hc : Continuous dens := by unfold dens; fun_prop
  simpa [Function.comp_def] using h₂.add ((hc.tendsto v).comp hz)

lemma rescaled_q {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {z : ℕ → ℤ} {v : ℝ} (hz : Tendsto (fun n => (z n:ℝ)/Real.sqrt (b n)) atTop (𝓝 v))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => Real.sqrt (b n) * q (b n * a n) (z n).natAbs) atTop (𝓝 (dens v)) := by
  have hs : Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 1) := by
    simpa using ha.sqrt
  have hba : Tendsto (fun n => b n * a n) atTop atTop :=
    hb.atTop_mul_pos (by norm_num) ha
  have hz' : Tendsto (fun n => (z n:ℝ)/Real.sqrt (b n * a n)) atTop (𝓝 v) := by
    have h := hz.div hs one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hb.eventually (eventually_ge_atTop 0)] with n hn
    simp only [Pi.div_apply,Real.sqrt_mul hn,div_div]
  have h := (q_limit (z:=z) hba hz').div hs one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_ge_atTop 0),
    ha.eventually (lt_mem_nhds zero_lt_one)] with n hn hpa
  simp only [Pi.div_apply,Real.sqrt_mul hn]
  field_simp

end
end DistantBridge.Fdd
