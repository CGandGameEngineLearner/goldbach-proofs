import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TV

noncomputable section
namespace DistantBridge
open Filter Topology

def factor (d : ℕ) (β r : ℝ) : ℝ := β * r^(d-2)

def delta (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)

lemma scale_delta_lim : Tendsto delta atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  exact h.const_div_atTop 1

lemma scale_err_pos (d : ℕ) {β : ℝ} (hb : 1 < β) : 0 < err d β := by
  have hb' := zero_lt_one.trans hb
  have hl : 0 < Real.log (2*β) := Real.log_pos (by linarith only [hb])
  unfold err
  split_ifs <;> positivity

private lemma scale_identity {d : ℕ} (hd : 3 ≤ d) (C δ : ℝ) {β E : ℝ}
    (hb : 0 < β) (he : 0 < E) :
    factor d β (δ * Real.sqrt β * E^(-(1:ℝ)/((d:ℝ)-2))) *
      (C * β^(-(d:ℝ)/2) * E) = C * δ^(d-2) := by
  have hc : ((d-2:ℕ):ℝ) = (d:ℝ)-2 := by
    rw [Nat.cast_sub (show 2 ≤ d by omega),Nat.cast_ofNat]
  have hn : (d:ℝ)-2 ≠ 0 := by
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h₁ : β * Real.sqrt β ^ (d-2) * β^(-(d:ℝ)/2) = 1 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hb.le,hc,
      mul_comm β,← Real.rpow_add_one hb.ne',← Real.rpow_add hb,
      show (1:ℝ)/2*((d:ℝ)-2)+1+(-(d:ℝ)/2) = 0 by ring,Real.rpow_zero]
  have h₂ : (E^(-(1:ℝ)/((d:ℝ)-2)))^(d-2) * E = 1 := by
    rw [← Real.rpow_mul_natCast he.le,hc,div_mul_cancel₀ _ hn,
      ← Real.rpow_add_one he.ne',neg_add_cancel,Real.rpow_zero]
  unfold factor
  rw [mul_pow,mul_pow]
  calc
    _ = C * δ^(d-2) * (β * Real.sqrt β ^ (d-2) * β^(-(d:ℝ)/2)) *
         ((E^(-(1:ℝ)/((d:ℝ)-2)))^(d-2) * E) := by ring
    _ = _ := by rw [h₁,h₂,mul_one,mul_one]

theorem scale_error {d : ℕ} (hd : 3 ≤ d) (C : ℝ) (hC : 0 < C)
    {β r : ℕ → ℝ} (hb : ∀ n, 1 < β n) (hr : ∀ n, 0 < r n)
    (hu : ∀ n, r n ≤ delta n * Real.sqrt (β n) * (err d (β n))^(-(1:ℝ)/((d:ℝ)-2))) :
    Tendsto (fun n => factor d (β n) (r n) * (C * (β n)^(-(d:ℝ)/2) * err d (β n)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => C * (delta n)^(d-2)) atTop (𝓝 0) := by
    simpa only [zero_pow (show d-2 ≠ 0 by omega),mul_zero] using
      (scale_delta_lim.pow (d-2)).const_mul C
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · have hβ := zero_lt_one.trans (hb n)
    have he := scale_err_pos d (hb n)
    have hr' := hr n
    unfold factor
    positivity
  · have hβ := zero_lt_one.trans (hb n)
    have he := scale_err_pos d (hb n)
    refine le_trans ?_ (scale_identity hd C (delta n) hβ he).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr n).le (hu n) _) hβ.le) (by positivity)

end DistantBridge
end
