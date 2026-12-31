import ResearchSupport.DeltaGln.FEnergy

/-! Sizes of the original cutoff and of the unrelaxed prefix budget. -/
set_option autoImplicit false
open Finset Filter
open scoped Topology
noncomputable section
namespace GoldbachGL.Variance

private theorem log_cost_zero :
    Tendsto (fun n : ℕ => (L n : ℝ)^16 * cap n / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : Tendsto (fun n : ℕ =>
      (Real.log n)^16 / (n:ℝ)^(1/5:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.div_apply, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (16 : ℕ) (by norm_num : (0:ℝ) < 1/5)
        ).tendsto_div_nhds_zero.comp ht)
  have hlim := hp.div_const ((Real.log 2)^16)
  rw [zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold cap; positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : (n:ℝ)^(1/5:ℝ) * cap n = (n:ℝ) := by
    unfold cap
    rw [← Real.rpow_add hn', show (1/5:ℝ)+4/5=1 by norm_num, Real.rpow_one]
  have hc' : 0 < cap n := by unfold cap; positivity
  calc
    _ ≤ (Real.log n / Real.log 2)^16 * cap n / (n:ℝ) := by
      gcongr
      exact log_lower (by omega)
    _ = _ := by
      rw [div_pow, show (Real.log n)^16 / Real.log 2 ^ 16 * cap n / (n:ℝ) =
        (Real.log n)^16 / Real.log 2 ^ 16 * cap n / ((n:ℝ)^(1/5:ℝ) * cap n) by rw [hc]]
      field_simp

theorem cutoff_small :
    Tendsto (fun n : ℕ => (Q n : ℝ) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => (L n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((Real.tendsto_log_atTop.comp ht).const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [eventually_ge_atTop 2] with n hn
    change 1/2 * Real.log (n:ℝ) ≤ L n
    linarith [log_upper hn]
  have hpow : Tendsto (fun n : ℕ => (L n : ℝ)^8) atTop atTop :=
    (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp hL
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hpow.inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < n := by omega
  have hl : 0 < L n := Nat.log_pos (by decide) hn
  change (Q n : ℝ) / n ≤ ((L n : ℝ)^8)⁻¹
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.div_mul_le_self n (L n ^ 8)

theorem budget_over_cutoff (hin : AnalyticInput) :
    Tendsto (fun n : ℕ => (L n:ℝ)^8 * cap n / Q n) atTop (𝓝 0) := by
  have hlim := log_cost_zero.const_mul 2
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold cap; positivity) ?_ hlim
  filter_upwards [good_eventually hin] with n hg
  have hn := hg.four
  have hn' : 0 < n := by omega
  have hq := hg.cut
  have hl : 0 < L n := Nat.log_pos (by decide) (by omega)
  have hfloor : n ≤ 2 * Q n * L n ^ 8 := by
    have ha : n < (Q n + 1) * L n ^ 8 := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ n (pow_pos hl 8)
    exact ha.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hfloor' : (n:ℝ) ≤ 2 * (Q n : ℝ) * (L n : ℝ)^8 := by exact_mod_cast hfloor
  have hc : 0 ≤ cap n := by unfold cap; positivity
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (L n:ℝ)^8 * cap n * (2 * (Q n : ℝ) * (L n : ℝ)^8) := by gcongr
    _ = _ := by ring

theorem cutoff_large (hin : AnalyticInput) :
    Tendsto (fun n : ℕ => (Q n : ℝ)) atTop atTop := by
  have hcap : Tendsto cap atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/5)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ hcap
  filter_upwards [good_eventually hin, (budget_over_cutoff hin).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hg hh
  have hn := hg.four
  have hl : (1:ℝ) ≤ L n := by
    exact_mod_cast Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n)
  have hq := hg.cut
  have hm := (div_le_iff₀ (by positivity : 0 < (Q n:ℝ))).mp hh.le
  rw [one_mul] at hm
  exact (le_mul_of_one_le_left (by unfold cap; positivity) (one_le_pow₀ hl)).trans hm

end GoldbachGL.Variance
