import Conjectures.TriangleLogSaving.Gr05.Defs

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem rateScale : ∀ᶠ N : ℕ in atTop,
    1 ≤ log (level N) ∧ 100000000 * log (level N) ≤ root N ∧
    root N ≤ sqrt (log (23*N : ℝ)) ∧ sqrt (log (23*N : ℝ)) ≤ 2*root N := by
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := (isLittleO_log_rpow_rpow_atTop (1:ℕ) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ) < 1/100000000)
  filter_upwards [ht.eventually hr, ht.eventually (eventually_ge_atTop 23),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℕ)] with N h hl hl' hn
  change 1 ≤ log (level N) at hl'
  rw [rpow_natCast, pow_one, ← sqrt_eq_rpow, Real.norm_of_nonneg (by linarith only [hl']),
    Real.norm_of_nonneg (sqrt_nonneg _)] at h
  refine ⟨hl', by unfold root; linarith only [h], ?_, ?_⟩
  · exact sqrt_le_sqrt (log_le_log (by positivity) (by linarith))
  · rw [log_mul (by norm_num) (by positivity)]
    apply sqrt_le_iff.mpr
    refine ⟨by unfold root; positivity, ?_⟩
    rw [mul_pow,root, sq_sqrt (by linarith : 0 ≤ level N)]
    change log 23 + level N ≤ _
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 23 by norm_num)]

theorem rates : ∀ᶠ N : ℕ in atTop, (level N)^400 ≤ (Y N:ℝ) ∧ Y N < N ∧
    ∃ k : ℕ, 0 < k ∧ (level N)^300 ≤ (2:ℝ)^k ∧ (Y N:ℝ)^k ≤ rack N := by
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [rateScale, ht.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℕ)] with N hh hl hn
  obtain ⟨ha,hb,hs,hu⟩ := hh
  have hp : 0 < level N := by linarith
  have ht' : 4 ≤ root N := by linarith
  have hsq : root N ^ 2 = level N := sq_sqrt hp.le
  have hn' : (0:ℝ) < N := by positivity
  let t := sqrt (log (23*N : ℝ))
  have hy : (Y N:ℝ) ≤ exp t := Nat.floor_le (exp_pos _).le
  have hlog (d : ℕ) : (level N)^d = exp (d * log (level N)) := by
    rw [exp_nat_mul, exp_log hp]
  let k := ⌈1000 * log (level N)⌉₊
  have hk : 1000 * log (level N) ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ 1001 * log (level N) := by
    linarith only [ha, show (k:ℝ) < 1000 * log (level N) + 1 from
      Nat.ceil_lt_add_one (by linarith only [ha])]
  refine ⟨?_, ?_, k, by exact_mod_cast (show (0:ℝ) < k by linarith), ?_, ?_⟩
  · have h1 : 1 ≤ level N ^ 400 := one_le_pow₀ hl
    have h2 : 2 * level N ^ 400 ≤ exp t := by
      rw [hlog, ← exp_log (show (0:ℝ)<2 by norm_num), ← exp_add, exp_le_exp]
      norm_num
      unfold t
      linarith only [ha,hb,hs,log_two_lt_d9]
    have h3 : exp t < (Y N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h1,h2,h3]
  · have htN : t < level N := by nlinarith only [ht',hu,hsq,show t ≤ 2*root N from hu]
    have he : exp t < (N:ℝ) := (exp_lt_exp.mpr htN).trans_eq (exp_log hn')
    exact_mod_cast hy.trans_lt he
  · rw [hlog, ← exp_log (show (0:ℝ)<2 by norm_num), ← exp_nat_mul, exp_le_exp]
    norm_num
    linarith only [ha,hk,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]
  · refine (pow_le_pow_left₀ (by positivity) hy k).trans ?_
    rw [← exp_nat_mul,rack, Real.rpow_def_of_pos hn', exp_le_exp]
    change _ ≤ level N * _
    have hk2 : (k:ℝ) ≤ root N / 20000 := by linarith only [ha,hb,hk']
    have htu : t ≤ 2*root N := hu
    linarith only [mul_le_mul hk2 htu (by unfold t; positivity) (by linarith only [ht']),hsq]

end Crown
