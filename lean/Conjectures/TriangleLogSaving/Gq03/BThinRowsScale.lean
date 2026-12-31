import Conjectures.TriangleLogSaving.Gr05.Defs

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 ThinRowsScale with its original credits.
-- Adapted from our GR05 Rates, with the larger cutoff exp(L/t).
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineA.RowAux
open Crown

private lemma room (C : ℝ) (hc : 0 < C) : ∀ᶠ N : ℕ in atTop,
    200 ≤ level N ∧ 1 ≤ log (level N) ∧
    (C+10000)*log (level N) ≤ (level N)^(1/4096:ℝ) := by
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := (isLittleO_log_rpow_rpow_atTop (1:ℕ) (by norm_num : (0:ℝ)<1/4096)).bound
    (by positivity : (0:ℝ) < 1/(C+10000))
  filter_upwards [ht.eventually hr, ht.eventually_ge_atTop 200,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with N h hl hl'
  change 1 ≤ log (level N) at hl'
  have hp : 0 < level N := by linarith
  rw [rpow_natCast, pow_one, Real.norm_of_nonneg (by linarith only [hl']),
    Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),
    mul_comm] at h
  exact ⟨hl,hl',h⟩

theorem scales (C : ℝ) (hc : 0 < C) : ∀ᶠ N : ℕ in atTop,
    ∃ (z k : ℕ) (t : ℝ), 1 ≤ N ∧ 200 ≤ level N ∧ 1 ≤ root N ∧ root N ≤ level N ∧
    200 ≤ t ∧ C*log (level N) ≤ t ∧ t^64 = (root N)^(1/32:ℝ) ∧
    Y N ≤ z ∧ 2 ≤ z ∧ z < N ∧ root N ≤ log ((Y N:ℝ)+1) ∧
    root N^2 ≤ log ((z:ℝ)+1)*t ∧ 0 < k ∧ (level N)^300 ≤ (2:ℝ)^k ∧
    (z:ℝ)^k * z^k * level N^60 ≤ N := by
  filter_upwards [room C hc,eventually_ge_atTop (23:ℕ)] with N H hn
  obtain ⟨hl,ha,hb⟩ := H
  let t := (level N)^(1/4096:ℝ)
  have hp : 0 < level N := by linarith
  have hl1 : 1 ≤ level N := by linarith
  have hn' : (0:ℝ) < N := by positivity
  have ht : 200 ≤ t := by
    change _ ≤ t at hb
    nlinarith only [ha,hb,hc]
  have ht1 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  have hsq : root N ^ 2 = level N := sq_sqrt hp.le
  have hrt : t^2 ≤ root N := by
    unfold t root
    rw [← Real.rpow_mul_natCast hp.le,sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hl1
    norm_num
  have hr : 200 ≤ root N := by nlinarith only [hrt,ht]
  have hr' : root N ≤ level N := by nlinarith only [hr,hsq]
  have hs : root N ≤ sqrt (log (23*N : ℝ)) :=
    sqrt_le_sqrt (log_le_log hn' (by linarith))
  have hu : sqrt (log (23*N : ℝ)) ≤ 2*root N := by
    rw [log_mul (by norm_num) hn'.ne']
    apply sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    change log 23 + level N ≤ _
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 23 by norm_num),hl,hsq]
  let v := level N/t
  have hv : 2*root N ≤ v := by
    apply (le_div_iff₀ htp).mpr
    rw [← hsq,mul_comm 2,mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [ht,hrt]) (by linarith)
  let z := ⌊exp v⌋₊
  have hz : (z:ℝ) ≤ exp v := Nat.floor_le (exp_pos _).le
  have hz2 : 2 ≤ z := by
    apply (Nat.le_floor_iff (exp_pos _).le).mpr
    push_cast
    linarith only [hv,hr,add_one_le_exp v]
  have hzN : z < N := by
    have hv' : v < level N := (div_lt_self hp (by linarith : 1 < t))
    exact_mod_cast hz.trans_lt ((exp_lt_exp.mpr hv').trans_eq (exp_log hn'))
  let k := ⌈1000 * log (level N)⌉₊
  have hk : 1000 * log (level N) ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ 1001 * log (level N) := by
    linarith only [ha, show (k:ℝ) < 1000 * log (level N) + 1 from
      Nat.ceil_lt_add_one (by linarith only [ha])]
  have hlog (d : ℕ) : (level N)^d = exp (d * log (level N)) := by
    rw [exp_nat_mul,exp_log hp]
  refine ⟨z,k,t,by omega,hl,by linarith,hr',ht,by linarith only [ha,hb],?_,?_,hz2,hzN,?_,?_,
    by exact_mod_cast (show (0:ℝ) < k by linarith),?_,?_⟩
  · unfold t root
    rw [← Real.rpow_mul_natCast hp.le,sqrt_eq_rpow,← Real.rpow_mul hp.le]
    norm_num
  · exact Nat.floor_mono (exp_le_exp.mpr (hu.trans hv))
  · exact hs.trans ((le_of_lt ((lt_log_iff_exp_lt (by positivity)).mpr (Nat.lt_floor_add_one _))))
  · rw [hsq]
    exact (div_le_iff₀ htp).mp ((lt_log_iff_exp_lt (by positivity)).mpr
      (Nat.lt_floor_add_one _)).le
  · rw [hlog, ← exp_log (show (0:ℝ)<2 by norm_num), ← exp_nat_mul, exp_le_exp]
    norm_num
    linarith only [ha,hk,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]
  · have hv1 : 1 ≤ v := by linarith
    have hbig : 10000 * log (level N) ≤ t := by nlinarith only [hc,ha,hb]
    have hkv := mul_le_mul_of_nonneg_right hk' (show 0 ≤ v by linarith)
    have htv : t*v = level N := mul_div_cancel₀ _ htp.ne'
    have hmain : (k:ℝ)*v + (k:ℝ)*v + 60*log (level N) ≤ level N := by
      linarith only [hkv, mul_le_mul_of_nonneg_right hbig (show 0 ≤ v by linarith),
        htv, le_mul_of_one_le_right (show 0 ≤ log (level N) by linarith) hv1,ha]
    have hz' := pow_le_pow_left₀ (by positivity) hz k
    refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hz')
      (pow_nonneg hp.le 60)).trans ?_
    rw [hlog, ← exp_nat_mul, ← exp_add, ← exp_add]
    exact (exp_le_exp.mpr (by exact_mod_cast hmain)).trans_eq (exp_log hn')

end EngineA.RowAux
