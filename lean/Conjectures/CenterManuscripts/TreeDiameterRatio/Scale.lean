import Conjectures.CenterManuscripts.TreeDiameterRatio.Otter
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Intervals

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Filter Topology Finset

namespace TreeRatio
noncomputable section

variable {ρ C : ℝ}

def scale (n : ℕ) : ℕ := Nat.nthRoot 14 n
def cutoff (n : ℕ) := (scale n)^6
def middleOrder (n : ℕ) := (scale n)^10
def z (n : ℕ) : ℝ := scale n

theorem scale_tend : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^14)] with n hn
  exact (Nat.le_nthRoot_iff (by decide : 14 ≠ 0)).mpr hn

theorem z_tend : Tendsto z atTop atTop := tendsto_natCast_atTop_atTop.comp scale_tend

theorem cutoff_tend : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [scale_tend.eventually (eventually_ge_atTop b)] with n hn
  exact hn.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)

theorem z_low (n : ℕ) : z n ^ 14 ≤ n := by
  unfold z scale
  exact_mod_cast (Nat.pow_nthRoot_le (.inl (by decide : 14 ≠ 0)) :
    (Nat.nthRoot 14 n)^14 ≤ n)

theorem z_high (n : ℕ) (h : 1 ≤ z n) : (n:ℝ) ≤ (2*z n)^14 := by
  have h1 : (n:ℝ) < (z n + 1)^14 := by
    unfold z scale
    exact_mod_cast Nat.lt_pow_nthRoot_add_one (by decide : 14 ≠ 0) n
  exact h1.le.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem exp_decay (p : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n:ℝ)^p * Real.exp (-b * z n)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (↑(14*p) : ℝ) b hb).comp z_tend
  have he : Tendsto (fun n => ((2*z n)^14)^p * Real.exp (-b*z n)) atTop (𝓝 0) := by
    have hu := ht.const_mul ((2:ℝ)^(14*p))
    rw [mul_zero] at hu
    simpa only [Function.comp_def,Real.rpow_natCast,← pow_mul,mul_pow,mul_assoc] using hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun n => by positivity) ?_
  filter_upwards [z_tend.eventually (eventually_ge_atTop 1)] with n hn
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (z_high n hn) _)
    (Real.exp_pos _).le

theorem z_sqrt {n : ℕ} (hn : 1 ≤ z n) :
    z n ^ 5 ≤ Real.sqrt ((middleOrder n:ℝ)+1) ∧
    Real.sqrt ((middleOrder n:ℝ)+1) ≤ 2*z n ^ 5 := by
  have hz : 0 < z n := by linarith
  have he : (middleOrder n:ℝ) = (z n^5)^2 := by
    unfold middleOrder z
    rw [Nat.cast_pow,← pow_mul]
  have h1 := one_le_pow₀ hn (n := 5)
  rw [he]
  constructor
  · exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
  · exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)

theorem long_small (h : Critical ρ) (hc : Estimates ρ C) {m n : ℕ}
    (hn : 1 ≤ z n) (hm : m ≤ middleOrder n) :
    (longOdd m (cutoff n) : ℝ)*ρ^m ≤ Real.exp (-(1/(2*C))*z n) := by
  have hp := h.pos
  have hc' : 0 < C := by linarith [hc.one]
  have hz : 0 < z n := by linarith
  have h1 := (coeff_le (fun i => tall i (cutoff n)) (Nat.lt_succ_self m) hp.le).trans
    (tall_bound (cutoff n) (m+1) hp.le)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (long_tall m (cutoff n)))
    (pow_nonneg hp.le m)).trans (h1.trans ?_)
  have h2 : value rn (m+1) ρ ≤ Real.exp (-Q ρ m) := by
    have := Real.add_one_le_exp (-Q ρ m)
    rw [q_eq] at this ⊢
    linarith
  refine (pow_le_pow_left₀ (value_nonneg _ _ hp.le) h2 _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have he : 1 ≤ C*(Q ρ m*(2*z n^5)) := by
    have hu := (z_sqrt hn).2
    have hh := sMass_ge h
    have hq := q_pos h (middleOrder n)
    refine (q_lo h (middleOrder n)).trans ?_
    exact mul_le_mul hc.rad
      (mul_le_mul (q_dec h hm) hu (Real.sqrt_nonneg _) (q_pos h m).le)
      (by positivity) hc'.le
  have hy := mul_le_mul_of_nonneg_right he hz.le
  have hc6 : (cutoff n:ℝ) = z n^6 := by simp [cutoff,z]
  rw [Nat.cast_add,Nat.cast_one,hc6]
  have hq := q_pos h m
  field_simp
  linarith only [hy,mul_pos hc' hq]

def stepSize (n : ℕ) := 1/(z n)^13

theorem step_tend : Tendsto stepSize atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  apply tendsto_atTop_mono' _ _ z_tend
  filter_upwards [z_tend.eventually (eventually_ge_atTop 1)] with n hn
  exact le_self_pow₀ hn (by decide : 13 ≠ 0)

theorem short_decay (h : Critical ρ) (k : ℕ) :
    ∀ᶠ n in atTop, (small (n-k) (2*cutoff n) : ℝ)*ρ^(n-k) ≤
      2 * Real.exp (-(1/4)*z n) := by
  have hp := h.pos
  have hh := h.half
  have ht := ((step_tend.const_add 1).const_mul ρ)
  rw [add_zero,mul_one] at ht
  have hu := (ht.pow 2).const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds hh),
    hu.eventually (gt_mem_nhds (by nlinarith : 2*ρ^2 < ρ)),
    step_tend.eventually (gt_mem_nhds zero_lt_one),z_tend.eventually (eventually_ge_atTop 108),
    eventually_ge_atTop (2*k)] with n hx hr he hn hk
  have hz : 0 < z n := by linarith
  have hd : 0 < stepSize n := by unfold stepSize; positivity
  have hs : stepSize n * (6*((↑(2*cutoff n):ℝ)+1))^2 ≤ 3 := by
    have h6 : 1 ≤ z n ^ 6 := one_le_pow₀ (by linarith)
    have hi : (cutoff n:ℝ) = z n ^ 6 := by simp [cutoff,z]
    rw [Nat.cast_mul,hi,Nat.cast_ofNat,stepSize]
    field_simp
    have h1 : (6*(2*z n^6+1))^2 ≤ (18*z n^6)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith only [h1,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ z n^12)]
  have hcoef := short_bound hp.le hd.le rfl hx.le hr.le (h.le _) _ hs (Nat.lt_succ_self (n-k))
  have hbase : (1+stepSize n)⁻¹ ≤ Real.exp (-(stepSize n/2)) := by
    have hu' := Real.add_one_le_exp (-(stepSize n/2))
    refine le_trans ?_ hu'
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hh' : ((1+stepSize n)⁻¹)^(n-k) ≤ Real.exp (-(1/4)*z n) := by
    refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hb : z n^14 ≤ 2*(↑(n-k) : ℝ) := (z_low n).trans (by
      exact_mod_cast (show n ≤ 2*(n-k) by omega))
    unfold stepSize
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul hcoef hh' (by positivity) (by norm_num))
  rw [mul_pow,inv_pow]
  field_simp
  exact le_rfl

theorem free_lower (h : Critical ρ) (hc : Estimates ρ C) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ 2*C^2*(n:ℝ)^3 * freeMass ρ n := by
  have hp : 0 < C := by linarith [hc.one]
  filter_upwards [hc.fb,eventually_ge_atTop 1] with n hn h1
  have h2 : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  have hu : Real.sqrt ((n:ℝ)+1) ≤ 2*n :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hq := q_pos h n
  have hm := sMass_ge h
  refine (q_lo h n).trans ?_
  have h3 := mul_le_mul hc.rad (mul_le_mul hn hu (Real.sqrt_nonneg _)
    (hq.le.trans hn)) (by positivity) hp.le
  exact h3.trans (le_of_eq (by ring))

theorem small_limit (h : Critical ρ) (hc : Estimates ρ C) (k : ℕ) :
    Tendsto (fun n => (small (n-k) (2*cutoff n) : ℝ) / total n) atTop (𝓝 0) := by
  have hp := h.pos
  have hh := h.half
  have ht := (exp_decay 3 (by norm_num : (0:ℝ) < 1/4)).const_mul (4*C^2)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [total_pos] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  filter_upwards [short_decay h k,free_lower h hc,total_pos] with n h1 h2 hn
  have h3 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.le (show ρ ≤ 1 by linarith) (Nat.sub_le n k))
    (Nat.cast_nonneg (α := ℝ) (small (n-k) (2*cutoff n)))).trans h1
  rw [div_le_iff₀ hn]
  have h4 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (small (n-k) (2*cutoff n))) h2
  unfold freeMass at h4
  linarith only [h4,mul_le_mul_of_nonneg_right h3
    (show 0 ≤ 2*C^2*(n:ℝ)^3*total n by positivity)]

end
end TreeRatio
