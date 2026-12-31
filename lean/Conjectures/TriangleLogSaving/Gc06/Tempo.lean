import Conjectures.TriangleLogSaving.Gc06.Mist

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao
-- The floor comparison uses the verified GreenTao LinearForms argument.
-- Logarithmic scales adapted from our GR05 Rates.
theorem tempo (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ cutY N ∧ ∃ m : ℕ, 0 < m ∧
      (log N)^10 ≤ (2:ℝ)^m ∧ (cutY N)^m ≤ gtR k N ∧
      (cutY N:ℝ)^m * (cutY N:ℝ)^m * (log N)^4 ≤ N := by
  let C : ℝ := gtExpo k + 1
  have he : 0 < (gtExpo k:ℝ) := by unfold gtExpo; positivity
  have hc : 1 ≤ C := by unfold C; linarith
  have tl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlittle := (isLittleO_log_rpow_rpow_atTop (1:ℕ) (by norm_num : (0:ℝ)<1/2)).bound
    (show (0:ℝ) < 1/(200*C) by positivity)
  filter_upwards [tl.eventually hlittle,tl.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tl).eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
      with N hh hn ha hp
  let L := log N
  let t := √L
  change 1 ≤ log L at ha
  change 1 ≤ L at hn
  have hL : 0 < L := by linarith
  have ht : 1 ≤ t := Real.le_sqrt_of_sq_le (by simpa)
  have hsq : t^2 = L := sq_sqrt hL.le
  have hl : 200*C*log L ≤ t := by
    rw [rpow_natCast,pow_one,← sqrt_eq_rpow,Real.norm_of_nonneg (by linarith only [ha] : 0 ≤ log L),
      Real.norm_of_nonneg (sqrt_nonneg _)] at hh
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hh
    linarith
  have hy : (cutY N:ℝ) ≤ exp (2*t) := Nat.floor_le (exp_pos _).le
  let m := ⌈20*log L⌉₊
  have hm : 20*log L ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 21*log L := by
    linarith [show (m:ℝ)<20*log L+1 from Nat.ceil_lt_add_one (by positivity)]
  have hm0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have hyl : (cutY N:ℝ)^m ≤ exp (m*(2*t)) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hy _
  have hle : (m:ℝ)*(2*t)*C ≤ L/4 := by
    have hb := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ C)
    nlinarith only [hsq,mul_le_mul_of_nonneg_right
      (show 8*(m:ℝ)*C ≤ t by linarith) (by linarith : 0 ≤ t)]
  have hl' : (m:ℝ)*(2*t) ≤ L/4 :=
    (le_mul_of_one_le_right (by positivity) hc).trans hle
  refine ⟨Nat.le_floor (by push_cast; linarith [add_one_le_exp (2*t)]),m,hm0,?_,?_,?_⟩
  · change L^10 ≤ _
    rw [← exp_log hL,← exp_nat_mul,← exp_log (show (0:ℝ)<2 by norm_num),
      ← exp_nat_mul,exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]
  · unfold gtR
    apply Nat.le_floor
    rw [Nat.cast_pow,Real.rpow_def_of_pos (by positivity)]
    refine hyl.trans (exp_le_exp.mpr ?_)
    rw [← div_eq_mul_one_div,le_div_iff₀ he]
    exact (mul_le_mul_of_nonneg_left (by unfold C; linarith : (gtExpo k:ℝ) ≤ C)
      (by positivity)).trans (hle.trans (by linarith))
  · change _ * L^4 ≤ (N:ℝ)
    refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hyl)
      (by positivity : 0 ≤ L^4)).trans ?_
    have ef : L^4 = exp (4*log L) := by
      rw [← exp_log hL,← exp_nat_mul,Real.log_exp,Nat.cast_ofNat]
    rw [ef, ← exp_add, ← exp_add]
    apply (exp_le_exp.mpr _).trans (exp_log (by positivity : (0:ℝ) < N)).le
    have : 200*log L ≤ t := by nlinarith
    change _ ≤ L
    nlinarith
end TileC
