import Conjectures.TriangleLogSaving.Dc04.World

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

private theorem logPowerRoom (H d : ℕ) :
    ∀ᶠ y : ℝ in atTop, (log y ^ H * 1025)^d ≤ y := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(H*d)) (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1 / 1025^d by positivity)
  filter_upwards [h,eventually_ge_atTop 1] with y hy hy1
  have hl := Real.log_nonneg hy1
  have hy0 : 0 ≤ y := by linarith
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg hy0, abs_of_nonneg (pow_nonneg hl (H*d))] at hy
  rw [mul_pow, ← pow_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 1025^d)).mp
  rwa [div_mul_eq_mul_div, one_mul] at hy

theorem choiceT (H : ℕ) (hH : 1 ≤ H) (A : ℕ) : ∀ᶠ Y : ℕ in atTop, ∃ T : ℕ,
    A ≤ T ∧ World T Y ∧ (Real.log Y)^H * 1024 ≤ T ∧ Real.log Y ≤ T := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop (A:ℝ)),
    hl.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (logPowerRoom H 50000),
    eventually_ge_atTop 1] with Y ha hone hroom hy
  change (A:ℝ) ≤ log Y at ha
  change (1:ℝ) ≤ log Y at hone
  have hpow : log Y ≤ log Y ^ H := le_self_pow₀ hone (by omega)
  let T := ⌈log Y ^ H * 1024⌉₊
  have lo : log Y ^ H * 1024 ≤ T := Nat.le_ceil _
  have hi : (T:ℝ) ≤ log Y ^ H * 1025 := by
    have hi : (T:ℝ) < log Y ^ H * 1024 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have lt : log Y ≤ T := by linarith
  refine ⟨T, Nat.cast_le (α := ℝ) |>.mp (ha.trans lt), ⟨?_,?_,?_⟩,lo,lt⟩
  · exact_mod_cast (show (1024:ℝ) ≤ T by linarith)
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 50000).trans hroom
  · rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 128 by norm_num)]

end DR
