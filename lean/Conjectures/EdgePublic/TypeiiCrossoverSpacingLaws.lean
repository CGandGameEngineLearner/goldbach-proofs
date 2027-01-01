import Mathlib

theorem Conjectures.EdgePublic.TypeiiCrossoverSpacingLaws : (by
  classical
  exact (∀ (C : ℝ), 1 ≤ C →
  ∀ (ε t d : ℝ), 0 < ε → 0 < t → 4 * (1 + Real.log C) ≤ d →
  let s := Real.exp d * Real.sqrt d / min 1 (ε * d)
  s / C ≤ t → t ≤ C * s →
    (ε * d ≤ 1 → |d - Real.log (ε * t) - Real.log (Real.log (ε * t)) / 2| ≤ Real.log C + 1) ∧
    (1 ≤ ε * d → |d - Real.log t + Real.log (Real.log t) / 2| ≤ Real.log C + 1))) := by
  intro C hC ε t d hε ht hd s hlo hhi
  have hc : 0 < C := by linarith
  have hcl := Real.log_nonneg hC
  have hd4 : 4 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hld := Real.log_nonneg (show 1 ≤ d by linarith)
  have htwo := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hld' : Real.log d ≤ d / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < d/2 by positivity)
    rw [Real.log_div hd0.ne' (by norm_num)] at h
    linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hl := Real.log_le_log (div_pos hs hc) hlo
  have hu := Real.log_le_log ht hhi
  rw [Real.log_div hs.ne' hc.ne'] at hl
  rw [Real.log_mul hc.ne' hs.ne'] at hu
  have cost (y : ℝ) (hy : d / 2 ≤ y) (hy' : y ≤ 2 * d) :
      Real.log d - 1 ≤ Real.log y ∧ Real.log y ≤ Real.log d + 1 := by
    have h1 := Real.log_le_log (by positivity) hy
    have h2 := Real.log_le_log (show 0 < y by linarith) hy'
    rw [Real.log_div hd0.ne' (by norm_num)] at h1
    rw [Real.log_mul (by norm_num) hd0.ne'] at h2
    constructor <;> linarith
  have hmin : 0 < min 1 (ε * d) := by positivity
  have he : Real.log s = d + Real.log d / 2 - Real.log (min 1 (ε * d)) := by
    dsimp [s]
    rw [Real.log_div (by positivity) hmin.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_sqrt hd0.le]
  rw [he] at hl hu
  constructor
  · intro hw
    rw [min_eq_right hw, Real.log_mul hε.ne' hd0.ne'] at hl hu
    rw [Real.log_mul hε.ne' ht.ne']
    obtain ⟨h1,h2⟩ := cost (Real.log ε + Real.log t) (by linarith) (by linarith)
    apply abs_le.mpr
    constructor <;> linarith
  · intro hw
    rw [min_eq_left hw, Real.log_one] at hl hu
    obtain ⟨h1,h2⟩ := cost (Real.log t) (by linarith) (by linarith)
    apply abs_le.mpr
    constructor <;> linarith
