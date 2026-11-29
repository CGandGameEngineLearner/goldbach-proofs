import Mathlib

theorem Conjectures.Cuts.Taskbf9c39c99fb9a9b9e49773c6 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → Real.log x1 ≤ (136 : ℝ) →
      (10 : ℕ) ^ (19 : ℕ) < ⌈x1⌉₊ ∧ Real.log ↑⌈x1⌉₊ ≤ (137 : ℝ) ∧
        Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤
          Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  intro x1 hx hlog
  have hxpos : (0 : ℝ) < x1 := by linarith [show (0 : ℝ) < (10 : ℝ) ^ (19 : ℕ) by positivity]
  have hx1 : (1 : ℝ) < x1 := by
    have h10 : (1 : ℝ) < (10 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have hceil_ge : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil x1
  have hceil_lt : (⌈x1⌉₊ : ℝ) < x1 + 1 := Nat.ceil_lt_add_one hxpos.le
  have hceil2 : (⌈x1⌉₊ : ℝ) ≤ 2 * x1 := by linarith
  have hceilpos : (0 : ℝ) < (⌈x1⌉₊ : ℝ) := by linarith
  -- 10^19 < ⌈x1⌉₊
  have h1 : (10 : ℕ) ^ (19 : ℕ) < ⌈x1⌉₊ := by
    have h : ((10 : ℕ) ^ (19 : ℕ) : ℝ) < (⌈x1⌉₊ : ℝ) := by
      have hcast : ((10 : ℕ) ^ (19 : ℕ) : ℝ) = (10 : ℝ) ^ (19 : ℕ) := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h
  -- log ⌈x1⌉₊ ≤ 137
  have hlogceil_le : Real.log (⌈x1⌉₊ : ℝ) ≤ Real.log (2 * x1) :=
    Real.log_le_log hceilpos hceil2
  have hlog2x : Real.log (2 * x1) = Real.log 2 + Real.log x1 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2 : Real.log (⌈x1⌉₊ : ℝ) ≤ 137 := by linarith
  -- monotonicity of the log-log expression
  have hlogpos : 0 < Real.log x1 := Real.log_pos hx1
  have hlogmono : Real.log x1 ≤ Real.log (⌈x1⌉₊ : ℝ) := Real.log_le_log hxpos hceil_ge
  have hloglog : Real.log (Real.log x1) ≤ Real.log (Real.log (⌈x1⌉₊ : ℝ)) :=
    Real.log_le_log hlogpos hlogmono
  have hdiv : 2964e-9 / Real.log (⌈x1⌉₊ : ℝ) ≤ 2964e-9 / Real.log x1 :=
    div_le_div_of_nonneg_left (by positivity) hlogpos hlogmono
  refine ⟨h1, h2, ?_⟩
  linarith
