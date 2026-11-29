import Mathlib

/-!
Real-to-ceiling bridge above `10^19`, adapted from the accepted proofs of
`Conjectures.Cuts.Task8b6eca3a57c3355bd56e6128` and `Conjectures.Cuts.Task5ef0fed1078df5d14a6a4b93`.

The main term `log (log t) - 2964e-9 / log t` is non-decreasing for `t > 1` by an entirely
elementary argument (no derivatives): `log` is monotone, so `log (log t)` is monotone on
`(1, ∞)` where `log t > 0`, and `c / log t` is antitone there because `c = 2964e-9 > 0`.
Since `x1 ≤ ⌈x1⌉₊` and `x1 > 10^19 > 1`, the value at `x1` is at most the value at `⌈x1⌉₊`.
The threshold certificates come from `19 * log 10 = log (10^19) < log ⌈x1⌉₊` and one more
application of the monotonicity of `log`, using `19 * log 10 > 0`.
-/

namespace Conjectures.Cuts.Taskef1154700879ac83432873b8_aux

theorem main_term_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Real.log (Real.log a) - 2964e-9 / Real.log a ≤
      Real.log (Real.log b) - 2964e-9 / Real.log b := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hla_pos : 0 < Real.log a := Real.log_pos ha
  have hlb_pos : 0 < Real.log b := Real.log_pos hb
  have hloglog : Real.log (Real.log a) ≤ Real.log (Real.log b) := Real.log_le_log hla_pos hlog
  have hdiv : 2964e-9 / Real.log b ≤ 2964e-9 / Real.log a :=
    div_le_div_of_nonneg_left (by norm_num) hla_pos hlog
  linarith

theorem log_ten_pow : (19 : ℝ) * Real.log (10 : ℝ) = Real.log ((10 : ℝ) ^ (19 : ℕ)) := by
  rw [Real.log_pow]
  norm_num

theorem threshold_pos : 0 < (19 : ℝ) * Real.log (10 : ℝ) := by
  rw [log_ten_pow]
  exact Real.log_pos (by norm_num)

end Conjectures.Cuts.Taskef1154700879ac83432873b8_aux

theorem Conjectures.Cuts.Taskef1154700879ac83432873b8 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℕ) ^ (19 : ℕ) < ⌈x1⌉₊ ∧ (19 : ℝ) * Real.log (10 : ℝ) < Real.log ↑⌈x1⌉₊ ∧ Real.log ((19 : ℝ) * Real.log (10 : ℝ)) < Real.log (Real.log ↑⌈x1⌉₊) ∧ Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  intro x1 hx1
  have h19 : (1 : ℝ) < (10 : ℝ) ^ (19 : ℕ) := by norm_num
  have h1 : 1 < x1 := lt_trans h19 hx1
  have hceil : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil x1
  have hlow : (10 : ℕ) ^ (19 : ℕ) < ⌈x1⌉₊ := by
    have h : ((10 : ℕ) ^ (19 : ℕ) : ℝ) < (⌈x1⌉₊ : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hceilreal : (10 : ℝ) ^ (19 : ℕ) < (⌈x1⌉₊ : ℝ) := lt_of_lt_of_le hx1 hceil
  have hloglt : (19 : ℝ) * Real.log (10 : ℝ) < Real.log (⌈x1⌉₊ : ℝ) := by
    rw [Conjectures.Cuts.Taskef1154700879ac83432873b8_aux.log_ten_pow]
    exact Real.log_lt_log (by positivity) hceilreal
  have hloglog : Real.log ((19 : ℝ) * Real.log (10 : ℝ)) < Real.log (Real.log (⌈x1⌉₊ : ℝ)) :=
    Real.log_lt_log Conjectures.Cuts.Taskef1154700879ac83432873b8_aux.threshold_pos hloglt
  refine ⟨hlow, hloglt, hloglog, ?_⟩
  exact Conjectures.Cuts.Taskef1154700879ac83432873b8_aux.main_term_mono h1 hceil
