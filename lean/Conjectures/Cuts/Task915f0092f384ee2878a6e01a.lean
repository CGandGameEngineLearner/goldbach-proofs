import Mathlib

/-!
Real-to-ceiling bridge on the window `(exp 100, exp 1500]`, adapted from the accepted proofs of
`Conjectures.Cuts.Taskef1154700879ac83432873b8`, `Conjectures.Cuts.Task5ef0fed1078df5d14a6a4b93`
and `Conjectures.Cuts.Task136e75bcf75cf98637561565`.

The main term `log (log t) - 2964e-9 / log t` is non-decreasing for `t > 1` by an entirely
elementary argument (no derivatives): `log` is monotone, so `log (log t)` is monotone on
`(1, ∞)` where `log t > 0`, and `c / log t` is antitone there because `c = 2964e-9 > 0`.
Since `x1 ≤ ⌈x1⌉₊` and `x1 > exp 100 > 1`, the value at `x1` is at most the value at `⌈x1⌉₊`.
The ceiling point stays in the window: `exp 100 < x1 ≤ ⌈x1⌉₊` gives `exp 100 < ⌈x1⌉₊`, hence
`100 < log ⌈x1⌉₊` and `log 100 < log (log ⌈x1⌉₊)`; and `⌈x1⌉₊ ≤ ⌈exp 1500⌉₊` because
`x1 ≤ exp (log x1) ≤ exp 1500`.
-/

namespace Conjectures.Cuts.Task915f0092f384ee2878a6e01a_aux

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

theorem one_lt_exp_hundred : (1 : ℝ) < Real.exp (100 : ℝ) := by
  calc (1 : ℝ) = Real.exp (0 : ℝ) := Real.exp_zero.symm
    _ < Real.exp (100 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)

end Conjectures.Cuts.Task915f0092f384ee2878a6e01a_aux

theorem Conjectures.Cuts.Task915f0092f384ee2878a6e01a :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log x1 ≤ (1500 : ℝ) → Real.exp (100 : ℝ) < ↑⌈x1⌉₊ ∧ ⌈x1⌉₊ ≤ ⌈Real.exp (1500 : ℝ)⌉₊ ∧ (100 : ℝ) < Real.log ↑⌈x1⌉₊ ∧ Real.log (100 : ℝ) < Real.log (Real.log ↑⌈x1⌉₊) ∧ Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  intro x1 hx1 hx2
  have h1 : 1 < x1 :=
    Conjectures.Cuts.Task915f0092f384ee2878a6e01a_aux.one_lt_exp_hundred.trans hx1
  have hceil : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil x1
  have hlow : Real.exp (100 : ℝ) < (⌈x1⌉₊ : ℝ) := lt_of_lt_of_le hx1 hceil
  have hupp : ⌈x1⌉₊ ≤ ⌈Real.exp (1500 : ℝ)⌉₊ := by
    refine Nat.ceil_le.mpr ?_
    have hx1pos : 0 < x1 := by linarith
    calc x1 = Real.exp (Real.log x1) := (Real.exp_log hx1pos).symm
      _ ≤ Real.exp (1500 : ℝ) := Real.exp_le_exp.mpr hx2
      _ ≤ (⌈Real.exp (1500 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hloglt : (100 : ℝ) < Real.log (⌈x1⌉₊ : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos (100 : ℝ)) hlow
    rwa [Real.log_exp] at this
  have hloglog : Real.log (100 : ℝ) < Real.log (Real.log (⌈x1⌉₊ : ℝ)) :=
    Real.log_lt_log (by norm_num) hloglt
  refine ⟨hlow, hupp, hloglt, hloglog, ?_⟩
  exact Conjectures.Cuts.Task915f0092f384ee2878a6e01a_aux.main_term_mono h1 hceil
