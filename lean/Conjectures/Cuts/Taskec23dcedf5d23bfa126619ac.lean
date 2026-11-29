import Mathlib

/-!
Ceiling bridge above the threshold `log x1 ≥ 3000`, adapted from the accepted proof of
`Conjectures.Cuts.Taskea9600adf98deea74677e392`.

The main term `log (log t) - 2964e-9 / log t` is non-decreasing for `t > 1` by an entirely
elementary argument (no derivatives): `log` is monotone, so `log (log t)` is monotone on
`(1, ∞)` where `log t > 0`, and `c / log t` is antitone there because `c = 2964e-9 > 0`.
Since `x1 ≤ ⌈x1⌉₊` and `x1 > exp 100 > 1`, the value at `x1` is at most the value at `⌈x1⌉₊`.
The threshold certificates at the ceiling follow from `exp 100 < x1 ≤ ⌈x1⌉₊` and
`3000 ≤ log x1 ≤ log ⌈x1⌉₊`.
-/

namespace Conjectures.Cuts.Taskec23dcedf5d23bfa126619ac_aux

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

end Conjectures.Cuts.Taskec23dcedf5d23bfa126619ac_aux

theorem Conjectures.Cuts.Taskec23dcedf5d23bfa126619ac :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Real.exp (100 : ℝ) < ↑⌈x1⌉₊ ∧ (3000 : ℝ) ≤ Real.log ↑⌈x1⌉₊ ∧ Real.log (3000 : ℝ) ≤ Real.log (Real.log ↑⌈x1⌉₊) ∧ Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  intro x1 hx1 hx2
  have h1 : 1 < x1 :=
    Conjectures.Cuts.Taskec23dcedf5d23bfa126619ac_aux.one_lt_exp_hundred.trans hx1
  have hx1pos : 0 < x1 := by linarith
  have hceil : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil x1
  have hlow : Real.exp (100 : ℝ) < (⌈x1⌉₊ : ℝ) := lt_of_lt_of_le hx1 hceil
  have hlogge : Real.log x1 ≤ Real.log (⌈x1⌉₊ : ℝ) := Real.log_le_log hx1pos hceil
  have hloglo : (3000 : ℝ) ≤ Real.log (⌈x1⌉₊ : ℝ) := le_trans hx2 hlogge
  have hloglog : Real.log (3000 : ℝ) ≤ Real.log (Real.log (⌈x1⌉₊ : ℝ)) :=
    Real.log_le_log (by norm_num) hloglo
  refine ⟨hlow, hloglo, hloglog, ?_⟩
  exact Conjectures.Cuts.Taskec23dcedf5d23bfa126619ac_aux.main_term_mono h1 hceil
