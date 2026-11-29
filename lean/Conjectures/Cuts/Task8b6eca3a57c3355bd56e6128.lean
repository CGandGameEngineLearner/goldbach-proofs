import Mathlib

/-!
Real-to-ceiling bridge on the window `(10^12, 10^15]`, adapted from the accepted proof of
`Conjectures.Cuts.Task01d96ae778477a17079c7344`.

The main term `log (log t) - 2964e-9 / log t` is non-decreasing for `t > 1` by an entirely
elementary argument (no derivatives): `log` is monotone, so `log (log t)` is monotone on
`(1, ∞)` where `log t > 0`, and `c / log t` is antitone there because `c = 2964e-9 > 0`.
Since `x1 ≤ ⌈x1⌉₊` and `x1 > 10^12 > 1`, the value at `x1` is at most the value at `⌈x1⌉₊`.
The ceiling point stays in the integer window `(10^12, 10^15]`: `10^12 < x1 ≤ ⌈x1⌉₊` gives the
strict lower bound (in `ℕ`), and `⌈x1⌉₊ ≤ 10^15` follows from `x1 ≤ 10^15 = ((10 : ℕ) ^ 15 : ℝ)`.
-/

namespace Conjectures.Cuts.Task8b6eca3a57c3355bd56e6128_aux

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

end Conjectures.Cuts.Task8b6eca3a57c3355bd56e6128_aux

theorem Conjectures.Cuts.Task8b6eca3a57c3355bd56e6128 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      (10 : ℕ) ^ (12 : ℕ) < ⌈x1⌉₊ ∧ ⌈x1⌉₊ ≤ (10 : ℕ) ^ (15 : ℕ) ∧
      Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤
        Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  intro x1 hx1 hx2
  have hlow12 : (1 : ℝ) < (10 : ℝ) ^ (12 : ℕ) := by norm_num
  have hceil_le : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil x1
  have h12 : (10 : ℕ) ^ (12 : ℕ) < ⌈x1⌉₊ := by
    have h : ((10 : ℕ) ^ (12 : ℕ) : ℝ) < (⌈x1⌉₊ : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have h15 : ⌈x1⌉₊ ≤ (10 : ℕ) ^ (15 : ℕ) := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hx2
  refine ⟨h12, h15, ?_⟩
  have h1 : 1 < x1 := lt_trans hlow12 hx1
  exact Conjectures.Cuts.Task8b6eca3a57c3355bd56e6128_aux.main_term_mono h1 hceil_le
