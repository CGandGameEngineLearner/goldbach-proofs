/-
  Conjectures/Goldbach/TypeII/SiegelRLower.lean
  =============================================
  Siegel 下界主链的**落点**：纯实代数，不碰解析。

  会诊给的链（逐字）：
  ```
  1 ≤ T_m(t) = H(α) + R·Σ_{j=0..m} t^j − E
             = F(α) + R·t^{m+1}/d − E
             ≤ R·t^{m+1}/d + 1/2
  ⇒ R ≥ d/(2·t^{m+1}) ≥ (d/2)·exp(−(m+1)d)
  ```
  其中 `t = 2 − α = 1 + d`，`d = 1 − α ∈ (0, 1/4]`，`E` 是 Cauchy 尾项（`|E| ≤ 1/2`），
  `F(α) ≤ 0`（坏支：`F(α) = 0`；无例外支：`L(α,χ) ≥ 0` 而 `ζ(α) < 0`）。

  本文件证三件：
  1. `geom_sum_add_inv`：`Σ_{j≤m} t^j + 1/(t−1) = t^{m+1}/(t−1)`（`d = t−1`）—— 链里
     `H(α) + R·Σ` 变 `F(α) + R·t^{m+1}/d` 的那一步，`+R/d` 藏在 `H(α) = F(α) + R/d` 里，
     最容易写错的就是这条恒等式。
  2. `R_lower_bound`：`1 ≤ F(α) + R·t^{m+1}/d − E`（＋`F(α) ≤ 0`、`|E| ≤ 1/2`、`t > 1`）
     ⇒ `R ≥ d/(2·t^{m+1})`。
  3. `R_lower_bound_exp`：`log t ≤ d` ⇒ `R ≥ (d/2)·exp(−(m+1)d)`。
-/
import Mathlib

open Finset
open scoped BigOperators

namespace SiegelRLower

noncomputable section

/-! ## 1. 几何和恒等式：`Σ_{j≤m} t^j + 1/(t−1) = t^{m+1}/(t−1)` -/

/-- `(Σ_{j≤m} t^j) + 1/(t−1) = t^{m+1}/(t−1)`。这是链里 `+R/d` 那一步的代数根据。 -/
lemma geom_sum_add_inv {t : ℝ} {m : ℕ} (ht1 : t ≠ 1) :
    (∑ j ∈ range (m + 1), t ^ j) + 1 / (t - 1) = t ^ (m + 1) / (t - 1) := by
  have h1 : (∑ j ∈ range (m + 1), t ^ j) * (t - 1) = t ^ (m + 1) - 1 := geom_sum_mul t (m + 1)
  rw [eq_div_iff (sub_ne_zero.mpr ht1), add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr ht1), h1]
  ring

/-- 同一恒等式的"乘积形态"，直接喂给 `linarith` 更顺。 -/
lemma geom_sum_shift {t d R : ℝ} {m : ℕ} (ht1 : t ≠ 1) (hd : d = t - 1) :
    R * (∑ j ∈ range (m + 1), t ^ j) + R / d = R * t ^ (m + 1) / d := by
  subst hd
  have h := geom_sum_add_inv (t := t) (m := m) ht1
  calc R * (∑ j ∈ range (m + 1), t ^ j) + R / (t - 1)
      = R * ((∑ j ∈ range (m + 1), t ^ j) + 1 / (t - 1)) := by ring
    _ = R * (t ^ (m + 1) / (t - 1)) := by rw [h]
    _ = R * t ^ (m + 1) / (t - 1) := by ring

/-! ## 2. 主不等式：`R` 的下界 -/

/-- **落点**：`1 ≤ F(α) + R·t^{m+1}/d − E`，`F(α) ≤ 0`，`|E| ≤ 1/2`，`t > 1` ⇒
`R ≥ d/(2·t^{m+1})`。注意 `d = t − 1 > 0` 由 `t > 1` 跟随，无需另设。 -/
theorem R_lower_bound {m : ℕ} {t d R Fα E : ℝ}
    (ht : 1 < t) (hd : d = t - 1)
    (hF : Fα ≤ 0) (hE : |E| ≤ 1 / 2)
    (hT : 1 ≤ Fα + R * t ^ (m + 1) / d - E) :
    d / (2 * t ^ (m + 1)) ≤ R := by
  have ht0 : 0 < t := by linarith
  have hd0 : 0 < d := by linarith
  have hpow : 0 < t ^ (m + 1) := pow_pos ht0 _
  have hA : 0 < t ^ (m + 1) / d := div_pos hpow hd0
  -- `−E ≤ 1/2`
  have hE' : -E ≤ 1 / 2 := by
    have := abs_le.mp hE
    linarith
  -- 核心：`R · t^{m+1}/d ≥ 1/2`
  have hRA : (1 : ℝ) / 2 ≤ R * (t ^ (m + 1) / d) := by
    have h : R * (t ^ (m + 1) / d) = R * t ^ (m + 1) / d := by ring
    linarith
  have hkey : (1 : ℝ) / 2 / (t ^ (m + 1) / d) ≤ R := (div_le_iff₀ hA).mpr hRA
  have hEq : (1 : ℝ) / 2 / (t ^ (m + 1) / d) = d / (2 * t ^ (m + 1)) := by
    field_simp
  rw [← hEq]
  exact hkey

/-! ## 3. 指数形态：`R ≥ (d/2)·exp(−(m+1)d)` -/

/-- `log t ≤ d`（`t > 1` 时即 `t ≤ e^d`）⇒ `t^{m+1} ≤ exp((m+1)d)`。 -/
lemma pow_le_exp_mul {m : ℕ} {t d : ℝ} (ht : 1 < t) (hlog : Real.log t ≤ d) :
    t ^ (m + 1) ≤ Real.exp ((m + 1 : ℕ) * d) := by
  have ht0 : 0 < t := by linarith
  have h1 : t ≤ Real.exp d := (Real.log_le_iff_le_exp ht0).mp hlog
  have h2 : t ^ (m + 1) ≤ (Real.exp d) ^ (m + 1) := pow_le_pow_left₀ ht0.le h1 _
  have h3 : (Real.exp d) ^ (m + 1) = Real.exp ((m + 1 : ℕ) * d) := by
    rw [← Real.exp_nat_mul]
  rw [h3] at h2
  exact h2

theorem R_lower_bound_exp {m : ℕ} {t d R Fα E : ℝ}
    (ht : 1 < t) (hd : d = t - 1)
    (hF : Fα ≤ 0) (hE : |E| ≤ 1 / 2)
    (hT : 1 ≤ Fα + R * t ^ (m + 1) / d - E)
    (hlog : Real.log t ≤ d) :
    (d / 2) * Real.exp (-((m + 1 : ℕ) * d)) ≤ R := by
  have ht0 : 0 < t := by linarith
  have hd0 : 0 < d := by linarith
  have hbase := R_lower_bound ht hd hF hE hT
  have hpow : 0 < t ^ (m + 1) := pow_pos ht0 _
  have hle : t ^ (m + 1) ≤ Real.exp ((m + 1 : ℕ) * d) := pow_le_exp_mul ht hlog
  have hEpos : 0 < Real.exp ((m + 1 : ℕ) * d) := Real.exp_pos _
  -- `(d/2)·exp(−(m+1)d) = d/(2·exp((m+1)d)) ≤ d/(2·t^{m+1})`
  have hstep : (d / 2) * Real.exp (-((m + 1 : ℕ) * d)) = d / (2 * Real.exp ((m + 1 : ℕ) * d)) := by
    rw [Real.exp_neg]
    field_simp
  have hmono : d / (2 * Real.exp ((m + 1 : ℕ) * d)) ≤ d / (2 * t ^ (m + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : d * t ^ (m + 1) ≤ d * Real.exp ((m + 1 : ℕ) * d) :=
      mul_le_mul_of_nonneg_left hle hd0.le
    linarith
  linarith

/-! ## 4. 反例探针 -/

/-- **`5/6` 的来源**（不是任选常数）：`α = 1 − d ∈ [3/4, 1)` 即 `0 < d ≤ 1/4`，则
`t = 1 + d ≤ 5/4`；取 Cauchy 半径 `3/2`，比值 `t/(3/2) ≤ (5/4)/(3/2) = 5/6`。
这正是尾项 `6B·(5/6)^{m+1}` 里那个 `5/6`，也说明 `d ≤ 1/4` 是**外部承重假设**。 -/
lemma ratio_le_five_sixths {t d : ℝ} (hd : d = t - 1) (hhi : d ≤ 1 / 4) :
    t / (3 / 2) ≤ 5 / 6 := by
  have ht : t = d + 1 := by linarith
  rw [ht, div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

/-- **探针 1（方向）**：把结论反过来 `R ≤ d/(2·t^{m+1})` 是假的。
取 `m = 0`、`t = 2`、`d = 1`、`F(α) = 0`、`E = 0`、`R = 1`：前提全真而反向失败。 -/
theorem probe_direction_false :
    ¬ (∀ (R : ℝ), (1 : ℝ) ≤ 0 + R * (2 : ℝ) ^ (0 + 1) / 1 - 0 → R ≤ 1 / 4) := by
  intro h
  have := h 1 (by norm_num)
  norm_num at this

/-- **探针 2（`|E| ≤ 1/2` 不可弱化成 `E ≤ 1/2`）**：
只知 `E ≤ 1/2` 时结论可以失败（取 `E = −5`、`R = 0`：前提真、结论假）。 -/
theorem probe_abs_needed :
    ¬ (∀ (R E : ℝ), E ≤ 1 / 2 → (1 : ℝ) ≤ 0 + R * (2 : ℝ) ^ (0 + 1) / 1 - E → 1 / 4 ≤ R) := by
  intro h
  have := h 0 (-5) (by norm_num) (by norm_num)
  norm_num at this

/-- **探针 3（`d = t − 1` 不可去）**：取 `d = 1` 而 `t = 2` 时 `t^{m+1}/d = 2`；
若把 `d` 当成自由参数（比如 `d = 4`），同一条链给出 `R ≥ 1`，与 `R = 1/2` 冲突 ——
说明 `d` 与 `t` 的绑定是承重的，不能各自独立取。 -/
theorem probe_d_tied : (1 : ℝ) / 2 < 4 / (2 * (2 : ℝ) ^ (0 + 1)) := by norm_num

end

end SiegelRLower