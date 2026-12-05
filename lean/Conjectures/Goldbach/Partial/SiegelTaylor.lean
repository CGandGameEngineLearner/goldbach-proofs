/-
  Conjectures/Goldbach/TypeII/SiegelTaylor.lean
  ============================================
  非有效 Siegel 下界的第一子步（陈述闸 `siegel-gate.md` §3）：**非负系数 ⇒ 截断 Taylor ≥ 1**。

  这是整条路线里唯一不依赖任何解析接口的块：设 `a : ℕ → ℝ` 非负、`a 1 ≥ 1`，
  `T_m(z) = Σ_{n≤N} a n · n^{−2} · E_m(z log n)`（`E_m` 为截断指数）。则
  - `1 ≤ T_m(z)`：只看 `n = 1` 一项（其余非负），不需要收敛性、不需要 Euler 积；
  - `T_m(z)` 与"对 `k` 的截断 Taylor 和"相等（`taylorTrunc_swap`）：这才是后面 Cauchy 估计
    里把 `k > m` 的尾巴换成 `O(P²(5/6)^{m+1})` 时真正要用的恒等式。

  与真实对象的接口：`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:112` 已给
  `zetaMul_nonneg (hχ : χ ^ 2 = 1) : 0 ≤ zetaMul χ n`，即本文件里的 `a` 取 `n ↦ (zetaMul χ n).re`
  时 `ha` 与 `a 1 = 1`（`zetaMul_apply_one`）都成立 —— **非负系数这步不需要重建 Euler 积正性**。
-/
import Mathlib

open Finset
open scoped BigOperators

namespace SiegelTaylor

noncomputable section

/-! ## 1. 截断指数 `E_m` -/

/-- `E_m(x) = Σ_{k ≤ m} x^k / k!`（即 `exp` 的第 `m` 阶 Taylor 截断）。 -/
def expTrunc (m : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (m + 1), x ^ k / (k.factorial : ℝ)

lemma expTrunc_nonneg {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expTrunc m x := by
  refine sum_nonneg fun k _ => ?_
  positivity

/-- `E_m(0) = 1`（只有 `k = 0` 那一项活着）。 -/
lemma expTrunc_zero (m : ℕ) : expTrunc m 0 = 1 := by
  rw [expTrunc, sum_eq_single 0]
  · simp
  · intro k _ hk
    have hk0 : (0 : ℝ) ^ k = 0 := by
      cases k with
      | zero => exact absurd rfl hk
      | succ k => simp
    rw [hk0, zero_div]
  · intro h
    exact absurd (mem_range.mpr (Nat.succ_pos m)) h

/-- `x ≥ 0 ⇒ E_m(x) ≥ 1`（首项 1，其余非负）。 -/
lemma expTrunc_ge_one {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : 1 ≤ expTrunc m x := by
  have hmem : 0 ∈ range (m + 1) := mem_range.mpr (Nat.succ_pos m)
  have h := single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
    (fun k _ => by positivity) hmem
  simpa [expTrunc] using h

/-! ## 2. 截断 Taylor 和 `T_m` -/

/-- `T_m(z) = Σ_{n ≤ N} a n · n^{−2} · E_m(z log n)`。 -/
def taylorTrunc (m N : ℕ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ range (N + 1), a n * (n : ℝ) ^ (-(2 : ℝ)) * expTrunc m (z * Real.log n)

/-- `n ≠ 0 ⇒ log n ≥ 0`。 -/
lemma log_nonneg_nat {n : ℕ} (hn : n ≠ 0) : 0 ≤ Real.log (n : ℝ) :=
  Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

lemma taylorTrunc_nonneg {m N : ℕ} {a : ℕ → ℝ} {z : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hz : 0 ≤ z) : 0 ≤ taylorTrunc m N a z := by
  refine sum_nonneg fun n _ => ?_
  have hzlog : 0 ≤ z * Real.log (n : ℝ) := by
    rcases eq_or_ne n 0 with h | h
    · simp [h]
    · exact mul_nonneg hz (log_nonneg_nat h)
  exact mul_nonneg (mul_nonneg (ha n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (expTrunc_nonneg hzlog)

/-- **主子步**：非负系数、`a 1 ≥ 1` ⇒ 截断 Taylor 和 `≥ 1`。 -/
lemma taylorTrunc_ge_one {m N : ℕ} {a : ℕ → ℝ} {z : ℝ}
    (ha : ∀ n, 0 ≤ a n) (h1 : 1 ≤ a 1) (hz : 0 ≤ z) (hN : 1 ≤ N) :
    1 ≤ taylorTrunc m N a z := by
  have hmem : 1 ∈ range (N + 1) := mem_range.mpr (by omega)
  have hnn : ∀ n ∈ range (N + 1),
      0 ≤ a n * (n : ℝ) ^ (-(2 : ℝ)) * expTrunc m (z * Real.log n) := by
    intro n _
    have hzlog : 0 ≤ z * Real.log (n : ℝ) := by
      rcases eq_or_ne n 0 with h | h
      · simp [h]
      · exact mul_nonneg hz (log_nonneg_nat h)
    exact mul_nonneg (mul_nonneg (ha n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (expTrunc_nonneg hzlog)
  have hle := single_le_sum hnn hmem
  have hone : (1 : ℝ) ≤ a (1 : ℕ) * ((1 : ℕ) : ℝ) ^ (-(2 : ℝ))
      * expTrunc m (z * Real.log ((1 : ℕ) : ℝ)) := by
    simpa [expTrunc_zero] using h1
  rw [taylorTrunc]
  linarith

/-- **Taylor 恒等式**：把对 `k` 的截断摊到系数上（`sum_comm` + `mul_pow`）。
后续用它把 `k > m` 的酶尾换成 Cauchy 界。 -/
lemma taylorTrunc_swap (m N : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    taylorTrunc m N a z
      = ∑ k ∈ range (m + 1), (z ^ k / (k.factorial : ℝ)) *
          ∑ n ∈ range (N + 1), a n * (n : ℝ) ^ (-(2 : ℝ)) * (Real.log n) ^ k := by
  rw [taylorTrunc]
  simp only [expTrunc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
  rw [mul_pow]
  ring

/-! ## 3. 与真实对象的接口 -/

-- 接口备注（不在本文件证，属下一单）：`zetaMul χ 1 = 1` 需要展 `toArithmeticFunction`（`χ 1 = 1`）
-- 与 Dirichlet 卷积在 `n = 1` 处只剩 `ζ 1 · χ 1`，约 1–2 行；`Nonvanishing.lean:112` 的
-- `zetaMul_nonneg` 直接给 `a` 的非负性。二者合起来即本文件 `taylorTrunc_ge_one` 的入参。

/-! ## 4. 反例探针（都可编译，断言"错的东西是假的"） -/

/-- 探针 1：`a 1 ≥ 1` 不可去 —— 取零系数，下界即假。 -/
theorem probe_needs_hypothesis : ¬ (∀ (a : ℕ → ℝ), 1 ≤ taylorTrunc 0 1 a 0) := by
  intro h
  have h0 : taylorTrunc 0 1 (fun _ => 0) 0 = 0 := by
    rw [taylorTrunc]
    exact sum_eq_zero fun n _ => by simp
  have h1 := h (fun _ => 0)
  rw [h0] at h1
  linarith

/-- 探针 2：反向不等号 `T_m ≤ 1` 是假的（取 `a 1 = 5`）。 -/
theorem probe_reverse_false : ¬ (∀ (a : ℕ → ℝ), taylorTrunc 0 1 a 0 ≤ 1) := by
  intro h
  have h5 : taylorTrunc 0 1 (fun n => if n = 1 then 5 else 0) 0 = 5 := by
    rw [taylorTrunc, sum_eq_single 1]
    · simp [expTrunc_zero]
    · intro n _ hn
      simp [hn]
    · intro hmem
      simp at hmem
  have h1 := h (fun n => if n = 1 then 5 else 0)
  rw [h5] at h1
  linarith

/-- 探针 3：`c = 0` 的下界对**每个** `q`、每个 `χ` 都平凡成立 —— 所以目标必须写 `∃ c > 0`，
否则陈述是真空的（这条定理就是"真空"的证据，它在 `c > 0` 下才是真内容）。 -/
theorem probe_c_zero_vacuous (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    (0 : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) ≤ ‖χ.LFunction 1‖ := by
  rw [zero_div]
  exact norm_nonneg _

end

end SiegelTaylor