/-
  Conjectures/Goldbach/TypeII/SiegelOneReal.lean
  ==============================================
  陈述闸 §1 的 1′ + 4′（接口层）。

  1′ `zetaMul χ 1 = 1`：`toArithmeticFunction f n = if n = 0 then 0 else f n`
  （`Mathlib/NumberTheory/LSeries/Convolution.lean:40`），卷积在 `n = 1` 只剩 `ζ 1 · χ 1 = 1 · 1`。
  这补上 `SiegelTaylor.taylorTrunc_ge_one` 的 `a 1 ≥ 1` 入参（配合 `Nonvanishing.lean:112`
  的 `zetaMul_nonneg`）。

  4′ 接口层：最终目标是**实数**不等式 `c/q^K ≤ L(1,χ)`，而 `r0-window` 的最小形状写成
  `c/q^K ≤ ‖L(1,χ)‖`。本文件给出二者的唯一桥：一旦 `L(1,χ) = r`（`r : ℝ`、`0 ≤ r`），
  则 `‖L(1,χ)‖ = r`，两种形状可互换；并给出 `probe_norm_sign_blind` 说明**范数形式看不见符号**，
  所以 `0 < r` 必须是承重前提，不能省。

  诚实边界：`L(1,χ) ∈ ℝ` 本身**未在本文件证**（见末尾"缺"的说明：Mathlib 无 `LFunction` 的
  conj / 实值性接口，两轮 grep `conj`、`LFunction.*ofReal|.im|.re` 均无命中）。
-/
import Mathlib

open Finset

namespace SiegelOneReal

noncomputable section

/-! ## 1′：`ζ ⋆ χ` 的首项 -/

/-- `zetaMul χ` 的首项是 1（`χ 1 = 1`，`ζ 1 = 1`，卷积在 `n = 1` 只剩乘积）。 -/
lemma zetaMul_apply_one {N : ℕ} (χ : DirichletCharacter ℂ N) : χ.zetaMul 1 = 1 := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.mul_apply_one]
  simp [toArithmeticFunction, ArithmeticFunction.natCoe_apply]

/-- 与 `SiegelTaylor.taylorTrunc_ge_one` 的接口：非负系数 + 首项 1。 -/
lemma zetaMul_taylorInput {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ^ 2 = 1) :
    (∀ n : ℕ, 0 ≤ (χ.zetaMul n).re) ∧ ((χ.zetaMul 1).re = 1) := by
  refine ⟨fun n => ?_, by simp [zetaMul_apply_one]⟩
  -- `0 ≤ zetaMul χ n`（`ComplexOrder`）⇒ 实部非负
  exact (Complex.le_def.mp (DirichletCharacter.zetaMul_nonneg hχ n)).1

/-! ## 4′ 接口层：范数形式 ↔ 实值形式 -/

/-- `‖(r : ℂ)‖ = |r|`。 -/
lemma norm_ofReal (r : ℝ) : ‖(r : ℂ)‖ = |r| := by simp

/-- `0 ≤ r ⇒ ‖(r : ℂ)‖ = r`：范数在非负实数上就是它自己。 -/
lemma norm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [norm_ofReal, abs_of_nonneg hr]

/-- **4′ 的桥**：若 `L(1,χ)` 是实值 `r ≥ 0`，则 `‖L(1,χ)‖ = r`。
这就是"范数形式"与"实数形式"的等价点 —— 最终陈述两种写法只差这一条。 -/
theorem norm_LFunction_one_eq_of_real {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {r : ℝ}
    (hreal : χ.LFunction 1 = (r : ℂ)) (hr : 0 ≤ r) : ‖χ.LFunction 1‖ = r := by
  rw [hreal, norm_ofReal_of_nonneg hr]

/-- 由上一行，下界在两种形状之间可整段互换（`c`、`K` 不动）。 -/
theorem bound_norm_iff_bound_real {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {r c K : ℝ}
    {q : ℕ} (hreal : χ.LFunction 1 = (r : ℂ)) (hr : 0 ≤ r) :
    (c / (q : ℝ) ^ K ≤ ‖χ.LFunction 1‖) ↔ (c / (q : ℝ) ^ K ≤ r) := by
  rw [norm_LFunction_one_eq_of_real χ hreal hr]

/-! ## 4′ 探针：范数形式看不见符号 -/

/-- **探针**：`‖(−3 : ℂ)‖ = ‖(3 : ℂ)‖`。所以把目标写成 `c/q^K ≤ ‖L(1,χ)‖` 时，
`L(1,χ) = −3` 与 `L(1,χ) = 3` 给出**同一个**左边 —— 范数形式对符号是盲的。
这就是为什么 `0 < L(1,χ)`（而不是 `L(1,χ) ≠ 0`）是承重前提：没有它，`‖·‖` 不能替 `L(1,χ)`。 -/
theorem probe_norm_sign_blind : ‖((-3 : ℝ) : ℂ)‖ = ‖((3 : ℝ) : ℂ)‖ := by norm_num

/-- 同上，正面：`0 ≤ r` 时范数才与实数相等；`r < 0` 时**不相等**。 -/
theorem probe_norm_ne_of_neg {r : ℝ} (hr : r < 0) : ‖(r : ℂ)‖ ≠ r := by
  rw [norm_ofReal, abs_of_neg hr]
  linarith

/-! ## 缺：`L(1,χ) ∈ ℝ`（未证，如实报告）

路线（下一步执行）：`LFunction χ` 在 `χ ≠ 1` 时整（`differentiable_LFunction`），故
`L(1,χ) = lim_{σ→1⁺} L(σ,χ)`；对 `σ > 1`，`L(σ,χ)` 是实值（`LFunction_eq_LSeries` ＋
`LSeries` 在实 `σ`、实系数的实值性）。用"实轴在 `ℂ` 里是闭集"把极限传回 `s = 1`。

负证据（两轮 grep，均已跑）：
- `.lake/.../NumberTheory/DirichletCharacter/*.lean` 无 `conj`
- `.lake/.../NumberTheory/LSeries/*.lean` 无 `LFunction.*ofReal` / `.*.im = ` / `.*.re = `
所以这条要自建 `ofReal_tsum` / `ofReal_cpow` 型管道，估 80–120 行 —— 我没有在 1′+4′ 这单里伪造它。
-/

end

end SiegelOneReal