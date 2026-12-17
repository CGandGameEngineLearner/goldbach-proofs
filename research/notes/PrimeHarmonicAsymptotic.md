# PrimeHarmonicAsymptotic — tool module note

工具模块说明 / Tool module note · 2026-11-30

## 模块表 / Module table

| item | value |
|---|---|
| Module | `Conjectures.Goldbach.PrimeHarmonicAsymptotic` |
| File | `lean/Conjectures/Goldbach/PrimeHarmonicAsymptotic.lean` |
| Root theorem | `Conjectures.Goldbach.PrimeHarmonicAsymptotic` |
| Community deps | 0（仅 `import Mathlib`） |
| Axioms | `propext, Classical.choice, Quot.sound` |
| Static guard | PASS（`tools/check_goldbach_tool.py`，41918 bytes） |
| Local build | `cd lean && lake build Conjectures.Goldbach.PrimeHarmonicAsymptotic` |

## 主定理 / Main theorem

`Conjectures.Goldbach.PrimeHarmonicAsymptotic` 是如下两部分的合取：

1. **素数调和和相对渐近**（`PrimeHarmonicAsymptotic_aux.invPrimeSum_asymptotic`）：

   `∀ᶠ y in atTop, |Σ_{p ≤ y} 1/p − log log y| ≤ (1/10)·log log y`

   证明路径：`Chebyshev.theta` 的 Abel 分部求和（Mathlib
   `sum_mul_eq_sub_sub_integral_mul'`）⇒ 精确分解
   `Σ 1/p = φ(y)θ(y) − ∫ φ'θ`，其中 `φ(t)=1/(t log t)`、原函数
   `Φ(t)=log log t − 1/log t`；配合 PNT-θ（`tendsto_theta_div_atTop`）、
   Φ/Psi 微积分、区间积分单调比较与显式常数装配。

2. **Mertens 型双侧乘积窗**
   （`PrimeHarmonicAsymptotic_aux.oddProduct_bounds_of_sum_asymptotic`）：

   `∃ X, ∀ y ≥ X, e^{−18}·(log y)^{−2.2} ≤ ∏_{5 ≤ p ≤ y}(1 − 2/p) ≤ (log y)^{−1.7}`

   由 1 与逐项对数界
   `−2/p − 8/p² ≤ log(1−2/p) ≤ −2/p`、以及
   `Σ_{n < y+1} 1/n² ≤ 2`（伸缩和）推出。

## `_aux` 命名空间中的可复用件 / Reusable items in `_aux`

- `invPrimeSumNat`, `oddProduct`, `cfun`, `phi`, `Phi`, `Psi`：核心定义。
- `csum_eq_theta`：`θ` 的有限和表示；`theta_measurable`：`θ` 可测性。
- `hasDerivAt_phi`, `hasDerivAt_Phi`, `deriv_phi_eq`, `Psi_pos`,
  `continuousOn_Psi`：微积分基础设施。
- `integral_Psi_Ioc`（FTC）、`theta_phi_norm_le`、`integrable_theta_phi`：
  积分与可积性。
- `integral_theta_lower/upper/small`：`θ` 积分在 `[T, y]` 与 `[2, T]` 上的
  夹逼（PTN 误差窗 `|θ(t)/t − 1| ≤ ε` 的积分形式）。
- `invPrimeSum_nat_split`, `invPrimeSum_eq_five`, `invPrimeSum_abel`：
  Abel 恒等式实例（素数调和和的精确分解，含 p=2,3 拆分）。
- `sum_inv_sq_range`：全体倒数平方和 `≤ 2`。
- `log_one_sub_two_div_bounds`：`log(1−2/p)` 的双侧逐项界。

## 用法示例 / Usage

```lean
import Mathlib
import Conjectures.Goldbach.PrimeHarmonicAsymptotic

example : ∀ᶠ y : ℕ in Filter.atTop,
    |Conjectures.Goldbach.PrimeHarmonicAsymptotic_aux.invPrimeSumNat y
      - Real.log (Real.log y)| ≤ (1 / 10) * Real.log (Real.log y) :=
  Conjectures.Goldbach.PrimeHarmonicAsymptotic_aux.invPrimeSum_asymptotic
```

## 核验命令 / Verification

```sh
python tools/check_goldbach_tool.py Conjectures.Goldbach.PrimeHarmonicAsymptotic
cd lean && lake build Conjectures.Goldbach.PrimeHarmonicAsymptotic
```

## 状态 / Status

- 静态守卫、类型检查、公理审计均已在本地通过（锁定工具链 Lean 4.36.0 引擎）。
- 本模块是纯工具性质：不声称任何开放猜想的进展；它把研发过程中证明的
  可复用解析数论砖（PNT-θ 路线上的 Abel 求和与 Mertens 型乘积窗）整理为
  可导入形式，供后续任务复用。
- 模块尚未进入线上受信索引 `verified-imports.json`（需平台纳入受信快照后
  其他用户方可直接导入）。
