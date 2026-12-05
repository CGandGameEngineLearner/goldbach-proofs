# GsfLogPowerLower — tool module note

工具模块说明 / Tool module note · 2026-11-30

## 模块表 / Module table

| item | value |
|---|---|
| Module | `Conjectures.Goldbach.GsfLogPowerLower` |
| File | `lean/Conjectures/Goldbach/GsfLogPowerLower.lean` |
| Root theorem | `Conjectures.Goldbach.GsfLogPowerLower` |
| Community deps | 0（仅 `import Mathlib`） |
| Axioms | `propext, Classical.choice, Quot.sound` |
| Static guard | PASS（`tools/check_goldbach_tool.py`，133376 bytes） |
| Local build | `cd lean && lake build Conjectures.Goldbach.GsfLogPowerLower` |

## 主定理 / Main theorem

`Conjectures.Goldbach.GsfLogPowerLower` 是两部分的合取（`Gsf z` 为奇无平方加权重

`Gsf z = Σ_{k ≤ z, k 奇, 无平方} ∏_{p | k} 2/(p−2)`）：

1. **定指数实例**（`SieveG.Gsf_log_power_lower`）：
   `∃ c > 0, ∃ Z, ∀ z ≥ Z, c·(log z)^{1.7} ≤ Gsf z`（1.7 = 2 − 0.3）。
2. **参数化形式**（`SieveG.Gsf_log_power_lower_eps`）：
   `∀ η > 0, ∃ c > 0, ∃ Z, ∀ z ≥ Z, c·(log z)^{2−η} ≤ Gsf z`。

即：Gsf 支配任意固定阶低于二次的 `log` 幂——**基本引理强度**的下界，且完全无条件。

## 证明架构 / Proof architecture

本模块自底向上包含五层（全部可复用，均在 `GsfLogPowerLower_aux` 命名空间）：

1. **Abel 核心**（原 Stage4d1）：`Chebyshev.theta` 的分部求和、`Phi/Psi` 微积分、
   素数调和和相对渐近（定值 `1/10` 与参数化 `invPrimeSum_asymptotic_eps`
   任意 `ε > 0` 两个版本）。
2. **除子筛砖**（原 Stage4e）：`gval` 乘性权重、除子分裂、欧拉乘积恒等式、
   Rankin 尾（`SieveG` 内）。
3. **矩恒等式**（本次推导新增）：
   - `sum_gval_log_mul`：`Σ_{d|P(s)} gval d·log d = Π(s)·E(s)`；
   - `sum_gval_log_sq_mul`：`Σ gval d·(log d)² = Π(s)·(E(s)² + V(s))`；
   - `var_eq`：`Σ gval d·(log d − E)² = Π(s)·V(s)`（方差恒等式）。
   关键事实：除子测度 `d ↦ gval d/Π` 是**独立 Bernoulli 测度的乘积**，权重
   恰为 `g_p/(1+g_p) = 2/p`（精确代数恒等式）。
4. **解析界**：`abel_discrete`（离散 Abel 求和）、`theta_nat`、`E_le_eventually`
   （`E ≤ 4·log y`）、`V_le_eventually`（`V ≤ 4·(log y)²`）、
   `oddProduct_upper_eps`（参数化乘积窗 `oddProduct y ≤ (log y)^{−(2−η)}`）。
5. **Chebyshev 尾界与装配**：`tail_chebyshev`（`Σ_{d|P, y^t<d} gval d ≤ Π/8`，
   `t ≥ 10`）、`Gsf_sharp_lower_bound(_eps)`、四层平方根装配
   （`y = ⌊√√√√z⌋`，`y^{16} ≤ z`，`log y ≥ log z/32`）。

## 用法示例 / Usage

```lean
import Mathlib
import Conjectures.Goldbach.GsfLogPowerLower

-- 参数化形式：任意 η > 0 的 log 幂下界
example (eta : ℝ) (heta : 0 < eta) :
    ∃ c : ℝ, 0 < c ∧ ∃ Z : ℕ, ∀ z ≥ Z,
      c * (Real.log (z : ℝ)) ^ ((2 - eta : ℝ))
        ≤ Conjectures.Goldbach.GsfLogPowerLower_aux.SieveG.Gsf z :=
  (Conjectures.Goldbach.GsfLogPowerLower).2 eta heta
```

## 核验命令 / Verification

```sh
python tools/check_goldbach_tool.py Conjectures.Goldbach.GsfLogPowerLower
cd lean && lake build Conjectures.Goldbach.GsfLogPowerLower
```

## 状态 / Status

- 静态守卫、包装后整体类型检查、公理审计均已在本地通过（锁定工具链 Lean 4.36.0 引擎）。
- 纯工具性质：所有内容无条件、不依赖任何未证猜想；不声称对任何开放猜想的进展。
  这是「基本引理强度除子和下界」的一个初等化证明（二阶矩 + Chebyshev 不等式路线），
  常数 c 极小但为正。
- 模块尚未进入线上受信索引 `verified-imports.json`（需平台纳入受信快照）。
